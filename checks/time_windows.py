"""Recompute partial time coverage of the pi + e project, using only local data.

Python >= 3.10. Run with --write to refresh timing.json, or without it to
verify the committed file. Read analysis/time.md for scope and caveats.
"""
import argparse
import csv
from datetime import datetime
import json
from pathlib import Path
from statistics import median

HERE = Path(__file__).resolve().parent
EVENTS = HERE / "events.csv"
OUTPUT = HERE / "timing.json"

# Numeric metadata from the first ChatGPT snapshot only. Each tuple holds
# the local prompt number, reasoning_start_time, reasoning_end_time and
# finished_duration_sec. Epoch times were converted to UTC microseconds.
# The service may begin timing slightly before the user message is stamped.
# No duration was supplied for prompt 040. Scheduling controls are excluded.
TIMERS = (
    (2, "2026-11-30T16:20:24.361207Z", "2026-11-30T16:21:05.795940Z", 41),
    (4, "2026-11-30T18:46:32.714054Z", "2026-11-30T18:48:21.305097Z", 108),
    (7, "2026-11-30T19:19:24.146825Z", "2026-11-30T19:23:47.169474Z", 263),
    (11, "2026-11-30T19:33:19.435460Z", "2026-11-30T19:36:43.039381Z", 203),
    (15, "2026-11-30T20:26:02.316239Z", "2026-11-30T20:28:44.824265Z", 162),
    (18, "2026-12-01T07:06:05.608712Z", "2026-12-01T07:19:03.215508Z", 777),
    (23, "2026-12-01T12:09:30.845227Z", "2026-12-01T12:16:37.258387Z", 426),
    (28, "2026-12-01T16:32:06.381673Z", "2026-12-01T16:44:07.001438Z", 720),
    (33, "2026-12-01T16:46:45.406731Z", "2026-12-01T16:47:58.279195Z", 72),
    (35, "2026-12-01T16:47:58.534992Z", "2026-12-01T17:11:57.821072Z", 1439),
    (42, "2026-12-01T17:15:48.101168Z", "2026-12-01T17:21:51.729661Z", 363),
    (45, "2026-12-01T17:24:21.617314Z", "2026-12-01T17:35:32.997209Z", 671),
    (50, "2026-12-01T18:21:00.634786Z", "2026-12-01T18:28:57.614177Z", 476),
    (55, "2026-12-01T18:33:05.190104Z", "2026-12-01T18:44:41.652566Z", 696),
    (60, "2026-12-01T19:09:06.030157Z", "2026-12-01T19:11:02.725063Z", 116),
    (62, "2026-12-01T19:11:03.189294Z", "2026-12-01T19:15:53.605503Z", 290),
    (65, "2026-12-01T19:30:25.243870Z", "2026-12-01T19:49:51.642246Z", 1166),
    (70, "2026-12-01T19:57:28.037126Z", "2026-12-01T20:00:45.550155Z", 197),
    (73, "2026-12-01T20:24:42.636950Z", "2026-12-01T20:28:12.932533Z", 210),
    (78, "2026-12-01T20:35:44.840861Z", "2026-12-01T20:43:10.586168Z", 445),
    (83, "2026-12-01T20:49:16.360967Z", "2026-12-01T21:20:34.638835Z", 1878),
    (88, "2026-12-01T21:44:55.154060Z", "2026-12-01T21:46:36.635994Z", 101),
    (94, "2026-12-01T22:04:43.584772Z", "2026-12-01T22:25:40.140649Z", 1256),
    (99, "2026-12-02T06:53:11.831147Z", "2026-12-02T07:00:35.831517Z", 444),
)


def instant(s):
    value = datetime.fromisoformat(s.replace("Z", "+00:00"))
    assert value.utcoffset().total_seconds() == 0
    return value


def load(thread):
    with EVENTS.open(encoding="utf8", newline="") as f:
        records = [dict(n=int(row["n"]), timestamp=row["timestamp"],
                        role="user" if row["user"] == "1" else "assistant",
                        tool_counts={"Agent": int(row["agents"])})
                   for row in csv.DictReader(f) if row["thread"] == thread]
    # Preserve the original numbering for Claude, which starts at event 11.
    first = 11 if thread == "claude" else 1
    assert [row["n"] for row in records] == list(range(first, first + len(records)))
    return records


def interval(thread, n, end_n, start, end, reported_seconds=None):
    elapsed = (instant(end) - instant(start)).total_seconds()
    assert elapsed > 0
    row = dict(thread=thread, n=n, end_n=end_n, start=start, end=end, seconds=elapsed)
    if reported_seconds is not None:
        assert 0 <= elapsed - reported_seconds < 1
        row["reported_seconds"] = reported_seconds
    return row


def merged_seconds(rows):
    """Measure the union, allowing nested windows and separated runs."""
    total = 0
    cursor = None
    for start, end in sorted((instant(r["start"]), instant(r["end"])) for r in rows):
        if cursor is None or cursor < start:
            cursor = start
        if end > cursor:
            total += (end - cursor).total_seconds()
            cursor = end
    return round(total, 6)


def summary(rows):
    claude = [r for r in rows if r["thread"] == "claude"]
    gpt = [r for r in rows if r["thread"] == "chatgpt-1"]
    a, b = merged_seconds(claude), merged_seconds(gpt)
    c = merged_seconds(rows)
    assert round(sum(r["seconds"] for r in rows), 6) == round(a + b, 6)
    return dict(claude_seconds=a, chatgpt_seconds=b,
                reported_seconds=sum(r["reported_seconds"] for r in gpt),
                summed_seconds=round(a + b, 6), overlap_seconds=round(a + b - c, 6),
                union_seconds=c)


def compute():
    threads = {name: load(name) for name in ("claude", "chatgpt-1", "chatgpt-2", "gemini")}
    c = threads["claude"]
    endpoints = {r["n"]: r for r in c}
    g = threads["chatgpt-1"]
    # Within each uninterrupted exchange use one interval, even if the agent
    # posted several replies or dispatched multiple workers. Skip idle gaps.
    prompts = [r["n"] for r in c if 11 <= r["n"] <= 95 and r["role"] == "user"]
    assert prompts[0] == 11 and prompts[-1] == 95
    windows = []
    for n, nxt in zip(prompts, prompts[1:]):
        assert nxt > n + 1 and endpoints[nxt - 1]["role"] == "assistant"
        windows.append(interval("claude", n, nxt - 1, endpoints[n]["timestamp"], endpoints[nxt - 1]["timestamp"]))

    # Retain completed ChatGPT timers even if a follow-up arrived mid-exchange.
    assert {v[0] for v in TIMERS} == {r["n"] for r in g if r["role"] == "user"} - {40, 90, 92}
    for n, start, end, reported in TIMERS:
        assert abs((instant(g[n - 1]["timestamp"]) - instant(start)).total_seconds()) < 10
        nxt = next((r["n"] for r in g[n:] if r["role"] == "user"), len(g) + 1)
        assert nxt > n + 1 and g[nxt - 2]["role"] == "assistant"
        windows.append(interval("chatgpt-1", n, nxt - 1, start, end, reported))
    windows.sort(key=lambda row: row["start"])

    untimed = []
    for name, ids, reason in (
        ("chatgpt-1", [1], "scheduled"),
        ("chatgpt-1", [40], "missing_end"),
        ("chatgpt-2", [*range(1, 10), 12], "scheduled"),
        ("gemini", range(1, 18, 2), "shared_timestamp"),
    ):
        for n in ids:
            time = threads[name][n - 1]["timestamp"]
            if name == "gemini":
                assert threads[name][n]["timestamp"] == time
            untimed.append(dict(thread=name, n=n, timestamp=time, reason=reason))
    untimed.sort(key=lambda row: row["timestamp"])

    # No included interval crosses UTC midnight in this snapshot.
    assert all(r["start"][:10] == r["end"][:10] for r in windows)
    daily = [dict(date=date, **summary([r for r in windows if r["start"].startswith(date)]))
             for date in sorted({r["start"][:10] for r in windows})]
    totals = summary(windows)
    assert round(sum(d["union_seconds"] for d in daily), 6) == totals["union_seconds"]
    return dict(totals=totals, daily=daily, windows=windows, untimed=untimed)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="refresh the timing file")
    data = compute()
    if parser.parse_args().write:
        OUTPUT.write_text(json.dumps(data, indent=2) + "\n", encoding="utf8", newline="\n")
    elif data != json.loads(OUTPUT.read_text(encoding="utf8")):
        raise SystemExit("timing.json differs from the recomputed data")
    print(f"{len(data['windows'])} windows, {len(data['untimed'])} records without paired endpoints")
    print(json.dumps(data["totals"], indent=2))
    print("Median ChatGPT interval in seconds", median(
        r["seconds"] for r in data["windows"] if r["thread"] == "chatgpt-1"))


if __name__ == "__main__":
    main()

