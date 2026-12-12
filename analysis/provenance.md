# Archive record · 13 December 2026

The first direct Claude question was recorded at 21:01 UTC on 29 November, already 30 November in India. The last pre-release Claude research reply was at 19:17 UTC on 5 December. The release arrived 12 December UTC. The archive was assembled after midnight on 13 December in India. Chat timestamps use UTC. Git retains the source offsets. Scheduled tasks, chat messages, rounds and commits count different things.

## Inputs

| Download | SHA-256 | Destination |
| --- | --- | --- |
| claude-pi-plus-e.zip | 41d32f1186404c935e60d9dc4cb59e3fd59b4f7ea930a97c156a7ebb7bd86b10 | [Claude](../research/claude/) |
| openai-pi-plus-e-research.zip | 52e9114acceb1be3b97ae424b0000825c1867a825c9ccc7d49d8342cbd721252 | [ChatGPT](../research/chatgpt/) |
| gemini-pi-plus-e-partial-results.zip | 3b24087c71891aa3edf16e6a3729e66be8b2f2fe54024ced216aa04b1c302761 | [Gemini](../research/gemini/) |

All three downloads remain separate from this working tree. The ChatGPT research ZIP contains snapshots of earlier Claude work as well as separate experiments. Its filename refers to the user’s ChatGPT runs. No part of the upstream Schanuel development has been imported into these research trees.

All 28 source commits are represented in order. The first four Git co-author trailers name Claude Opus 5.5 and the following 24 name Claude Fable 5.2. They do not identify the model of each individual agent launch. Other model labels follow the researcher’s account. The public version omits private session trailers and a personal assessment from the final handoff. Commit IDs consequently changed. The [mapping](history.tsv) records the original and corresponding public IDs. The tag `claude-2026-12-13` marks the regrouped notebook before it moved under research. The timeline uses the public hashes. Of the 280 Claude export files outside Git, 278 are byte-identical. The two edited files are the timeline and final retrospective. All 320 ChatGPT project files and 74 Gemini files are byte-identical to the ZIP members.

The [time audit](time.md) uses numerical records. The [prompt counts](prompts.md) are an editorial summary. The [technical audit](two-notebooks.md) takes precedence over early summaries when they disagree. The [OpenAI comparison](release.md) pins primary sources at the release merge. No independent Lean or Comparator build is claimed in this edition.

## Site and assets

The folder [site](../site/) is a static offline edition. The reader opens a compressed text catalogue on demand. It excludes the original binary bundles, which remain under [originals](../research/chatgpt/archive/originals/). Text in archived files is never evaluated as program code. External source links require a network connection. The mathematical diagrams are drawn from equations, measurements and message records. The almost-knot is an illustration of a frequency ratio, not evidence for irrationality.

The [vendor folder](../site/vendor/) carries the individual notices for KaTeX 0.19.1, Marked 18.4.1, DOMPurify 3.5.1, fflate 0.8.4, Newsreader, IBM Plex Sans and IBM Plex Mono. The typography packages came from Fontsource. The editorial references [cookie](https://github.com/Kuberwastaken/cookie) and [Leanvidhan](https://github.com/Kuberwastaken/leanvidhan) were read separately. They are not distributed here.

The script [site.py](../checks/site.py) builds the searchable text catalogue and computes a 30-place decimal prefix for the multiple plot from independent rational bounds. Run it from the full repository. [density.py](../checks/density.py) and [frontier.py](../checks/frontier.py) need gmpy2. The rest of the checks use the Python standard library. The historical notebooks contain scripts from other environments, including fixed paths. Review their individual setup notes before replay.
