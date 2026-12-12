"""Add parallel intervals. Report-based reconstruction is separate from measured timers."""
from datetime import datetime
from pathlib import Path
import json
from statistics import median
base=Path(__file__).resolve().parents[1]
read=lambda p:json.loads((base/p).read_bytes())
timed=read('checks/timing.json')
from time_windows import load
talk={row["n"]: row for row in load("claude")}
def at(n):
    return datetime.fromisoformat(talk[n]['timestamp'].replace('Z','+00:00'))
def hours(seconds):
    m=round(seconds/60)
    return f'{m//60} h {m%60:02} m'

# Use a posted dispatch/update as the starting proxy. Later coordinator reports
# are first visible acknowledgments, not the private worker completion times.
pairs=[(20,21),(34,37),(42,43)]+[(27,i) for i in range(28,33)]+[(37,i) for i in range(38,43)]
assert sum(m.get('tool_counts',{}).get('Agent',0) for m in talk.values() if m["n"] <= 94)==20
for n in set(a for a,b in pairs):
    assert sum(a==n for a,b in pairs)==talk[n]['tool_counts']['Agent']
rows=[dict(start=a,report=b,seconds=(at(b)-at(a)).total_seconds()) for a,b in pairs]
for w in rows:print(w['start'],w['report'],round(w['seconds']/60,2))
s=sum(w['seconds'] for w in rows)
t=sum(w['seconds'] for w in timed['windows'])
assert abs(t-timed['totals']['summed_seconds'])<1e-5
print('Core',hours(t),'Reports',hours(s),'Added',hours(t+s))
print('Elapsed between first Claude prompt and last research reply',hours((at(94)-at(11)).total_seconds()))
print('Additional minutes each of 27 missing windows to reach 24 h',(86400-t-s)/27/60)
for mins in [0,5,10,15,20,30]:
    print('If each remaining launch, scheduled job and Gemini exchange takes',mins,'minutes',hours(t+s+27*60*mins))
print('Observed medians (worker proxy, ChatGPT timer) in minutes',
      median(w['seconds'] for w in rows)/60,
      median(w['seconds'] for w in timed['windows'] if w['thread']=='chatgpt-1')/60)
(base/'checks/parallel.json').write_bytes((json.dumps(rows,indent=2)+'\n').encode())
