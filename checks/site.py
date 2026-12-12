"""Generate the offline site index from the archived text and evidence. Python 3.10+."""
from pathlib import Path
from hashlib import sha256
from base64 import b64encode
import json, zlib
from notebooks import constants, ROOT
SITE=ROOT/'site'
def js(x):
    return json.dumps(x,ensure_ascii=False,separators=(',',':'))
def data():
    pi,e=constants()
    lo,hi=[p+x for p,x in zip(pi,e)]
    assert int(lo*10**500)==int(hi*10**500)
    digits=str(int(lo*10**500))
    return digits[:31]

def pack():
    blobs={}
    files={}
    for parent in ['analysis','checks','research']:
        for p in sorted((ROOT/parent).rglob('*')):
            if not p.is_file() or any(s.startswith('.') or s=='__pycache__' for s in p.parts) or p.suffix in ('.gz','.zip','.pyc'):continue
            raw=p.read_bytes()
            raw.decode('utf8')
            if parent in ('analysis','checks'):raw=raw.replace(b'\r\n',b'\n')
            h=sha256(raw).hexdigest()[:24]
            path=p.relative_to(ROOT).as_posix()
            files[path]=h
            blobs[h]=b64encode(zlib.compress(raw,9)).decode()
    (SITE/'archive.js').write_text('window.catalog='+js(files)+';\nwindow.payload='+js(blobs)+';\n','utf8',newline='\n')
    print(len(files),'text files.',len(blobs),'unique.')
if __name__=='__main__':
    (SITE/'data.js').write_bytes(('window.sumPrefix='+js(data())+';\n').encode())
    pack()
