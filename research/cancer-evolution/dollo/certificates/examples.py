from certify import certify
from audit import verify
from pathlib import Path
import json

def build_example(name,n,columns,weights):
    cert=certify(n,columns,weights)
    assert cert is not None
    data=[n,columns,weights,cert]
    p=Path(name+'.json')
    p.write_text(json.dumps(data,indent=2)+'\n')
    print(name,verify(*json.loads(p.read_text())),len(cert.get('groups',[])),len(cert.get('no',[])))

build_example('weighted_star',4,[3,5,9],[[0,0,9,13],[0,17,0,7],[0,10,19,0]])
build_example('impossible_cycle',4,[3,6,12,9],[[1]*4 for _ in range(4)])
build_example('nested',7,[72,74,49,61,10,17,53,79,78]+[127^(1<<i) for i in range(7)],
              [[(21*i+17*j+13)**8 for i in range(7)] for j in range(16)])
