from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
import json
d=Path(__file__).parent
sp=spec_from_file_location("oracle",d/"beauty-optimist-point-oracle.py");o=module_from_spec(sp);sp.loader.exec_module(o)
npts=0;nextra=0
for N in range(1,81):
    for j in range(N):
        for v in range(N):
            blocked=o.forbidden_at(j,v,N)
            assert len(blocked)<=1+(j==2*v%N)
            npts+=1;nextra+=len(blocked)==2
print(json.dumps(dict(points=npts,forbid_two=nextra,maximum_size=80)))
