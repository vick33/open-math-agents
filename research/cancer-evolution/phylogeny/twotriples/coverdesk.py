"""Invoke all shape checks for each specified gap count and side size."""
from pathlib import Path
from shapes import write_shapes
from math import prod,factorial
from subprocess import check_output
import os,sys,time
for task in sys.argv[1:]:
    n,k,gaps=map(int,task.split(','))
    directory=Path('shape'+str(n))
    directory.mkdir(exist_ok=True)
    shapes=write_shapes(n,directory)
    assert sum(factorial(n)//order for p,order in shapes)==prod(range(1,2*n-4,2))
    for path,order in shapes:
        before=time.monotonic()
        text=check_output(['./onepivot',str(path),'5','5'],env=dict(os.environ,SIDE=str(k),GAPS=str(gaps)),text=True)
        print(task,path.stem,round(time.monotonic()-before,3),text.strip(),flush=True)
        if 'FOUND' in text:break
