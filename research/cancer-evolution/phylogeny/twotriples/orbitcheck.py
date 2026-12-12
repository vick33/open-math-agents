"""Independently verify the last two obstructions to omitting D."""
from indten import verify
from tree_mixed import count
cases=[('010.. 01..1 1010. 1011. .10.0 ..100 1..11 21.11 2.111',[0,15,3,7,17,47]),
       ('010.. 01.0. 101.0 101.1 .101. ..100 1..11 21.11 2.111',[0,35,3,5,47,17])]
for data,want in cases:
    rows=data.split()
    assert verify(rows)==count(rows)==want
    print(rows,want)
    for i in range(6,9):
        rr=[r+str(int(k>=6)) for k,r in enumerate(rows) if k!=i]
        print('delete private owner',i,count(rr)[0])
