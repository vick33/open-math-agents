"""Standalone lower and upper bound checker. No optimizer or third-party imports."""
from itertools import combinations

def require(cond):
    if not cond: raise ValueError('invalid certificate')

def conflict(a,b):
    return (a&b) not in (0,a,b)

def blocked(n,cols,avoid,blocks):
    """Test a NO certificate by recomputing local implications from each cherry."""
    require(3<=len(blocks)<=n)
    union=0
    for b in blocks:
        require(type(b)==int and 0<b<1<<n and not b&union)
        union |= b
    bans=[0]*len(cols)
    for j,i in avoid:
        bans[j] |= 1<<i
    # Keep whole-block supports only. All bit operations stay in original coordinates.
    local=[(s,bans[j]) for j,s in enumerate(cols)
           if s&union==s and all(s&b in (0,b) for b in blocks)]
    def impossible(cherry):
        h=set(blocks)|{union,cherry}
        changed=True
        while changed:
            changed=False
            for d in tuple(h):
                for s,ban in local:
                    if not conflict(d,s): continue
                    if d&~s&ban:return True
                    for t in (d&~s,d|s):
                        if t in h:continue
                        if any(conflict(t,x) for x in h):return True
                        h.add(t)
                        changed=True
        return False
    return all(impossible(a|b) for a,b in combinations(blocks,2))

def verify(n,cols,w,cert):
    """Check a certificate read from JSON. Raise ValueError on a false premise."""
    require(type(n)==int and n>0 and all(type(s)==int and 0<s<1<<n for s in cols))
    require(len(w)==len(cols) and all(len(row)==n for row in w))
    require(all(type(v)==int and v>=0 for row in w for v in row))
    if 'impossible' in cert:
        require(blocked(n,cols,[],cert['impossible']))
        return None
    loss=cert['loss']
    require(len(loss)==len(cols))
    clades=set()
    paid=0
    total=0
    balance={}
    for j,(s,b) in enumerate(zip(cols,loss)):
        require(type(b)==int and 0<=b<1<<n and not b&s)
        clades.update([s|b,b])
        for i in range(n):
            if not s>>i&1:
                total+=w[j][i]
                balance[j,i]=w[j][i]
            if b>>i&1:paid+=w[j][i]
    require(not any(conflict(x,y) for x,y in combinations(clades,2)))
    witnesses={}
    for req,blocks in cert['no']:
        key=tuple(sorted(map(tuple,req)))
        require(1<=len(key)<=2 and len(set(key))==len(key) and all(x in balance for x in key))
        require(blocked(n,cols,key,blocks))
        witnesses[key]=True
    for key in witnesses:
        if len(key)==1:balance[key[0]]=0
    savings_bound=0
    for amount,group in cert['groups']:
        require(type(amount)==int and amount>0 and group)
        group=sorted(map(tuple,group))
        require(len(group)==len(set(group)) and all(x in balance for x in group))
        for pair in combinations(group,2):require(pair in witnesses)
        for x in group:balance[x]-=amount
        savings_bound+=amount
    require(all(x==0 for x in balance.values()))
    require(total-savings_bound==paid==cert['cost'])
    return paid
