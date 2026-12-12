"""Adapt the reference-tree cover for a T pivot with no individually forbidden endpoints."""
from pathlib import Path
src=Path('rowpivot.cpp').read_text(encoding="utf-8-sig")
def edit(a,b):
    global src
    assert src.count(a)==1,a
    src=src.replace(a,b)
edit('return blocks(p)==2 && holes==gaps && mn==side;', 'return blocks(p)==3;')
edit('      Mask eligible{};\n      for (int j = 0; j < base_count; j++)\n        if (true)','''      Mask eligible{};
      for (int j = 0; j < base_count; j++)
        if (blocks(parts[base_columns[j]])==2)''')
i=src.index('bool passes(')
j=src.index('int blocks(',i)
src=src[:i]+'''bool passes(const vector<int>&selected) {
  ++columnminimal;
  vector<int> all;
  for(int j:selected)all.push_back(originals.at(j));
  int U=0;
  for(int x:parts[current])if(__builtin_popcount(x)>1)U|=x;
  for(int x:parts[current])if(__builtin_popcount(x)>1){
    Part D{x,U^x,0,0,0};
    vector<char> feasible(full+1);
    for(int s=2;s<=root;s+=2){
        if(!(s&(s-1))){feasible[s]=true;continue;}
        if(!allowed(D,s))continue;
        bool ok=true;
        for(int col:all)if(!allowed(parts[col],s)){ok=false;break;}
        if(ok)for(auto [l,r]:children[s])if(feasible[l]&&feasible[r]){
            feasible[s]=true;break;
        }
    }
    if(!feasible[root])return false;
  }
  ++distinctrows;
  return true;
}
'''+src[j:]
edit('  if(selected.size()>=unsigned(threshold))return false;', '  if(selected.size()>=unsigned(threshold)+1)return false;')
Path('singlepivot.cpp').write_text(src)
