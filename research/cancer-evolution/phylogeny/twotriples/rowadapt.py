"""Independently keep even equivalent columns, require all row deletions feasible."""
from pathlib import Path
src=Path('onepivot.cpp').read_text(encoding='utf-8-sig')
def edit(a,b):
    global src
    assert src.count(a)==1,a
    src=src.replace(a,b)
edit('!h.empty() && signatures.emplace(h, j).second','!h.empty()')
edit('SmallBits triples;', '''SmallBits triples;
vector<int> originals;
int current;
long long columnminimal=0,distinctrows=0;
bool passes(const vector<int>&selected) {
  ++columnminimal;
  vector<int> all{current};
  for(int j:selected)all.push_back(originals.at(j));
  for(int x=1;x<=full;x<<=1){
    int other=full;
    for(int col:all)for(int b:parts[col])
      if((x&b) && (b&(b-1)))other&=b;
    if(other!=x)return false;
  }
  ++distinctrows;
  for(int deleted=1;deleted<=full;deleted<<=1){
    int alive=full^deleted;
    int fixed=alive&-alive;
    vector<char> feasible(full+1);
    for(int s=1;s<=alive;s++){
      if((s&fixed)||(s&deleted))continue;
      if(!(s&(s-1))){feasible[s]=true;continue;}
      bool ok=true;
      for(int col:all){
        int crossings=0;
        for(int b:parts[col])crossings+=bool(b&s)&&bool(b&(alive^s));
        if(crossings>=2){ok=false;break;}
      }
      if(!ok)continue;
      int rem=s^(s&-s);
      for(int q=rem;q;q=(q-1)&rem)if(feasible[q]&&feasible[s^q]){
        feasible[s]=true;break;
      }
    }
    if(!feasible[alive^fixed])return false;
  }
  return true;
}''')
edit('    cover_witness = selected;', '''    if(!passes(selected))return false;
    cover_witness = selected;''')
edit('  int rank = 64 * words + 1;', '''  if(selected.size()>=unsigned(threshold))return false;
  int rank = 64 * words + 1;''')
edit('          triples.assign(','''          originals=decode;
          current=i;
          triples.assign(''')
edit('<< base_columns.size() << "\\n";','<< base_columns.size() << " " << columnminimal << " " << distinctrows << "\\n";')
Path('rowpivot.cpp').write_text(src)
