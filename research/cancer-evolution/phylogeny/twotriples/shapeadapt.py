"""Adapt the archived retiredrats reference-tree check for one specified pivot shape."""
from pathlib import Path
src=Path('../verify.cpp').read_text(encoding='utf-8-sig')
def edit(a,b):
    global src
    assert src.count(a)==1,a
    src=src.replace(a,b)
edit('using SmallBits = vector<uint64_t>;', '''using SmallBits = vector<uint64_t>;
SmallBits triples;
int blocks(const Part& p) {
  return count_if(p.begin(),p.end(),[](int b){return __builtin_popcount(b)>=2;});
}
bool pivot_form(const Part &p,int side,int gaps){
  int mn=100,holes=0;
  for(int x:p) {
    int k=__builtin_popcount(x);
    if(k==1)holes++;
    else if(k>1)mn=min(mn,k);
  }
  return blocks(p)==2 && holes==gaps && mn==side;
}''')
edit('  enumerate(p, 0, 0);','''  enumerate(p, 0, 0);
  parts.erase(remove_if(parts.begin(),parts.end(),[](const Part&p){
       return blocks(p)<2 || blocks(p)>3;
    }),parts.end());
  // Prefer an ordinary split whenever the tree-set signatures agree.
  stable_sort(parts.begin(),parts.end(),[](const Part&a,const Part&b){return blocks(a)<blocks(b);});''')
edit('      const Part &d = parts[i];','''      const Part &d = parts[i];
      if(!pivot_form(d,atoi(getenv("SIDE")),atoi(getenv("GAPS"))))continue;''')
edit('if (support[base_columns[j]] >= support[i])','if (true)')
edit('  const unsigned words = chosen.size();','''  const unsigned words = chosen.size();
  for(unsigned j=0;j<words;++j) if(chosen[j]&triples[j]){
    for(unsigned w=0;w<words;++w)available[w]&=~triples[w];
    break;
  }''')
edit('          if (compact_decision(rows, use, base_count, threshold)) {','''          triples.assign((decode.size()+63)/64,0);
          for(unsigned j=0;j<decode.size();++j)if(blocks(parts[decode[j]])==3)
            triples[j/64]|=U(1)<<(j%64);
          if (compact_decision(rows, use, base_count, threshold)) {''')
Path('onepivot.cpp').write_text(src)

