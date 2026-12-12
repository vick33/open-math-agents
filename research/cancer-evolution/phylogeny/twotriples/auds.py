"""Print every system reaching the row-deletion test, before the C++ test."""
from pathlib import Path
src=Path('rowpivot.cpp').read_text(encoding="utf-8-sig")
anchor="  ++distinctrows;"
assert src.count(anchor)==1
src=src.replace(anchor,anchor+'''
  for(int x=1;x<=full;x<<=1){
    for(int col:all){
      int j=0;
      for(int b:parts[col]){
        if(b&x)cerr<<(__builtin_popcount(b)==1?'.':char('0'+j));
        if(__builtin_popcount(b)>=2)++j;
      }
    }
    cerr<<" ";
  }
  cerr<<"\\n";
''')
Path('rowemit.cpp').write_text(src)
