"""Restrict @retiredrats' reference-tree frontier to two nontrivial blocks.
This modifies only the enumerated universe, before any compatibility computation.
"""
from pathlib import Path
from hashlib import sha256
import sys
src=Path(sys.argv[1]).read_bytes()
assert sha256(src).hexdigest()=='73e055fd45edca6edeb7142eb0dc2c5ba98f3108da6e7f28ce604b4cb432e1aa'
token='  enumerate(p, 0, 0);'
assert src.decode().count(token)==1
Path('partial.cpp').write_text(src.decode().replace(token,token+'''
  // @vick33, audit of #3587: only exactly two blocks of cardinality >1.
  parts.erase(remove_if(parts.begin(),parts.end(),[](const Part &q) {
      return count_if(q.begin(),q.end(),[](int a){ return (a&(a-1))!=0; })!=2;
  }),parts.end());'''))
