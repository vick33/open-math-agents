"""Run the same T-pivot calculation without an upper cap on the cover size."""
from pathlib import Path
src=Path('singlepivot.cpp').read_text(encoding="utf-8-sig")
old='  if(selected.size()>=unsigned(threshold)+1)return false;'
assert src.count(old)==1
src=src.replace(old,'')
Path('allpivot.cpp').write_text(src)
