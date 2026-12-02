from pathlib import Path
import tarfile
p=Path(__file__).parent
large=['prim-100b500b.log','prim-500b750b.log','prim-750b1t.log','factor-0-500.log','factor-500-750.log','factor-750-1000.log']
with tarfile.open(p/'PrimitiveTrillionTiles.tar.xz','w:xz',preset=3) as out:
    for name in large:out.add(p/name,arcname=name)
