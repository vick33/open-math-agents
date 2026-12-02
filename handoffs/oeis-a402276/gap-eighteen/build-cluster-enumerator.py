from pathlib import Path
w=Path(__file__).parent
s=(w/'cluster-high6.cpp').read_text()
i=s.index('void record(const Vec&h)')
j=s.index('void heuristic',i)
s=s[:i]+'''void record(const Vec& h) {
 if ((int)h.size() < 815) return;
 if ((int)h.size() != 815) {std::cerr<<"unexpected upper-bound violation\\n";std::abort();}
 auto shape=canon(h);
 std::cout<<"SHAPE";
 for (int x:shape) std::cout<<" "<<x;
 std::cout<<"\\n";
}
'''+s[j:]
(w/'cluster-optima.cpp').write_text(s)
