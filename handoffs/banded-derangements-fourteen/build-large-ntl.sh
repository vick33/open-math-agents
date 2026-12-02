#!/usr/bin/env bash
set -euo pipefail
cd "$HOME/lefttosolve-gpu-pilot"
root="$PWD"
cd band-ntl-large
sha256sum -c <<< "210d06c31306cbc6eaf6814453c56c776d9d8e8df36d74eb306f6a523d1c6a8a  ntl-11.5.1.tar.gz"
python3 - <<'PY'
from pathlib import Path
p=Path("ntl-11.5.1/include/NTL/FFT.h")
s=p.read_text()
if "#define NTL_FFTMaxRoot (25)" in s:
    assert s.count("25 <= NTL_FFTMaxRootBnd")==1
    s=s.replace("25 <= NTL_FFTMaxRootBnd","28 <= NTL_FFTMaxRootBnd").replace("#define NTL_FFTMaxRoot (25)","#define NTL_FFTMaxRoot (28)")
    p.write_text(s)
PY
cd ntl-11.5.1/src
gmp="$root/band-ntl/sysroot/usr"
./configure "PREFIX=$root/band-ntl-large/install" "GMP_INCDIR=$gmp/include/x86_64-linux-gnu" "GMP_LIBDIR=$gmp/lib/x86_64-linux-gnu" NTL_THREADS=on SHARED=off 'CXXFLAGS=-O2 -march=native'
make -j8
make install
cd "$root"
g++ -O3 -march=native -Iband-ntl-large/install/include -I"$gmp/include/x86_64-linux-gnu" band-cert.cpp band-ntl-large/install/lib/libntl.a "$gmp/lib/x86_64-linux-gnu/libgmp.a" -pthread -o band-cert-large
./band-cert-large 92890 band-k10-65521.txt band-k10-Q-large.txt
cmp band-k10-Q.txt band-k10-Q-large.txt
/usr/bin/time -v ./band-cert-large 20066492 band-width14-full.txt band-k14-Q-ntl.txt
