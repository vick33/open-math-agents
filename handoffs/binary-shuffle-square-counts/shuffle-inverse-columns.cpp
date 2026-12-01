// Build half-word languages backward from their final queue, then join the
// two independently chosen halves. Prefixing or removing a bit corresponds
// to the inverse of dequeue or enqueue, respectively.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <numeric>
#include <random>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
#include <omp.h>
#include "gaston-reverse-column-retry.cpp"
#include "beauty-source-csr.cpp"

using U = uint32_t;
using Wide = uint64_t;
using Columns = std::vector<std::vector<U>>;

static U reverse_bits(U q) {
    U v = 1;
    while (q != 1) {
        v = (v << 1) | (q & 1);
        q >>= 1;
    }
    return v;
}

static Columns transpose_languages(unsigned n) {
    Columns columns(2);
    columns[1] = {0};
    for (unsigned t = 1; t <= n; ++t) {
        Columns next(size_t(1) << (t+1));
        #pragma omp parallel for schedule(dynamic,64)
        for (size_t q = 1; q < next.size(); ++q) {
            unsigned len = 31 - unsigned(__builtin_clz(unsigned(q)));
            if ((len & 1) == (t & 1)) reverse_column(U(q), columns, next[q]);
        }
        columns.swap(next);
    }
    return columns;
}

// Positional coloring oracle: at every prefix the longer root contains the
// shorter one as a prefix. Both tracks are retained explicitly.
static std::set<U> colorings(U word, unsigned n) {
    std::set<U> values;
    for (U mask = 0; mask < (U(1) << n); ++mask) {
        U longer = 1, shorter = 1;
        unsigned a=0, b=0;
        bool ok=true;
        for (unsigned k=0; k<n; ++k) {
            U bit = (word >> (n-1-k)) & 1;
            if ((mask >> k) & 1) { longer = 2*longer+bit; ++a; }
            else { shorter=2*shorter+bit; ++b; }
            if (a<b || (longer >> (a-b)) != shorter) {ok=false; break;}
        }
        if (ok) values.insert((U(1)<<(a-b)) | (longer% (U(1)<<(a-b))));
    }
    return values;
}

static Wide pair_count(const Columns& cols, U N, const std::vector<Wide>& offsets,
                       const std::vector<U>& labels) {
    const size_t words = (size_t(N)+63)/64;
    std::vector<std::vector<Wide>> dense(cols.size());
    std::vector<U> backwards(cols.size());
    #pragma omp parallel for schedule(dynamic,64)
    for (size_t q=1; q<cols.size(); ++q) {
        backwards[q]=reverse_bits(U(q));
        if (cols[q].size() < std::max<size_t>(4,words/3)) continue;
        auto& bitset = dense[q];
        bitset.assign(words,0);
        for (U y:cols[q]) bitset[y/64] |= Wide(1) << (y%64);
    }
    Wide total = 0;
    #pragma omp parallel reduction(+:total)
    {
        std::vector<Wide> hits(words);
        #pragma omp for schedule(dynamic,32)
        for (U x=0; x<N/2; ++x) {
            std::fill(hits.begin(),hits.end(),0);
            for (Wide i=offsets[x]; i<offsets[x+1]; ++i) {
                U q=backwards[labels[i]];
                if (dense[q].empty()) {
                    for (U y:cols[q]) hits[y/64] |= Wide(1) << (y%64);
                } else {
                    for (size_t j=0;j<words;++j) hits[j] |= dense[q][j];
                }
            }
            for (Wide bits:hits) total+=__builtin_popcountll(bits);
        }
    }
    return 2*total;
}

int main(int argc,char** argv) {
    if (argc!=2) return 2;
    unsigned n=unsigned(std::stoul(argv[1]));
    if (n<1 || n>24) return 2;
    U N=U(1)<<n;
    auto cols=transpose_languages(n);
    std::vector<Wide> offsets;
    std::vector<U> labels;
    source_csr(N,cols,offsets,labels);
    if (offsets.size()!=size_t(N)+1 || offsets.front()!=0 || offsets.back()!=labels.size()) return 3;
    if (n<=10) {
        for (U x=0;x<N;++x) {
            const auto oracle=colorings(x,n);
            std::vector<U> row(labels.begin()+offsets[x],labels.begin()+offsets[x+1]);
            if (row!=std::vector<U>(oracle.begin(),oracle.end())) return 4;
        }
    }
    Wide answer=pair_count(cols,N,offsets,labels);
    std::cout << "n " << n << " square_words " << answer
              << " half_queue_memberships " << labels.size() << std::endl;
}

