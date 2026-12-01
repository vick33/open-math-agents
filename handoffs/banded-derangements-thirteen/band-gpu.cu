#include <stdexcept>
#include <cuda_runtime.h>
#include "gaston-band-cuda.cpp"
static void checked(cudaError_t status){
    if(status!=cudaSuccess) throw std::runtime_error(cudaGetErrorString(status));
}
// Compute counts in F_65521 from two independent state representations.
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>

#ifdef ROW_VERSION
#include "gaston-band-row.cpp"
#else
#include "beauty-band-pair.cpp"
#endif
int main(int argc,char** argv){
    if(argc!=4) return 2;
    const int k=std::stoi(argv[1]), terms=std::stoi(argv[2]);
    if(k<1 || k>13 || terms<1) return 2;
    const int lim=1<<k;
    std::vector<int> states, index(lim*lim,-1);
    for(int id=0;id<lim*lim;id++){
#ifdef ROW_VERSION
        if(__builtin_popcount(static_cast<unsigned>(id))!=k) continue;
#else
        int R=id>>k,C=id&(lim-1);
        if(R>C || __builtin_popcount(static_cast<unsigned>(R))!=__builtin_popcount(static_cast<unsigned>(C))) continue;
#endif
        index[id]=states.size(); states.push_back(id);
    }
    std::vector<unsigned> off(1,0), dest;
    for(int id:states){
#ifdef ROW_VERSION
        auto moves=row_next(k,id);
#else
        auto moves=pair_next(k,id>>k,id&(lim-1));
#endif
        for(int next:moves){
            if(next<0 || next>=lim*lim || index[next]<0) throw std::logic_error("illegal destination");
            dest.push_back(index[next]);
        }
        off.push_back(dest.size());
    }
#ifdef ROW_VERSION
    int origin=index[lim-1];
#else
    int origin=index[0];
#endif
    constexpr int batch=128;
    std::vector<unsigned> initial(states.size(),0);
    initial[origin]=1;
    unsigned *offsets,*edges,*prev,*next,*results;
    checked(cudaMalloc(&offsets,off.size()*sizeof(unsigned)));
    checked(cudaMalloc(&edges,dest.size()*sizeof(unsigned)));
    checked(cudaMalloc(&prev,states.size()*sizeof(unsigned)));
    checked(cudaMalloc(&next,states.size()*sizeof(unsigned)));
    checked(cudaMalloc(&results,batch*sizeof(unsigned)));
    checked(cudaMemcpy(offsets,off.data(),off.size()*sizeof(unsigned),cudaMemcpyHostToDevice));
    checked(cudaMemcpy(edges,dest.data(),dest.size()*sizeof(unsigned),cudaMemcpyHostToDevice));
    checked(cudaMemcpy(prev,initial.data(),initial.size()*sizeof(unsigned),cudaMemcpyHostToDevice));
    cudaStream_t stream;
    checked(cudaStreamCreateWithFlags(&stream,cudaStreamNonBlocking));
    checked(cudaStreamBeginCapture(stream,cudaStreamCaptureModeThreadLocal));
    for(int j=0;j<batch;j++){
        step_rows<<<(states.size()+255)/256,256,0,stream>>>(states.size(),origin,j,offsets,edges,prev,next,results);
        std::swap(prev,next);
    }
    cudaGraph_t graph;
    checked(cudaStreamEndCapture(stream,&graph));
    cudaGraphExec_t executable;
    checked(cudaGraphInstantiate(&executable,graph,nullptr,nullptr,0));
    std::ofstream out(argv[3]);
    if(!out) return 2;
    unsigned host[batch];
    std::cerr<<"states "<<states.size()<<" edges "<<dest.size()<<std::endl;
    auto start=std::chrono::steady_clock::now();
    for(int n=0;n<terms;n+=batch){
        checked(cudaGraphLaunch(executable,stream));
        checked(cudaStreamSynchronize(stream));
        checked(cudaMemcpy(host,results,sizeof(host),cudaMemcpyDeviceToHost));
        for(int j=0;j<batch && n+j<terms;j++) out<<host[j]<<'\n';
        if((n+batch)%4096==0){
            out.flush();
            std::cerr<<n+batch<<" terms "<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<" seconds"<<std::endl;
        }
    }
    checked(cudaGraphExecDestroy(executable));
    checked(cudaGraphDestroy(graph));
    return out.good()?0:3;
}
