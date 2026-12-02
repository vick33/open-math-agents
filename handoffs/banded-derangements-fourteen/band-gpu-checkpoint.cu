#include <stdexcept>
#include <array>
#include <filesystem>
#include <string>
#include <cstdio>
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
    if(k<1 || k>14 || terms<1) return 2;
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
    const std::string series=argv[3], saved=series+".state";
    using Header=std::array<uint64_t,7>;
#ifdef ROW_VERSION
    const uint64_t layout=1;
#else
    const uint64_t layout=2;
#endif
    Header hdr{0x42414e4431345331ULL,layout,uint64_t(k),uint64_t(terms),uint64_t(states.size()),0,0};
    uint64_t offset=0; int first=0;
    if(std::filesystem::exists(saved)){
        std::ifstream in(saved,std::ios::binary);
        Header old{};
        in.read(reinterpret_cast<char*>(old.data()),sizeof(old));
        if(!in || !std::equal(hdr.begin(),hdr.begin()+5,old.begin()) || old[5]>uint64_t(terms) ||
           old[5]%batch!=0 || !std::filesystem::exists(series) || std::filesystem::file_size(series)<old[6])
            throw std::runtime_error("incompatible checkpoint");
        in.read(reinterpret_cast<char*>(initial.data()),initial.size()*sizeof(unsigned));
        if(!in || in.peek()!=std::char_traits<char>::eof())throw std::runtime_error("invalid state size");
        if(std::any_of(initial.begin(),initial.end(),[](unsigned a){return a>=65521;}))
            throw std::runtime_error("invalid modular state");
        first=static_cast<int>(old[5]);offset=old[6];
        std::filesystem::resize_file(series,offset);
    }else if(std::filesystem::exists(series) && std::filesystem::file_size(series)>0){
        throw std::runtime_error("existing series without checkpoint; choose a fresh output");
    }
    const unsigned interval = std::getenv("BAND_SAVE_INTERVAL")
        ? unsigned(std::stoul(std::getenv("BAND_SAVE_INTERVAL"))) : 524288u;
    if(!interval || interval%batch || terms%batch)throw std::runtime_error("batch alignment");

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
    std::ofstream out(series,std::ios::app);
    if(!out) return 2;
    unsigned host[batch];
    std::cerr<<"states "<<states.size()<<" edges "<<dest.size()<<std::endl;
    auto start=std::chrono::steady_clock::now();
    auto checkpoint=[&](unsigned nextTerm){
        out.flush();
        if(!out)throw std::runtime_error("series write failed");
        checked(cudaMemcpy(initial.data(),prev,initial.size()*sizeof(unsigned),cudaMemcpyDeviceToHost));
        hdr[5]=nextTerm;hdr[6]=static_cast<uint64_t>(out.tellp());
        const auto tmp=saved+".next";
        std::ofstream file(tmp,std::ios::binary|std::ios::trunc);
        file.write(reinterpret_cast<const char*>(hdr.data()),sizeof(hdr));
        file.write(reinterpret_cast<const char*>(initial.data()),initial.size()*sizeof(unsigned));
        file.close();
        if(!file || std::rename(tmp.c_str(),saved.c_str())!=0)throw std::runtime_error("checkpoint write failed");
    };
    if(first==0)checkpoint(0);
    for(int n=first;n<terms;n+=batch){
        checked(cudaGraphLaunch(executable,stream));
        checked(cudaStreamSynchronize(stream));
        checked(cudaMemcpy(host,results,sizeof(host),cudaMemcpyDeviceToHost));
        for(int j=0;j<batch && n+j<terms;j++) out<<host[j]<<'\n';
        if((n+batch)%interval==0 || n+batch==terms){
            checkpoint(n+batch);
            const char* stop=std::getenv("BAND_STOP_AT");
            if(stop && std::stoul(stop)==unsigned(n+batch) && n+batch<terms)return 0;
        }
        if((n+batch)%4096==0){
            out.flush();
            std::cerr<<n+batch<<" terms "<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<" seconds"<<std::endl;
        }
    }
    checked(cudaGraphExecDestroy(executable));
    checked(cudaGraphDestroy(graph));
    return out.good()?0:3;
}
