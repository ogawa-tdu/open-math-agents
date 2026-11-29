// All families containing a 2-element member. The fixed-center bound is checked separately.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using Word=std::uint64_t;
using Pool=std::array<Word,128>;
constexpr int ground=13, size=1<<ground;
bool admissible[size]{};
int words=0;
std::vector<int> masks;
std::vector<Pool> graph;
std::array<Pool,ground> through{};
std::uint64_t nodes=0;

bool progression(int m){
    if(!m) return false;
    int last=std::countr_zero((unsigned)m);
    m&=m-1;
    if(!m) return true;
    int step=std::countr_zero((unsigned)m)-last;
    while(m){
        int next=std::countr_zero((unsigned)m);
        if(next-last!=step)return false;
        last=next;m&=m-1;
    }
    return true;
}
int reverse_mask(int m){
    int r=0;
    for(int i=0;i<ground;++i) if(m&(1<<i))r|=1<<(ground-1-i);
    return r;
}
void remove_bit(Pool& p,int v){p[v/64]&=~(Word(1)<<(v%64));}
void insert_bit(Pool& p,int v){p[v/64]|=Word(1)<<(v%64);}
Pool restrict_to(Pool p,const Pool& q){
    for(int j=0;j<words;++j)p[j]&=q[j];
    return p;
}
bool can_extend(Pool p,int need,int common){
    ++nodes;
    if(need==0)return true;
    for(int pts=common;pts;pts&=pts-1){
        int x=std::countr_zero((unsigned)pts);
        bool in_star=true;
        for(int j=0;j<words;++j)if(p[j]&~through[x][j]){in_star=false;break;}
        if(in_star)return false;
    }
    Pool remaining=p;
    std::vector<int> required;
    for(int color=1;;++color){
        bool nonempty=false;
        Pool left=remaining;
        for(int j=0;j<words;++j)while(left[j]){
            int k=std::countr_zero(left[j]),v=64*j+k;
            nonempty=true;left[j]&=left[j]-1;remove_bit(remaining,v);
            for(int t=j;t<words;++t)left[t]&=~graph[v][t];
            if(color>=need)required.push_back(v);
        }
        if(!nonempty)break;
    }
    for(auto it=required.rbegin();it!=required.rend();++it){
        int v=*it;remove_bit(p,v);
        if(can_extend(restrict_to(p,graph[v]),need-1,common&masks[v]))return true;
    }
    return false;
}
bool fixed_pair(int d){
    masks.clear();
    for(int m=1;m<size;++m)if(m!=d && std::popcount((unsigned)m)>=2 && admissible[d&m])masks.push_back(m);
    std::array<int,size> degree{};
    for(int m:masks)for(int u:masks)if(u!=m&&admissible[u&m])++degree[m];
    std::sort(masks.begin(),masks.end(),[&](int m,int u){return degree[m]==degree[u]?m<u:degree[m]>degree[u];});
    int n=(int)masks.size();words=(n+63)/64;
    graph.assign(n,Pool{});through={};Pool vertices{};
    for(int i=0;i<n;++i){
        int m=masks[i];insert_bit(vertices,i);
        for(int x=0;x<ground;++x)if(m&(1<<x))insert_bit(through[x],i);
        for(int j=0;j<n;++j)if(i!=j&&admissible[m&masks[j]])insert_bit(graph[i],j);
    }
    for(int v=n-1;v>=0;--v){
        remove_bit(vertices,v);
        if(can_extend(restrict_to(vertices,graph[v]),81,d&masks[v]))return true;
    }
    return false;
}
int main(int argc,char**argv){
    int lo=argc>1?std::atoi(argv[1]):0,hi=argc>2?std::atoi(argv[2]):42;
    if(lo<0||hi<lo||hi>42)return 2;
    for(int m=1;m<size;++m)admissible[m]=progression(m);
    int orbit=0;
    for(int d=1;d<size;++d){
        if(std::popcount((unsigned)d)!=2||reverse_mask(d)<d)continue;
        if(orbit>=lo&&orbit<hi){
            auto before=nodes;
            if(fixed_pair(d)){std::cerr<<"83-clique detected\n";return 1;}
            std::cout<<"orbit "<<orbit<<" pair "<<d<<" excluded; nodes "<<nodes-before<<std::endl;
        }
        ++orbit;
    }
    if(orbit!=42)return 3;
    std::cout<<"Finished "<<hi-lo<<" pair orbits; total nodes "<<nodes<<std::endl;
    return 0;
}
