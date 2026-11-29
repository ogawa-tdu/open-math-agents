// Standalone checker for 0, 1, 2 or 3 negative cap-six diagonal members.
// Compile with g++ -std=c++20 -O3 few_negatives.cpp -o few_negatives.
// No arguments checks all four strata; one argument selects k from 0 to 3.
//
// The signed incidence form has positive columns for the empty set and pairs,
// and negative columns for singletons and progressions of lengths 3, 4 and 6.
// It vanishes on all nonempty AP intersections of lengths at most six. Its
// 91 zero rows on members of size at least three are independent over F_2
// (checked below), hence over the reals. Any clique of nonnegative rows with
// all intersection lengths at most six therefore has size at most 79.
//
// In an 83-clique containing exactly k negatives the other 83-k members have
// a graph of long intersections (at least seven points) whose vertex-cover
// number is at least 4-k: removing a smaller cover would leave at least 80.
// Every endpoint of a long intersection contains a seven-term AP. We enumerate
// cliques of these possible endpoints until the required cover number is
// reached. With k=3 it is enough to enumerate one long edge. For every forced
// endpoint clique we try all compatible choices of k negative members and
// check whether its common neighborhood among nonnegative members can finish
// the 83-clique. No common-point or minimality hypothesis is used.
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

using Word=std::uint64_t;
using Bits=std::array<Word,128>;
int width;
std::vector<Bits> graph;
std::uint64_t calls=0;

bool clique(Bits candidates,int need){
    ++calls;
    if(need==0)return true;
    Bits todo=candidates;
    std::vector<int> branches;
    // Each layer is independent. A clique of the requested size must use
    // some vertex in layer `need` or later. Reverse order partitions on its
    // last such vertex, preserving the color bound on every prefix.
    for(int color=1;;++color){
        Bits available=todo;
        bool nonempty=false;
        for(int j=0;j<width;++j)while(available[j]){
            nonempty=true;
            int bit=std::countr_zero(available[j]);
            int v=j*64+bit;
            Word b=Word(1)<<bit;
            todo[j]^=b;
            available[j]^=b;
            for(int k=j;k<width;++k)available[k]&=~graph[v][k];
            if(color>=need)branches.push_back(v);
        }
        if(!nonempty)break;
    }
    while(!branches.empty()){
        int v=branches.back();branches.pop_back();
        candidates[v/64]^=Word(1)<<(v%64);
        Bits child{};
        for(int j=0;j<width;++j)child[j]=candidates[j]&graph[v][j];
        if(clique(child,need-1))return true;
    }
    return false;
}

int main(int argc,char**argv){
    const auto start=std::chrono::steady_clock::now();
    if(argc>2 || (argc==2 && (argv[1][0]<'0' || argv[1][0]>'3' || argv[1][1]!='\0'))){
        std::fputs("Usage: few_negatives [0|1|2|3]\n",stderr);
        return 2;
    }
    int requested=argc>1?argv[1][0]-'0':-1;
    std::array<bool,8192> ap{};
    for(int i=0;i<13;++i)for(int d=1;d<=13;++d){int s=0;for(int j=i;j<13;j+=d){s|=1<<j;ap[s]=true;}}
    std::vector<int> ws,neg,normal,zeros,features{0};
    for(int s=1;s<8192;++s){int k=std::popcount(unsigned(s));if(ap[s]&&(k==3||k==4||k==6))ws.push_back(s);}
    for(int s=1;s<8192;++s){int k=std::popcount(unsigned(s));if(k<=2)features.push_back(s);if(k<3)continue;int z=(k-1)*(k-2)/2;for(int w:ws)z-=((w&s)==w);(z<0?neg:normal).push_back(s);if(!z)zeros.push_back(s);if(k<=6&&ap[s]&&z)return 2;}
    features.insert(features.end(),ws.begin(),ws.end());
    if(features.size()>3*64 || features.size()!=161)return 2;
    using Row=std::array<Word,3>;
    std::vector<Row> basis(features.size());int rank=0;
    for(int a:zeros){Row row{};for(int i=0;i<int(features.size());++i)if((a&features[i])==features[i])row[i/64]|=Word(1)<<(i%64);
        for(int i=int(features.size())-1;i>=0;--i)if((row[i/64]>>(i%64))&1){if((basis[i][i/64]>>(i%64))&1){for(int j=0;j<3;++j)row[j]^=basis[i][j];}else{basis[i]=row;++rank;break;}}}
    if(neg.size()!=31||zeros.size()!=91||rank!=91)return 2;
    std::array<int,8192> degree{};
    for(int u:normal)for(int v:normal)degree[u]+=u!=v&&ap[u&v];
    std::sort(normal.begin(),normal.end(),[&](int u,int v){return degree[u]!=degree[v]?degree[u]>degree[v]:u<v;});
    int n=normal.size();width=(n+63)/64;
    graph.resize(n);std::vector<Bits> neg_neighbors(neg.size());
    for(int i=0;i<n;++i){int a=normal[i];for(int j=0;j<n;++j)if(i!=j&&ap[a&normal[j]])graph[i][j/64]|=Word(1)<<(j%64);
        for(int j=0;j<int(neg.size());++j)if(ap[a&neg[j]])neg_neighbors[j][i/64]|=Word(1)<<(i%64);}
    std::vector<int> heavy;
    for(int i=0;i<n;++i)for(int p=1;p<8192;++p)if(ap[p]&&std::popcount(unsigned(p))==7&&(normal[i]&p)==p){heavy.push_back(i);break;}
    std::sort(heavy.begin(),heavy.end(),[&](int a,int b){return normal[a]<normal[b];});
    if(heavy.size()!=269)return 2;
    Bits universe{};for(int i=0;i<n;++i)universe[i/64]|=Word(1)<<(i%64);
    for(int k=0;k<=3;++k){
        if(requested>=0&&requested!=k)continue;
        std::vector<int> core,selected_negative;
        std::uint64_t roots=0,cases=0;calls=0;
        auto ordinary=[&](Bits base){
            ++roots;
            auto add_negative=[&](auto&& self,int begin,Bits cand)->void{
                if(int(selected_negative.size())==k){++cases;if(clique(cand,83-k-core.size())){std::puts("Counterexample extension");std::exit(1);}return;}
                for(int i=begin;i<int(neg.size());++i){
                    bool ok=true;
                    for(int u:core)if(!ap[normal[u]&neg[i]])ok=false;
                    for(int j:selected_negative)if(!ap[neg[i]&neg[j]])ok=false;
                    if(!ok)continue;
                    Bits next{};for(int j=0;j<width;++j)next[j]=cand[j]&neg_neighbors[i][j];
                    selected_negative.push_back(i);self(self,i+1,next);selected_negative.pop_back();
                }
            };
            add_negative(add_negative,0,base);
            if(k==3&&roots%200==0){std::printf("k=3 root %llu cases %llu\n",(unsigned long long)roots,(unsigned long long)cases);std::fflush(stdout);}
        };
        if(k==3){
            for(int u:heavy){Bits base=graph[u];for(int v:heavy){
                if(v<=u||!ap[normal[u]&normal[v]]||std::popcount(unsigned(normal[u]&normal[v]))<7)continue;
                base[v/64]&=~(Word(1)<<(v%64));
                Bits next{};for(int j=0;j<width;++j)next[j]=base[j]&graph[v][j];
                core={u,v};ordinary(next);
            }}
        }else{
            auto visit=[&](auto&& self,int begin,Bits cand)->void{
                std::vector<std::pair<int,int>> longs;
                for(int u:core)for(int v:core)if(u<v&&std::popcount(unsigned(normal[u]&normal[v]))>=7)longs.emplace_back(u,v);
                auto has_cover=[&](auto&& rec,auto const& edges,int budget)->bool{
                    if(edges.empty())return true;if(!budget)return false;
                    for(int x:{edges.front().first,edges.front().second}){
                        std::vector<std::pair<int,int>> rest;for(auto e:edges)if(e.first!=x&&e.second!=x)rest.push_back(e);
                        if(rec(rec,rest,budget-1))return true;
                    }return false;
                };
                if(!has_cover(has_cover,longs,3-k)){ordinary(cand);return;}
                for(int j=begin;j<int(heavy.size());++j){int u=heavy[j];if(!(cand[u/64]&(Word(1)<<(u%64))))continue;
                    Bits next{};for(int t=0;t<width;++t)next[t]=cand[t]&graph[u][t];
                    core.push_back(u);self(self,j+1,next);core.pop_back();
                }
            };
            visit(visit,0,universe);
        }
        std::printf("Excluded exactly %d negative members. %llu cores, %llu cases, %llu coloring nodes.\n",k,(unsigned long long)roots,(unsigned long long)cases,(unsigned long long)calls);std::fflush(stdout);
    }
    std::printf("Elapsed %.3f seconds.\n",std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count());
    return 0;
}
