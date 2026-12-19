// Independent finite closure checker. C++17, standard library only.
// Input is the actual compact JSON, no preprocessing.
// Enumerate labelled children. Optional first-child normalisation for comparison.
// Pair pruning uses paths with NO intermediate slot on EITHER side.
// Everything else uses vertex-by-vertex simple cycle DFS, never half paths.
// Every surviving output gets a full adjacency-preserving bijection.
#include <algorithm>
#include <array>
#include <cstdint>
#include <deque>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using V=vector<int>;
using G=vector<V>;
using Count=long long;
void check(bool a,const string& msg){if(!a) throw runtime_error(msg);}
bool adj(const G& g,int x,int y){return find(g[x].begin(),g[x].end(),y)!=g[x].end();}
void edge(G&g,int x,int y){
    check(x>=0&&y>=0&&x<(int)g.size()&&y<(int)g.size()&&x!=y&&!adj(g,x,y),"invalid edge");
    g[x].push_back(y);g[y].push_back(x);
}
struct Piece{int b; G g;};
// Strict parser for the supplied b,n,edges schema and field order.
vector<Piece> input(const string& fn){
    ifstream in(fn); check(in.good(),"cannot read file");
    auto eat=[&](string str){for(char c:str){char d=0;in>>d;check(c==d,"JSON syntax");}};
    auto num=[&](){int v=-1;in>>v;check(in.good()&&v>=0,"integer");return v;};
    vector<Piece> ans;
    eat("[");
    for(;;){
        eat("{\"b\":");int b=num();eat(",\"n\":");int n=num();G g(n);
        eat(",\"edges\":[");
        for(;;){
            eat("[");int x=num();eat(",");int y=num();eat("]");edge(g,x,y);
            if((in>>ws).peek()!=',')break;
            eat(",");
        }
        eat("]}");ans.push_back({b,move(g)});
        if((in>>ws).peek()!=',')break;
        eat(",");
    }
    eat("]");check((in>>ws).eof(),"trailing input");return ans;
}
struct Cycles{
    const G &g; int root,limit; V path,deg; vector<char> used;
    explicit Cycles(const G &h):g(h),deg(h.size()),used(h.size()){}
    bool dfs(int u){
        int l=(int)path.size();
        for(int v:g[u]){
            if(v==root && l>=4 && (l&(l-1))==0)return true;
            if(l<limit && v>root && deg[v]>=2 && !used[v]){
                used[v]=1;path.push_back(v);
                if(dfs(v))return true;
                path.pop_back();used[v]=0;
            }
        }
        return false;
    }
    // Search lengths 4,8,16 first. Only then 32. Every cycle survives leaf stripping.
    int findCycle(int starts,int cap){
        V todo;
        for(int u=0;u<(int)g.size();u++){
            deg[u]=g[u].size();if(deg[u]<2)todo.push_back(u);
        }
        for(int i=0;i<(int)todo.size();++i)
            for(int w:g[todo[i]])if(--deg[w]==1)todo.push_back(w);
        int live=(int)g.size()-todo.size();
        for(int round:{16,32}){
            if(round>cap || (round==32 && live<32))break;
            limit=min(round,live);
            for(root=0;root<starts;root++)if(deg[root]>=2){
                path={root};used[root]=1;
                if(dfs(root)){
                    check((int)path.size()<=cap && set<int>(path.begin(),path.end()).size()==path.size(),"repeat");
                    for(size_t i=0;i<path.size();i++)check(adj(g,path[i],path[(i+1)%path.size()]),"bad witness");
                    return path.size();
                }
                used[root]=0;
            }
        }
        return 0;
    }
};
void validate(const Piece& p,int k){
    auto& g=p.g;int n=g.size(),b=p.b;
    check(3<=b && b<=k && b<n,"b");
    for(int i=0;i<b;i++)check(!g[i].empty()&&*min_element(g[i].begin(),g[i].end())>=b,"port");
    V todo{b};set<int> seen{b};
    for(int i=0;i<(int)todo.size();i++){
        check(g[todo[i]].size()>=3,"degree");
        for(int w:g[todo[i]])if(w>=b&&seen.insert(w).second)todo.push_back(w);
    }
    check((int)todo.size()==n-b,"disconnected");
    check(!Cycles(g).findCycle(n,k==4?32:16),"cycle in input");
    G h=g;
    for(int x=n-1;x>=b;x--){
        V bag;for(int y:h[x])if(y<x)bag.push_back(y);
        check((int)bag.size()<=k,"invalid elimination");
        for(int i:bag)for(int j:bag)if(i<j&&!adj(h,i,j))edge(h,i,j);
    }
}
// Fingerprints are only for shortlisting. For each vertex use the sorted multiset
// of (distance, boundary bit, degree) over all vertices, then match edges exactly.
struct Shape{
    G f;G key;
    explicit Shape(const Piece& p){
        int n=p.g.size();
        for(int a=0;a<n;a++){
            V d(n,-1),q{a},row;d[a]=0;
            for(int i=0;i<(int)q.size();i++){
                int x=q[i];row.push_back((2*d[x]+(x<p.b))*(n+1)+p.g[x].size());
                for(int y:p.g[x])if(d[y]<0){q.push_back(y);d[y]=d[x]+1;}
            }
            check((int)q.size()==n,"disconnect");
            sort(row.begin(),row.end());f.push_back(move(row));
        }
        key=f;sort(key.begin(),key.end());
    }
};
bool iso(const Piece& a,const Shape& s,const Piece& b,const Shape& t){
    int n=a.g.size(); if(a.b!=b.b || a.g.size()!=b.g.size())return false;
    V m(n,-1),inv(n,-1);G c(n);
    for(int x=0;x<n;x++)for(int y=0;y<n;y++)
        if((x<a.b)==(y<b.b)&&s.f[x]==t.f[y])c[x].push_back(y);
    function<bool(int)> solve=[&](int left){
        if(!left)return true;
        int x=-1,score=-1000000;
        for(int i=0;i<n;i++)if(m[i]<0){
            int w=-(int)c[i].size();
            for(int j:a.g[i])if(m[j]>=0)w+=n+1;
            if(w>score){score=w;x=i;}
        }
        for(int y:c[x])if(inv[y]<0){
            bool ok=true;
            for(int u:a.g[x])if(m[u]!=-1&&!adj(b.g,y,m[u]))ok=false;
            for(int v:b.g[y])if(inv[v]!=-1&&!adj(a.g,x,inv[v]))ok=false;
            if(!ok)continue;
            m[x]=y;inv[y]=x;
            if(solve(left-1))return true;
            m[x]=inv[y]=-1;
        }
        return false;
    };
    return solve(n);
}
// Ten unordered slots, each holding a mask of lengths 2..14.
using Mask=array<uint16_t,10>;
int pairNum(int i,int j){if(i>j)swap(i,j);return j*(j-1)/2+i;}
Mask paths(const Piece& p){
    Mask m{};vector<char> seen(p.g.size());
    for(int a=0;a<p.b;a++){
        function<void(int,int)> step=[&](int u,int d){
            if(d && u<p.b){
                if(a<u)m[pairNum(a,u)]|=1<<d;
                return;
            }
            if(d==14)return;
            seen[u]=1;
            for(int v:p.g[u])if(!seen[v])step(v,d+1);
            seen[u]=0;
        };
        step(a,0);
    }
    return m;
}
struct Place{int id;V port;};
struct Audit{
    int k,slots,cap;string mode;vector<Piece> li;vector<Shape> shapes;
    map<G,V> db;
    vector<Place> places;
    vector<Mask> reach,obstruction;
    Count furtherPruned=0;
    V picked;
    map<int,Count> visits,blocked,finalbad;
    Count tested=0,fast=0,eligible=0,accepted=0;set<int> hit;
    bool shown=false;
    Audit(int width,string file,string how):k(width),slots(k+1),cap(k==4?32:16),mode(how),li(input(file)){}
    int identify(const Piece& p,const Shape& f){
        auto it=db.find(f.key);if(it==db.end())return -1;
        for(int i:it->second)if(iso(p,f,li[i],shapes[i]))return i;
        return -1;
    }
    vector<int> first,lo,hi;
    void prepare(){
        for(int i=0;i<(int)li.size();i++){
            const Piece& p=li[i];validate(p,k);
            shapes.emplace_back(p);const Shape& s=shapes.back();
            check(identify(p,s)<0,"isomorphic duplicate");db[s.key].push_back(i);
            Mask orig=paths(p);
            lo.push_back(places.size());
            // Permute all slots and keep just one sorted unused tail.
            V perm(slots);iota(perm.begin(),perm.end(),0);
            do{
                if(!is_sorted(perm.begin()+p.b,perm.end()))continue;
                V v(perm.begin(),perm.begin()+p.b);
                if(find(v.begin(),v.end(),0)==v.end())continue;
                int idx=places.size();
                V positives;for(int x:v)if(x)positives.push_back(x);
                if(mode=="all" || (is_sorted(positives.begin(),positives.end())&&positives.back()==p.b-1))
                    first.push_back(idx);
                places.push_back({i,v});
                Mask cur{};
                for(int x=0;x<p.b;x++)for(int y=0;y<x;y++)
                    cur[pairNum(v[x],v[y])]=orig[pairNum(x,y)];
                reach.push_back(cur);
                Mask skip{};
                for(int e=0;e<10;e++)for(int d=2;d<=14;d++)if(cur[e]&(1<<d))
                    for(int z:{4,8,16})if(z>=d+2)skip[e]|=1<<(z-d);
                obstruction.push_back(skip);
            }while(next_permutation(perm.begin(),perm.end()));
            hi.push_back(places.size());
        }
        cout<<"k="<<k<<" mode="<<mode<<" validated="<<li.size()<<" distinct="<<shapes.size()
            <<" placements="<<places.size()<<" first="<<first.size()<<endl;
    }
    G join(const G& g,int ii){
        G h=g;const Place& a=places[ii];const Piece& p=li[a.id];
        V v=a.port;
        while(v.size()<p.g.size()){v.push_back(h.size());h.emplace_back();}
        for(int i=p.b;i<(int)p.g.size();i++)for(int j:p.g[i])if(j<i)edge(h,v[i],v[j]);
        return h;
    }
    bool bad(const G& g,int mask,int ii){
        Cycles c(g);
        // New cycles pass a slot. Slots are numbered first, so their
        // minimum vertex is always a slot. Input cycles were tested globally.
        int r=c.findCycle(slots,cap);
        if(!r)return false;
        (mask<0?blocked:finalbad)[r]++;
        if(r==32&&!shown){
            shown=true;cout<<"C32-only sample, child row@slots";
            V list=picked;if(ii>=0)list.push_back(ii);
            for(int j:list){cout<<" "<<places[j].id<<"@";for(int z:places[j].port)cout<<z;}
            cout<<" mask="<<max(mask,0)<<" cycle";for(int v:c.path)cout<<" "<<v;cout<<endl;
        }
        return true;
    }
    void finish(const G& g){
        visits[picked.size()]++;
        // Literal subset loop, even on empty slots. No single-edge pretests.
        for(int mask=0;mask<(1<<k);mask++){
            int deg=g[0].size();for(int i=0;i<k;i++)deg+=(mask>>i)&1;
            if(deg<3)continue;
            ++eligible;
            G h=g;for(int i=0;i<k;i++)if((mask>>i)&1)edge(h,0,i+1);
            if(mask&&bad(h,mask,-1))continue;
            V rename(h.size(),-1);int n=0;
            for(int i=1;i<=k;i++)if(!h[i].empty())rename[i]=n++;
            int b=n;
            for(int i=slots;i<(int)h.size();i++)rename[i]=n++;
            rename[0]=n++;
            Piece out{b,G(n)};
            for(int i=0;i<(int)h.size();i++)for(int j:h[i])if(j<i)edge(out.g,rename[i],rename[j]);
            int got=identify(out,Shape(out));
            if(got<0){
                cerr<<"MISSING n="<<n<<" b="<<b<<" mask="<<mask<<" children";
                for(int u:picked)cerr<<" "<<u;
                cerr<<endl;throw runtime_error("NOT CLOSED");
            }
            hit.insert(got);accepted++;
        }
    }
    // Each candidate must work with the whole current union.
    // Re-scan including the chosen placement, preserving repeated children.
    void more(const G& g,const V& prev,int start){
        finish(g);
        V good;
        for(int i=start;i<(int)prev.size();i++){
            int j=prev[i];
            bool reject=false;
            for(int e=0;e<10;e++)if(reach[j][e]&obstruction[picked.back()][e]){
                reject=true;break;
            }
            if(reject){furtherPruned++;continue;}
            if(!bad(join(g,j),-1,j))good.push_back(j);
        }
        for(int i=0;i<(int)good.size();i++){
            picked.push_back(good[i]);more(join(g,good[i]),good,i);picked.pop_back();
        }
    }
    void run(){
        prepare();G empty(slots);finish(empty);int progress=0;
        for(int a:first){
            int id=places[a].id;
            int L=mode=="min"?lo[id]:0;
            int R=mode=="all"?a+1:mode=="max"?hi[id]:places.size();
            Mask bans{};
            V order;
            for(int pair=0;pair<10;pair++){
                if(!reach[a][pair])continue;
                order.push_back(pair);
                for(int d=2;d<=14;d++)if(reach[a][pair]&(1<<d))
                    for(int s:{4,8,16})if(s-d>=2)bans[pair]|=1<<(s-d);
            }
            G g=join(empty,a);picked={a};finish(g);
            V good;tested+=R-L;
            for(int j=L;j<R;j++){
                bool clash=false;
                for(int pair:order)if(bans[pair]&reach[j][pair]){clash=true;break;}
                if(clash){fast++;continue;}
                if(!bad(join(g,j),-1,j))good.push_back(j);
            }
            for(int i=0;i<(int)good.size();i++){
                picked.push_back(good[i]);more(join(g,good[i]),good,i);picked.pop_back();
            }
            if(++progress%(mode=="all"?10000:2000)==0)cout<<"progress="<<progress<<" pairs="<<tested
                <<" after_filter="<<tested-fast<<" hits="<<hit.size()<<endl;
        }
        auto report=[](string s,const map<int,Count>&m){
            cout<<s;for(auto x:m)cout<<" "<<x.first<<"="<<x.second;cout<<endl;};
        cout<<"candidate_pairs="<<tested<<" clean_clean_rejected="<<fast<<" after_filter="<<tested-fast<<endl;
        cout<<"additional_clean_clean_prunes="<<furtherPruned<<endl;
        report("union_rejections",blocked);report("edge_subset_rejections",finalbad);
        report("unions_by_child_count",visits);
        cout<<"degree_eligible="<<eligible<<" legal_outputs="<<accepted<<" distinct_outputs="<<hit.size()
            <<" missing=0"<<endl;
        check(hit.size()==li.size(),"unused entries");
        cout<<"CLOSED"<<endl;
    }
};
int main(int argc,char** argv){
    try{
        check(argc==4,"usage: verifier 3|4 types.json min|max|all");
        int k=stoi(argv[1]);string mode=argv[3];
        check((k==3||k==4)&&(mode=="min"||mode=="max"||mode=="all"),"bad arguments");
        Audit(k,argv[2],mode).run();
    }catch(const exception& e){cerr<<e.what()<<endl;return 1;}
}
