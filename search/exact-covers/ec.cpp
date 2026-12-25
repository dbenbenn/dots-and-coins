// ec: exact cover of Q by traces.  stdin: n W T, T lines of W hex words (traces on U), then queries: W hex words = Q.
// output per query: 1 k idx... (cover) or 0, and node count.
#include <cstdio>
#include <vector>
#include <cstdint>
#include <algorithm>
#include <unordered_map>
#include <string>
#include <chrono>
using namespace std; typedef uint64_t u64; const int MW=6; struct B{u64 w[MW];};
int n,W; long nodes; vector<int> sol; long LIM=-1;
static bool rec(const vector<pair<B,int>>&c,const B&un){ nodes++; if(LIM>0&&nodes>LIM) return false;
  bool e=true; for(int k=0;k<W;k++) if(un.w[k]) e=false; if(e) return true;
  static thread_local int cnt[64*MW]; int best=1<<30,bp=-1; fill(cnt,cnt+64*W,0);
  for(auto&x:c) for(int k=0;k<W;k++){ u64 m=x.first.w[k]; while(m){ cnt[64*k+__builtin_ctzll(m)]++; m&=m-1; } }
  for(int k=0;k<W;k++){ u64 m=un.w[k]; while(m){ int p=64*k+__builtin_ctzll(m); m&=m-1; if(cnt[p]<best){best=cnt[p];bp=p;} } }
  if(best==0) return false;
  vector<pair<B,int>> d; d.reserve(c.size());
  for(auto&x:c) if(x.first.w[bp>>6]>>(bp&63)&1){ B u=un; for(int k=0;k<W;k++) u.w[k]&=~x.first.w[k]; d.clear();
    for(auto&y:c){ bool ok=true; for(int k=0;k<W;k++) if(y.first.w[k]&x.first.w[k]){ok=false;break;} if(ok) d.push_back(y);} 
    sol.push_back(x.second); if(rec(d,u)) return true; sol.pop_back(); }
  return false; }
int main(int argc,char**argv){ int T; if(argc>1) LIM=atol(argv[1]); if(scanf("%d %d %d",&n,&W,&T)!=3) return 2; vector<B> t(T,B{});
  for(auto&x:t) for(int k=0;k<W;k++) if(scanf("%lx",&x.w[k])!=1) return 2;
  B q{}; while(true){ for(int k=0;k<W;k++) if(scanf("%lx",&q.w[k])!=1) return 0;
    auto t0=chrono::steady_clock::now(); unordered_map<string,int> seen; vector<pair<B,int>> c;
    for(int i=0;i<T;i++){ B x{}; bool nz=false; for(int k=0;k<W;k++){ x.w[k]=t[i].w[k]&q.w[k]; nz|=x.w[k]!=0; } if(!nz) continue; string s((char*)x.w,8*W); if(seen.emplace(s,i).second) c.push_back({x,i}); }
    nodes=0; sol.clear(); bool r=rec(c,q); if(!r&&LIM>0&&nodes>LIM) printf("-1"); else printf("%d",r?1:0); if(r){ printf(" %zu",sol.size()); for(int s:sol) printf(" %d",s);} 
    printf(" | nodes %ld cands %zu secs %.3f\n",nodes,c.size(),chrono::duration<double>(chrono::steady_clock::now()-t0).count()); fflush(stdout); } }
