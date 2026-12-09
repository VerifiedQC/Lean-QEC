// Untrusted exhaustive minimum-logical-support search; not a Lean certificate.
#include <array>
#include <bitset>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
#include <algorithm>
#include <set>
#include <cstdlib>
#include <unordered_map>
using Bits=std::bitset<1024>;
struct Search {
 int n,m,w,c=0,mode,requested; int l=0, gridm=0,maxcycle=8,rootcycle=0; std::set<std::vector<int>> cycles; uint64_t nodes=0,limit; bool stopped=false,found=false;
 std::vector<std::vector<int>> rows,cols,stabs,sc;
 std::vector<int> syndrome,overlap,support,witness; std::vector<bool> tieAllowed;
 std::array<Bits,1024> basis{}; Bits selected,forbidden;
 bool reflection=false;std::vector<int> rootCanonical;
 int unsat=0;
 uint64_t sig=0;std::vector<uint64_t> colSig;
 std::unordered_map<uint64_t,std::vector<std::pair<int,int>>> pairs;
 void prepare_pairs(){
  auto mix=[](uint64_t x){x+=0x9e3779b97f4a7c15ULL;x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;x=(x^(x>>27))*0x94d049bb133111ebULL;return x^(x>>31);};
  colSig.assign(n,0);for(int q=0;q<n;++q)for(int r:cols[q])colSig[q]^=mix(r);
  pairs[0].push_back({-1,-1});for(int q=0;q<n;++q){pairs[colSig[q]].push_back({q,-1});for(int t=q+1;t<n;++t)pairs[colSig[q]^colSig[t]].push_back({q,t});}
 }
 bool finish_pair(uint64_t target,int remaining,int extra){
  auto it=pairs.find(target);if(it==pairs.end())return false;
  for(auto [a,b]:it->second){
   if((a>=0)+(b>=0)>remaining)continue;
   bool ok=true;for(int q:{a,b})if(q>=0&&(q==extra||selected[q]||forbidden[q]))ok=false;
   if(!ok)continue;
   for(int q:{extra,a,b})if(q>=0){toggle(q);support.push_back(q);}
   if(!unsat&&!trivial()){found=true;witness=support;}
   for(int q:{b,a,extra})if(q>=0){support.pop_back();toggle(q);}
   if(found)return true;
  }return false;
 }

 void toggle(int q) {selected.flip(q);if(!colSig.empty())sig^=colSig[q]; for(int r:cols[q]){syndrome[r]^=1;unsat+=syndrome[r]?1:-1;}}
 bool trivial(){Bits x=selected;for(int q=n-1;q>=0;--q)if(x[q]){if(basis[q].none())return false;x^=basis[q];}return true;}

 bool shorter_cycle(int q){
  if(rootcycle<=3)return false;
  for(size_t k=0;k+1<cols[q].size();++k){
   std::array<int,1024> dist;dist.fill(-1);int queue[1024],head=0,tail=0;
   int start=cols[q][k];queue[tail++]=start;dist[start]=0;
   while(head<tail){int r=queue[head++];if(dist[r]>=rootcycle-2)continue;
    for(int v:rows[r])if(selected[v])for(int next:cols[v])if(dist[next]<0){
     dist[next]=dist[r]+1;
     for(size_t j=k+1;j<cols[q].size();++j)if(next==cols[q][j])return true;
     queue[tail++]=next;
    }
   }
  }return false;
 }
 bool eligible(int q){
  if(selected[q]||forbidden[q])return false;
  if(mode>=3)for(int r:sc[q]){
   int t=2*(overlap[r]+1),sz=int(stabs[r].size());if(t>sz)return false;

  }
  return true;
 }
 void dfs(){
  if(stopped||found)return;
  if(++nodes>limit){stopped=true;return;}
  if(int(support.size())>w)return;
  if(!unsat){if(!trivial()){found=true;witness=support;}return;}
  int remaining=w-int(support.size());
  if(remaining<=0 || (mode>=2 && unsat>remaining*c))return;
  int best=-1,degree=1025;
  for(int r=0;r<m;++r)if(syndrome[r]){int d=0;for(int q:rows[r])d+=eligible(q);if(d<degree){best=r;degree=d;if(!d)return;}}
  if(!pairs.empty() && remaining<=3){
   if(remaining<=2){finish_pair(sig,remaining,-1);return;}
   for(int q:rows[best])if(!selected[q]&&!forbidden[q])if(finish_pair(sig^colSig[q],2,q))return;
   return;
  }
  if(mode>=2 && unsat>remaining){
   int maxcover=1;
   for(int r=0;r<m && maxcover<c;++r)if(syndrome[r])for(int q:rows[r])if(eligible(q)){
    int count=0;for(int rr:cols[q])count+=syndrome[rr];maxcover=std::max(maxcover,count);if(maxcover==c)break;
   }
   if(unsat>remaining*maxcover)return;
  }
  std::vector<int> excluded;
  for(int q:rows[best])if(eligible(q)){
   bool valid=true;
   if(mode>=3)for(int r:sc[q])if(2*(overlap[r]+1)>int(stabs[r].size())){valid=false;break;}
   if(valid && rootcycle && earlier_cycle(q))valid=false;
   if(valid){for(int r:sc[q])++overlap[r];toggle(q);support.push_back(q);dfs();support.pop_back();toggle(q);for(int r:sc[q])--overlap[r];}
   forbidden.set(q);excluded.push_back(q);
   if(stopped||found)break;
  }
  for(int q:excluded)forbidden.reset(q);
 }

 std::vector<int> canonical(const std::vector<int>& v){
  std::vector<int> best;
  for(int anchor:v)for(int sign:{1,-1}){
   if(sign==-1&&!reflection)continue;
   std::vector<int> t;int x=(anchor%(n/2))/gridm,y=anchor%gridm;
   for(int q:v)t.push_back((q/(n/2))*(n/2)+(((q%(n/2))/gridm-x+l)%l)*gridm+(sign*(q%gridm-y)+gridm)%gridm);
   std::sort(t.begin(),t.end());if(best.empty()||t<best)best=t;
  }return best;
 }
 bool earlier_cycle_dfs(int start,int last,int incoming,std::vector<int>&path,std::vector<int>&checks){
  for(int r:cols[last])if(r!=incoming && std::find(checks.begin(),checks.end(),r)==checks.end()){
   if(path.size()>=3 && std::find(cols[start].begin(),cols[start].end(),r)!=cols[start].end()){
    if(path.size()<size_t(rootcycle)||canonical(path)<rootCanonical)return true;
   }
   if(path.size()>=size_t(rootcycle))continue;
   for(int q:rows[r])if(selected[q] && q!=last && std::find(path.begin(),path.end(),q)==path.end()){
    path.push_back(q);checks.push_back(r);bool bad=earlier_cycle_dfs(start,q,r,path,checks);checks.pop_back();path.pop_back();if(bad)return true;
   }
  }return false;
 }
 bool earlier_cycle(int q){std::vector<int> p{q},c;return earlier_cycle_dfs(q,q,-1,p,c);}
 void cycle_dfs(int start,int last,int incoming,std::vector<int>&path,std::vector<int>&checks){
  if(path.size()>=3){
   for(int r:cols[last])if(r!=incoming && std::find(checks.begin(),checks.end(),r)==checks.end() && std::find(cols[start].begin(),cols[start].end(),r)!=cols[start].end()){
    cycles.insert(canonical(path));return;
   }
  }
  for(int r:cols[last])if(r!=incoming){
   if(std::find(checks.begin(),checks.end(),r)!=checks.end())continue;
   if(path.size()>=3 && std::find(cols[start].begin(),cols[start].end(),r)!=cols[start].end()){
    cycles.insert(canonical(path));continue;
   }
   if(path.size()>=size_t(maxcycle))continue;
   for(int q:rows[r])if(q!=last && q!=start && std::find(path.begin(),path.end(),q)==path.end()){
    // A chord would expose a shorter cycle, so shortest cycles suffice.
    bool ok=true;
    for(int k:cols[q]){
     int hits=0;for(int v:path)hits+=std::find(cols[v].begin(),cols[v].end(),k)!=cols[v].end();
     if(k==r){if(hits!=1)ok=false;}
     else if(hits && !(hits==1 && std::find(cols[start].begin(),cols[start].end(),k)!=cols[start].end()))ok=false;
    }
    if(!ok)continue;
    path.push_back(q);checks.push_back(r);cycle_dfs(start,q,r,path,checks);checks.pop_back();path.pop_back();
   }
  }
 }
 void run_cycles(){
  // Cubic Moore lower bounds for girths 4..9: 6,10,14,22,30,46.
  if(w<6)maxcycle=3;else if(w<10)maxcycle=4;else if(w<14)maxcycle=5;else if(w<22)maxcycle=6;else if(w<30)maxcycle=7;

  for(int root:{0,n/2}){std::vector<int> p{root},c;cycle_dfs(root,root,-1,p,c);}
  std::cerr<<"cycle_orbits "<<cycles.size()<<"\n";
  for(int k=3;k<=8;++k){int count=0;for(auto &v:cycles)count+=v.size()==size_t(k);std::cerr<<"cycle_size "<<k<<" orbits "<<count<<"\n";}
  int part=std::getenv("BB_PART")?std::stoi(std::getenv("BB_PART")):0;
  int parts=std::getenv("BB_PARTS")?std::stoi(std::getenv("BB_PARTS")):1;
  if(parts<=0||part<0||part>=parts)throw std::runtime_error("bad partition");
  uint64_t done=0,index=0;
  std::vector<std::vector<int>> ordered(cycles.begin(),cycles.end());
  std::sort(ordered.begin(),ordered.end(),[](const auto&a,const auto&b){return a.size()!=b.size()?a.size()<b.size():a<b;});
  for(auto &v:ordered){if(index++%parts!=part)continue;rootcycle=int(v.size());rootCanonical=v;
   tieAllowed.assign(stabs.size(),true);for(int q:v)for(int r:sc[q])tieAllowed[r]=false;
   bool valid=true;
   for(int q:v){for(int r:sc[q])++overlap[r];toggle(q);support.push_back(q);}
   for(size_t r=0;r<stabs.size();++r)if(2*overlap[r]>int(stabs[r].size()))valid=false;
   if(valid)dfs();
   for(int q:v){for(int r:sc[q])--overlap[r];toggle(q);}support.clear();
   ++done;if(done%1==0)std::cerr<<"cycles_done "<<done<<" nodes "<<nodes<<"\n";
   if(stopped||found)break;
  }
 }
 void runroot(int q){support={q};toggle(q);for(int r:sc[q])++overlap[r];dfs();for(int r:sc[q])--overlap[r];toggle(q);support.clear();}
};
int main(int argc,char**argv){
 if(argc!=5 && argc!=7){std::cerr<<"usage: search matrix.txt cutoff mode(0..3) node_limit\n";return 2;}
 Search s;s.w=std::stoi(argv[2]);s.requested=s.w;s.mode=std::stoi(argv[3]);s.limit=std::stoull(argv[4]);std::ifstream f(argv[1]);int z;f>>s.n>>s.m>>z;if(!f||s.n>1024||s.m>1024||s.mode<0||s.mode>4)return 2;
 s.rows.resize(s.m);s.cols.resize(s.n);s.sc.resize(s.n);s.stabs.resize(z);s.syndrome.resize(s.m);s.overlap.resize(z);
 for(int r=0;r<s.m;++r){int d;f>>d;while(d--){int q;f>>q;s.rows[r].push_back(q);s.cols[q].push_back(r);}}
 for(int r=0;r<z;++r){int d;f>>d;Bits x;while(d--){int q;f>>q;s.stabs[r].push_back(q);s.sc[q].push_back(r);x.flip(q);}for(int q=s.n-1;q>=0;--q)if(x[q]){if(s.basis[q].none()){s.basis[q]=x;break;}x^=s.basis[q];}}
 for(auto&col:s.cols)s.c=std::max(s.c,int(col.size()));

 bool symmetry=s.mode>=1 && !std::getenv("BB_NO_SYMMETRY");
 if(symmetry){
  if(argc==7){s.l=std::stoi(argv[5]);s.gridm=std::stoi(argv[6]);}
  else if(s.n==72){s.l=6;s.gridm=6;}else if(s.n==144){s.l=12;s.gridm=6;}else if(s.n==784){s.l=28;s.gridm=14;}else return 2;
  if(s.l*s.gridm*2!=s.n)return 2;
  for(auto *rs:{&s.rows,&s.stabs}){
   std::set<std::vector<int>> original;for(auto row:*rs){std::sort(row.begin(),row.end());original.insert(row);}
   for(int axis=0;axis<2;++axis)for(auto row:*rs){
    for(int &q:row){int block=q/(s.n/2),x=(q%(s.n/2))/s.gridm,y=q%s.gridm;
     q=block*(s.n/2)+((x+(axis==0))%s.l)*s.gridm+(y+(axis==1))%s.gridm;}
    std::sort(row.begin(),row.end());if(!original.count(row))return 2;
   }
  }
 }
 if(symmetry){
  s.reflection=true;
  for(auto *rs:{&s.rows,&s.stabs}){
   std::set<std::vector<int>> original;for(auto row:*rs){std::sort(row.begin(),row.end());original.insert(row);}
   for(auto row:*rs){for(int &q:row)q=(q/(s.n/2))*(s.n/2)+((q%(s.n/2))/s.gridm)*s.gridm+(s.gridm-q%s.gridm)%s.gridm;
    std::sort(row.begin(),row.end());if(!original.count(row))s.reflection=false;}
  }
 }
 if(s.mode==4){
  if(!symmetry||s.w>45)return 2;
  for(auto &col:s.cols)if(col.size()!=3)return 2;
  for(int i=0;i<s.m;++i)for(int j=i+1;j<s.m;++j){int common=0;for(int q:s.rows[i])common+=std::find(s.rows[j].begin(),s.rows[j].end(),q)!=s.rows[j].end();if(common>1)return 2;}
 }
 bool odd=true;for(auto &col:s.cols)odd &= col.size()%2==1;if(odd && s.w%2)--s.w;
 s.prepare_pairs();
 auto start=std::chrono::steady_clock::now();
 // mode>=1 assumes the input generator verified independent translations
 // of both halves act as automorphisms of the checks and stabilizers.
 if(s.mode==4){if(argc!=7)return 2;s.l=std::stoi(argv[5]);s.gridm=std::stoi(argv[6]);if(s.l*s.gridm*2!=s.n)return 2;s.run_cycles();}
 else if(symmetry){s.runroot(0);for(int q=0;q<s.n/2;++q)s.forbidden.set(q);s.runroot(s.n/2);}
 else for(int q=0;q<s.n&&!s.stopped&&!s.found;++q){s.runroot(q);s.forbidden.set(q);}
 double seconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
 std::cout<<"{\"status\":\""<<(s.found?"counterexample":s.stopped?"incomplete":"excluded")<<"\",\"nodes\":"<<s.nodes<<",\"seconds\":"<<seconds<<",\"cutoff\":"<<s.w<<",\"mode\":"<<s.mode<<",\"support\":[";
 for(size_t i=0;i<s.witness.size();++i)std::cout<<(i?",":"")<<s.witness[i];std::cout<<"]}\n";
 return s.stopped?3:0;
}
