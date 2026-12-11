// V133: exact integer continuous two-source union verifier and strict obstruction.
// g++ -O3 -std=c++17 F086-v133-joint-cover.cpp -o v133
// ./v133 6 2 99000 100500 100000
// units 1e-6; continuous REAL boxes, not lattice samples.
#include <algorithm>
#include <array>
#include <iostream>
#include <vector>
#include <cstdlib>
using namespace std; using ll=long long;
struct Box {array<int,10> lo{},hi{};int depth=0;};
struct Con {array<int,10>a{};int b;};
struct Part {int a,b,c;}; using Interval=pair<int,int>;
ll fl(ll a,ll b){if(b<0)a=-a,b=-b;return a/b-(a<0&&a%b!=0);}
ll ce(ll a,ll b){return -fl(-a,b);}
vector<Interval> merge(vector<Interval> v){sort(v.begin(),v.end());vector<Interval> out;for(auto [l,h]:v){if(out.empty()||l>out.back().second)out.push_back({l,h});else out.back().second=max(out.back().second,h);}return out;}
// closed superset of complement for nondegenerate source bands
vector<Interval> gaps(const vector<Interval>& safe,int lo,int hi){vector<Interval> out;int x=lo;for(auto [l,h]:safe){if(h<x)continue;if(l>hi)break;if(l>x)out.push_back({x,min(hi,l)});x=max(x,h);if(x>=hi)return out;}if(x<hi)out.push_back({x,hi});return out;}
bool intersects(const vector<Interval>& g,int l,int h){for(auto [a,b]:g)if(a<=h&&l<=b)return true;return false;}
bool sourcecover(const vector<Interval>& safe,int ns,int low,int high){auto sg=gaps(safe,low,high);if(sg.empty())return true;if(ns==1)return false;auto pg=gaps(safe,2*low,2*high);if(pg.empty())return true;for(size_t i=0;i<sg.size();i++)for(size_t j=i;j<sg.size();j++){auto [a,b]=sg[i];auto [c,d]=sg[j];if(intersects(pg,a+c,b+d))return false;}return true;}
int main(int argc,char**argv){int n=atoi(argv[1]),ns=atoi(argv[2]),low=atoi(argv[3]),high=atoi(argv[4]);ll budget=atoll(argv[5]);if(n<1||n>10||ns<1||ns>2||low>=high)return 2;int full=(1<<n)-1;vector<Con> cons;for(int i=0;i<n-1;i++){Con c{};c.a[i]=-1;c.a[i+1]=1;c.b=0;cons.push_back(c);}for(int i=0;i<n;i+=2){Con c{};for(int j=0;j<i;j++)c.a[j]=1;c.a[i]=3;c.b=596060;cons.push_back(c);}for(int sign:{-1,1}){Con c{};for(int j=0;j<n;j++)c.a[j]=sign;c.b=sign==1?596050:-479990;cons.push_back(c);}vector<Part> parts;for(int a=0;a<=full;a++)for(int b=(full^a);;b=(b-1)&(full^a)){parts.push_back({a,b,full^a^b});if(!b)break;}Box init;for(int j=0;j<n;j++)init.hi[j]=j<2?194000:98000;vector<Box> stack{init};ll visited=0,covered=0,empty=0,split=0,failed=0;int maxdepth=0;while(!stack.empty()){Box x=stack.back();stack.pop_back();visited++;maxdepth=max(maxdepth,x.depth);bool bad=false;for(int pass=0;pass<5;pass++){bool ch=false;for(auto &r:cons){ll m=0;for(int i=0;i<n;i++)m+=(ll)r.a[i]*(r.a[i]>=0?x.lo[i]:x.hi[i]);if(m>r.b){bad=true;break;}for(int i=0;i<n;i++){int v=r.a[i];if(!v)continue;ll z=r.b-(m-(ll)v*(v>0?x.lo[i]:x.hi[i]));if(v>0){int y=ce(z,v);if(y<x.hi[i])x.hi[i]=y,ch=true;}else{int y=fl(z,v);if(y>x.lo[i])x.lo[i]=y,ch=true;}if(x.lo[i]>x.hi[i]){bad=true;break;}}if(bad)break;}if(bad||!ch)break;}if(bad){empty++;continue;}
int H[1<<10]={},L[1<<10]={};for(int s=1;s<=full;s++){int i=__builtin_ctz((unsigned)s);H[s]=H[s&(s-1)]+x.hi[i];L[s]=L[s&(s-1)]+x.lo[i];}vector<Interval> v;bool ok=false;for(auto t:parts){ll a=H[t.a],b=H[t.b],c=H[t.c];ll g2=b+2*c,g3=a+5*b+2*c,g4=16*a+73*b+39*c;ll R=596050;g2=min(g2,2*R-2*L[t.a]-L[t.b]);g3=min(g3,5*R-4*L[t.a]-3*L[t.c]);g4=min(g4,73*R-57*L[t.a]-34*L[t.c]);ll l=a+1,h=min({fl(999979-g2,2),1781220-g3,fl(31999450-g4,23),333333LL});if(l>h)continue;if(l<=low&&high<=h){ok=true;break;}if(h>=low&&l<=ns*high)v.emplace_back(l,h);}if(!ok)ok=sourcecover(merge(v),ns,low,high);
if(ok){covered++;continue;}int i=0;for(int j=1;j<n;j++)if(x.hi[j]-x.lo[j]>x.hi[i]-x.lo[i])i=j;int width=x.hi[i]-x.lo[i];if(width<=1||visited>=budget){failed++;cout<<"STOP ";for(int k=0;k<n;k++)cout<<x.lo[k]<<":"<<x.hi[k]<<" ";cout<<"\n";break;}int mid=(x.lo[i]+x.hi[i])/2;Box y=x;x.hi[i]=mid;y.lo[i]=mid;x.depth++;y.depth++;stack.push_back(x);stack.push_back(y);split++;}
cout<<"n="<<n<<" ns="<<ns<<" band="<<low<<":"<<high<<" visited="<<visited<<" covered="<<covered<<" empty="<<empty<<" split="<<split<<" maxdepth="<<maxdepth<<" pending="<<stack.size()<<" failed="<<failed<<"\n";return failed?1:0;}
