#include <algorithm>
#include <cstdint>
using I=int64_t;
// Each row was already geometry-validated: g=400/800, 0<=lo<g.
// All computations below use the exact scale 256*g (512*g at midpoint).
extern "C" int verify_vertices(const I* rows, int n) {
  for(int j=0;j<n;++j){
    auto r=rows+10*j; I g=r[0], m=r[6], d=r[7], lo[5];
    if(g!=400 && g!=800) return j;
    if(m<17 || m>31 || d<=0 || d>32*32*256*g) return j;
    for(int k=0;k<5;k++){lo[k]=r[k+1];if(lo[k]<0||lo[k]>=g)return j;}
    I base[32]={}, pick[16]={};
    for(int k=1;k<32;k++){int bit=__builtin_ctz((unsigned)k);base[k]=base[k&(k-1)]+lo[bit];}
    for(int k=1;k<16;k++){
      I s=2*base[k]+__builtin_popcount((unsigned)k);
      I a=256*g+128*s,c=456*g-384*s,cap=306*g;
      pick[k]=(a<=c && a<=cap)?0:(c<=cap?1:2);
    }
    I sum=0;
    for(int v=0;v<32;v++){
      I s=base[m]+__builtin_popcount((unsigned)(v&m));
      I newcap=std::min(128*g+128*s,228*g-384*s);
      I upper=153*g-96*(lo[2]+((v>>2)&1));
      for(int k=1;k<16;k++){
        I q=base[k]+__builtin_popcount((unsigned)(v&k));
        I a=pick[k]==0?128*g+128*q:pick[k]==1?228*g-384*q:153*g;
        upper=std::max(upper,a);
      }
      I cube=256*(base[31]+__builtin_popcount((unsigned)v)+2*(lo[4]+((v>>4)&1)));
      sum+=newcap-std::max(upper,cube);
    }
    if(sum!=8*d)return j;
  }
  return -1;
}

