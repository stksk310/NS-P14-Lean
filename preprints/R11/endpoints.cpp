// Two-stamp ranges and characteristic-free ranks of truncated multiplication.
// Compile g++ -O3 -std=c++17 endpoints.cpp -o endpoints, assertions enabled.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
using namespace std;
using U=__uint128_t;
using Z=long long;
constexpr int N=127;
U bit(int i){assert(0<=i&&i<N);return U(1)<<i;}
int pop(U x){return __builtin_popcountll(x)+__builtin_popcountll(x>>64);}
int first(U x){assert(x);return (uint64_t)x?__builtin_ctzll(x):64+__builtin_ctzll(x>>64);}
int length(U x){return (x>>64)?128-__builtin_clzll(x>>64):64-__builtin_clzll(x);}
int best=0; U basis=0;
// If the first uncovered integer is g, the next stamp is at most g.
void stamps(U A,U sums,int n){
 int g=first(~sums);
 if(!n){if(g-1>best){best=g-1;basis=A;}return;}
 for(int i=length(A);i<=g;i++){
   assert(i<N);
   stamps(A|bit(i),sums|(A<<i)|(2*i<128?(U(1)<<(2*i)):0),n-1);
 }
}
mt19937 rng(1911);
const int M=12;
Z det(U A,U H,int goal,int style){
 // l=1 or l=1 +/- y^a. Use coefficients z of v/l.
 int z[N]={},q=length(H);
 int step=style?1+rng()%(q-1):0;
 if(!(A&bit(step)))step=1;
 for(int i=1;i<q;i++){
   if(A&bit(i))z[i]=int(rng()%3)-1;
   if(step&&i>=step)z[i]+=(style==1?1:-1)*z[i-step];
   if(abs(z[i])>2)return 0;
 }
 assert(goal<=M);
 Z m[N][N];
 int r=0,c=0;
 for(U h=H;h;h&=h-1){
   int i=first(h);c=0;
   for(U a=A-1;a;a&=a-1){
     int j=first(a);
     m[r][c++]=i>j?z[i-j]:0;
   }
   r++;
 }
 Z last=1;int k=0;
 for(int ij=0;ij<c&&k<goal;ij++){
   int j=c-1-ij;
   int row=k;while(row<r&&!m[row][j])row++;
   if(row==r)continue;
   if(row!=k)for(int w=0;w<c;w++)swap(m[row][w],m[k][w]);
   Z pivot=m[k][j];
   for(int v=k+1;v<r;v++)for(int w=0;w<j;w++){
     __int128 x=(__int128)pivot*m[v][w]-(__int128)m[v][j]*m[k][w];
     assert(x%last==0);x/=last;
     assert(x>=-(Z(1)<<55)&&x<=(Z(1)<<55));
     m[v][w]=Z(x);
   }
   last=pivot;k++;
 }
 return k<goal?0:abs(last);
}
Z counts[8];
bool leaf(U A,U H,int goal){
 counts[0]++;
 int e=length(H)-1;
 // The leading antidiagonal of a last-row relation.
 int pairs=0;
 for(U a=A;a;a&=a-1)pairs+=!!(A&bit(e-first(a)));
 if(pairs>=goal-1){counts[1]++;return true;}
 int total=0;
 for(U a=A-1;a;a&=a-1){
   int hits=pop((A<<first(a))&H);
   if(hits>=goal){counts[2]++;return true;}
   total+=hits;
 }
 assert(total>=pop(H));
 Z g=0;
 for(int trial=0;trial<500;trial++){
   counts[4]++;
   g=gcd(g,det(A,H,goal,trial<12?0:trial%3));
   if(g==1){counts[3]++;return true;}
 }
 cerr<<"unresolved "<<pop(H)<<" goal "<<goal<<" gcd "<<g<<" holes";
 for(U h=H;h;h&=h-1)cerr<<" "<<first(h);
 cerr<<endl;return false;
}
void grow(U A,U H,U sums,int left,int limit,int goal,int lower){
 int p=length(A|H);
 if(!left){if(!leaf(A,H,goal))exit(2);return;}
 if(p+left-1>limit)return;
 int e=pop(H);
 // All earlier jumps are known by induction.
 int cap[]={0,1,2,5,8,11,14,19,24,31,36,43};
 while(cap[lower]<e)lower++;
 if(left==1&&(A&bit(p-1)))return;
 if(lower+2==goal && left>=2){
   // An additional interval of length 2 followed by 2 holes
   // forces 2 independent new rows. Without such an interval,
   // at most one letter is inserted before the penultimate hole.
   // If the old sums and one inserted letter cannot do it, prune.
   U needed=(bit(p+left)-bit(p))&~sums;
   if(needed){
     bool ok=false;
     for(int z=p;z<=first(needed);z++){
       U add=bit(z)|(A<<z);
       if(2*z<127)add|=bit(2*z);
       if(!(needed&~add)&&((sums|add)&bit(p+left))){ok=true;break;}
     }
     if(!ok)return;
   }
 }
 if(p>=2*e+2*goal-lower-1 && left>=goal-lower)return;
 // A new retained run followed by holes must provide new pivots.
 
 if(lower+1==goal && ((~sums)&(bit(p+left)-bit(p))))return;
 if((sums&bit(p))){
   int pairs=0;
   for(U a=A;a;a&=a-1)pairs+=!!(A&bit(p-first(a)));
   // A dependent new row would have rank at least pairs+1.
   int b=lower+(pairs>=lower || (A&bit(p-1)));
   if(b>=goal){counts[7]++;}
   if(b<goal){
     U h=H|bit(p); bool resolved=false;
     // A full rank minor on any prefix works for the whole end.
     if(left>1&&pop(h)>b){
       for(U a=A-1;a;a&=a-1){
         b=max(b,pop((A<<first(a))&h)); if(b>=goal){resolved=true;counts[5]++;break;}
       }
       if(!resolved && b<pop(h) && pop(A)>b+1 && (left>3 || pop(h)<=goal+1)){
         int target=min({pop(h),pop(A)-1,goal});
         Z g=0;
         for(int i=0;i<3 && g!=1;i++)g=gcd(g,det(A,h,target,0));
         if(g==1)b=target;
         if(b>=goal){resolved=true;counts[6]++;}
       }
     }
     if(!resolved)grow(A,h,sums,left-1,limit,goal,b);
   }
 }
 if(lower+2==goal && left>=2 && (A&bit(p-1)) && H)return;
 if(left>=2 && lower+1<goal && p+left<=limit){
   U ss=sums|(A<<p);
   if(2*p<128)ss|=U(1)<<(2*p);
   grow(A|bit(p),H,ss,left,limit,goal,lower);
 }
}
int main(){
 int maxd=11;
 int prev=0;
 for(int d=1;d<=maxd;d++){
   best=0;basis=0;stamps(3,7,d-1);
   cout<<"d "<<d<<" through "<<best-d<<" basis";
   for(U a=basis;a;a&=a-1)cout<<" "<<first(a);
   cout<<endl;
   int b=prev+1;
   if(d>=2){
     fill(counts,counts+8,0);
     int limit=2*b+d-3;
     assert(limit+1<N);
     grow(3,0,7,b,limit,d,0);
     cout<<"jump "<<b<<" candidates "<<counts[0]<<" antidiagonal "<<counts[1]
         <<" shifts "<<counts[2]<<" gcd "<<counts[3]<<" trials "<<counts[4]<<" prefix shift "<<counts[5]<<" prefix gcd "<<counts[6]<<" forced "<<counts[7]<<endl;
     assert(counts[0]==counts[1]+counts[2]+counts[3]);
   }
   prev=best-d;
 }
}
