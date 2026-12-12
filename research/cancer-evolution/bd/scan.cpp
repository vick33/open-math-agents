#include <cstdio>
#include <cmath>
#include <vector>
#include <array>
using namespace std;
struct Spec { int d,id; double l[33]; };
vector<Spec> specs[33];
int main(){
for(int n=1;n<=31;n++) for(int mask=0;mask<(1<<(n/2));mask++){
 Spec s={0,mask,{}};
 for(int i=1;i<n;i++)if(mask>>(min(i,n-i)-1)&1){
 s.d++; for(int k=1;k<n;k++)s.l[k]+=1-cos(2*acos(-1.)*i*k/n);}
 specs[n].push_back(s);}
long long count=0;
for(int n=3;n<=32;n++) for(int m=1;m<=n/2;m++) if(n%m==0)for(int a=1;a<=n/m/2;a++){
 int b=n/m-a;
 for(auto &A:specs[m*a])for(auto &B:specs[m*b]){
 if((a==b && A.id>B.id)||a+B.d==b+A.d)continue;
 double u=1./(b+A.d),v=1./(a+B.d),w=a*u+b*v;
 double x=A.d*u+b*v,y=B.d*v+a*u;
 double c=-a*x*x-b*y*y;
 if(A.d)c+=a*A.d*u*(x-u)*x/(1-u);
 if(B.d)c+=b*B.d*v*(y-v)*y/(1-v);
 c+=a*b*(u+v)*((x-v)*y+(y-u)*x)/(2-u-v);
 // filter after checking
 double ra=pow(b*v/w,2)/(b*u*v),rb=pow(a*u/w,2)/(a*u*v);
 for(int k=1;k<a*m;k++)if(k%a)ra+=1/(u*u*A.l[k]+b*u*v);
 for(int k=1;k<b*m;k++)if(k%b)rb+=1/(v*v*B.l[k]+a*u*v);
 bool bad=false;
 for(int k=1;k<m;k++){
 double s=u*u*A.l[a*k]+b*u*v,t=v*v*B.l[b*k]+a*u*v,det=s*t-a*b*u*u*v*v;
 if(det<1e-14){bad=true;break;}
 ra+=t/det; rb+=s/det;
 }
 if(bad)continue;
 count++;
 if(fabs(ra/a-rb/b)<1e-9)printf("n=%d m=%d a=%d b=%d masks=%d,%d deg=%d,%d coef=%.9g R=%.12g\n",n,m,a,b,A.id,B.id,A.d+b,B.d+a,c/n,ra/a/m);
 }}
fprintf(stderr,"scanned %lld\n",count);}
