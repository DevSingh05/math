// Independent completeness check for the matrix list, with p sorted.
// Write beta for the eigenvalue +/-2. The diagonal entries are <= 3
// by primitivity and Mp=4p. The trace is 2 or 6, so the sum of the
// three opposite-edge products is at most 9 or 4 respectively, from
// the sum of the principal minors. By det M=0 the sum of the two
// directed triple products is at most 2*9 or 3*4 respectively. Every
// positive off-diagonal entry belongs to a cycle of length two or three,
// hence is <=18. The sorted positive p bounds entries above the diagonal.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <set>
using namespace std;
using Matrix = array<int,9>;
bool connected(const Matrix &m){
    for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j){
        int k=3-i-j;
        if(!m[3*i+j] && !(m[3*i+k] && m[3*k+j]))return false;
    }
    return true;
}
int main(){
    set<Matrix> expected, actual;
    long long tested=0;
    for(int beta:{-2,2})for(int a=0;a<4;a++)for(int b=0;b<4;b++){
        int c=4+beta-a-b;
        if(c<0||c>3)continue;
        for(int d=0;d<=4-a;d++)for(int e=0;e<=4-a-d;e++)
        for(int f=0;f<=18;f++)for(int g=0;g<=4-b;g++)
        for(int h=0;h<=18;h++)for(int i=0;i<=18;i++){
            ++tested;
            Matrix m{a,d,e,f,b,g,h,i,c};
            if(a*b+b*c+c*a-d*f-e*h-g*i != 4*beta)continue;
            if(a*b*c+d*g*h+e*f*i != c*d*f+b*e*h+a*g*i)continue;
            if(!connected(m))continue;
            // Trace positive gives a self-loop. Strong connectivity
            // then gives primitivity. Cross the first two rows of M-4I.
            int x=d*g+e*(4-b), y=e*f+g*(4-a), z=(4-a)*(4-b)-d*f;
            assert(min({x,y,z})>0);
            if(x<=y&&y<=z)expected.insert(m);
        }
    }
    long long orders=0,count;
    while(cin>>count){
        int t,p[3]; Matrix m;
        for(int &x:p)cin>>x;
        for(int &x:m)cin>>x;
        for(int j=0;j<7;j++)cin>>t;
        assert(cin && p[0]<=p[1] && p[1]<=p[2]);
        if(!actual.insert(m).second){cerr<<"Duplicate matrix\n";return 1;}
        orders+=count;
    }
    cout<<"Raw candidates "<<tested<<"\nExpected matrices "<<expected.size()
        <<"\nListed matrices "<<actual.size()<<"\nOrders "<<orders<<"\n";
    if(expected!=actual){cerr<<"Inventory mismatch\n";return 2;}
    cout<<"Exact inventory match\n";
}
