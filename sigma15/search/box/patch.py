s=open('box/bb15.cpp').read()
# side form: leave out thin triangles (done by thin.cpp): shortest side <= CT and longest >= RT * shortest
s=s.replace('const int BL=16;','const int BL=16; D CT=0,RT=4;',1)
s=s.replace('for(int k=0;k<3;k++){if(q.a[k]>q.b[k]+1e-13)return false;','if(q.b[2]<=CT&&q.a[0]>=RT*q.b[2])return false; for(int k=0;k<3;k++){if(q.a[k]>q.b[k]+1e-13)return false;',1)
s=s.replace('int main(int c,char**v){','#ifndef NOMAIN\nint main(int c,char**v){if(getenv("CT"))CT=atof(getenv("CT"));if(getenv("RT"))RT=atof(getenv("RT"));',1)+'#endif\n'
open('box/bb15.cpp','w').write(s)
