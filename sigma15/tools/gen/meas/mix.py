"""mix.py TAG x,y[,wx,wy,na] ... : A0 pairs of cells [x, x+w] x [y, y+w] below or near .001 (default width one step 3.9e-6 -> x only; 1.25e-5 for the other)"""
import sys; sys.path[:0]=['/tmp/sigma15-native/gen']; from cmpb import *
S=[];J=[];b=G_+'B128_12_1_1f64n3e-7.txt'
for q in sys.argv[2:]:
    v=[float(x) for x in q.split(',')]; x,y=v[:2]; wx,wy=(v[2:4] if len(v)>3 else (1.25e-5,1.25e-5)); X,Y=(x,x+wx),(y,y+wy); S.append(dict(X=X,Y=Y)); J.append(' '.join(map(str,[len(S)-1,b,b,1,8,4,1024,92151588,*rc(X),*rc(Y),0,1,18 if min(x,y)<4e-4 else 16,100,1])))
pickle.dump(S,open(G_+sys.argv[1]+'.pkl','wb'))
for p in range(4): open(G_+f"{sys.argv[1]}.{p}","w").write("\n".join(J[p::2]) if p<2 else "")
