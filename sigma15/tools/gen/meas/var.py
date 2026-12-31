"""var.py TAG FROM idx,idx,.. "kx:ky:dm:tol:K" ... : pairs of the sample FROM again with other options (x2 = twice the setting's; - = unchanged; optional further :xs:ys = only the piece u-w (in 1/256) of the cell); key = class, pair, options"""
import sys; sys.path[:0]=['/tmp/sigma15-native/gen']; from cmpb import *
tag,fr=sys.argv[1:3]; S0=pickle.load(open(G_+fr+'.pkl','rb')); L={}
for p in range(4):
    for z in open(G_+f'{fr}.{p}').read().split('\n'): z=z.split(); L[int(z[0])]=z
S=[];J=[]
for i in map(int,sys.argv[3].split(',')):
    for v in sys.argv[4:]:
        z=list(L[i]); o=v.split(':'); f=lambda k,x:z[k] if x in('-','') else str(int(float(x[1:])*int(z[k]))) if x[0]=='x' else x
        z[13],z[16],z[14],z[15],z[5]=f(13,o[0]),f(16,o[1]),f(14,o[2]),f(15,o[3]),f(5,o[4]) if len(o)>4 else z[5]
        z[0]=str(len(S)); s=dict(S0[i]);
        for n_,c_,a_ in ((5,'X',8),(6,'Y',10)):
            if len(o)>n_ and o[n_] not in('','-'): u,w=map(int,o[n_].split('-')); a,b=s[c_]; s[c_]=(a+(b-a)*u/256,a+(b-a)*w/256); z[a_],z[a_+1]=map(str,rc(s[c_]))
        s['key']='%s#%d %.5g %.5g %s'%(s['key'],i,s['X'][0],s['Y'][0],v); S.append(s); J.append(' '.join(z))
pickle.dump(S,open(G_+tag+'.pkl','wb'))
NP=int(os.environ.get("NP","4"))
for p in range(4): open(G_+f"{tag}.{p}","w").write("\n".join(J[p::NP]) if p<NP else "")
NP=int(os.environ.get("NP","4"))
for p in range(4): open(G_+f"{tag}.{p}","w").write("\n".join(J[p::NP]) if p<NP else "")
