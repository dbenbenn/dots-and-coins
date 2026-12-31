"""uneven.py "r ..." "s ..." : bound (mean over the angle, corner maximum) for different steps of the two distances; cost = pairs of cells x products relative to f = 2, 2, 8 bins, 512 tiles"""
import sys; sys.path[:0]=['box/tab']; from grid import *; torch.set_num_threads(6); R,S=[list(map(float,a.split())) for a in sys.argv[1:3]]; c=lambda x,f:[(v-h0(v)*f/2,v+h0(v)*f/2) for v in x]; C={}
def Z(x,f,na,nu,d,p):
    k=(tuple(x),f,na,nu,d,p); C.setdefault(k,None); C[k]=C[k] or Strings(c(x,f),na,nu,1,1,P=p,DM=d); return C[k]
o=[]
for na in (512,1024):
    for nu in (8,16):
        for fr,fs in ((2,2),(2,1),(2,.5),(2,.25),(1,2),(1,1),(1,.5),(1,.25),(1,.125),(.5,.5),(.5,.25),(.5,.125)):
            A=Z(R,fr,na,nu,4,8); B=Z(S,fs,na,nu,6 if fs<1 or max(S)<1.5 else 4,4 if fs<1 or max(S)<1.5 else 8); M,L=A.bound(range(len(R)),B,range(len(S))); v=(M.amax((2,3))+L).mean(-1).numpy(); o.append((4/(fr*fs)*nu/8*(60+.1*na)/111,na,nu,fr,fs,v.round(2).tolist()))
for x in sorted(o): print('cost %5.1f  na %d nu %d f %g %g '%x[:5],x[5],flush=True)
