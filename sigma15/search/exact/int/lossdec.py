"""lossdec.py SET CELLX CELLY : where the loss of a pair of stored cells comes from: means over the angle by kinds of the partners (0 D, 1 N) and term (unit 1e4 / area), from the stored strings"""
import sys,pickle; sys.path[:0]=['exact/int']; import numpy as np; from loss2 import fac
ld=lambda m:pickle.load(open(f'/tmp/{m}.pkl','rb')); T=4096.
def unp(L,n):
    a=[(L>>(64*i))%(1<<64) for i in range(n)]; return tuple(np.array([(v>>o)%(1<<k) for v in a],float)/T for o,k in ((0,13),(13,13),(26,19),(45,19)))
if __name__=='__main__':
    s,x,y=sys.argv[1:4]; S,A,B=ld(s),ld(x),ld(y); n=S['n']; sx={k:unp(v,n) for k,v in A['S'].items()}; sy={k:unp(v,n) for k,v in B['S'].items()}; dx,dy=[{k:fac(v) for k,v in z.items()} for z in (sx,sy)]; tot={}; R=[]
    for l,j,a,b,k,v0,v1 in S['T']:
        X,Y=dx[l,j,a],dy[l,j,b]; W=1e4*12*abs(k)/2**20*v1/2**40; m=lambda u,v:X[u].mean()*Y[v].mean(); e=dict(cov=m('w','wt'),dist=m('dl','gr0'),rest=m('rs','up')+m('up','rs'),anglev=m('gr','va'),angled=m('gr','dl')); R.append((W*sum(e.values()),l,j,a,b,W,X['rs'].sum(),Y['rs'].sum(),X['dl'].sum(),Y['dl'].sum()))
        for q,v in e.items(): tot[a,b,q]=tot.get((a,b,q),0)+W*v
    for a in (0,1):
        for b in (0,1): print('DN'[a]+'DN'[b],{q:round(float(tot.get((a,b,q),0)),3) for q in ('cov','dist','rest','anglev','angled')},'%.3f'%sum(tot.get((a,b,q),0) for q in e))
    R.sort(reverse=True); print('sum %.3f; worst: loss l j a b weight | rs dl sums'%sum(tot.values()))
    for r in R[:8]: print(*[round(float(z),3) for z in r])
