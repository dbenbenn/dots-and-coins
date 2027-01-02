"""fit2.py Na Nb Q its: S majorant with cost = mixture of ser(r) at the peaks of S+B/2.."""
from fit import *
Na,Nb,Q,it=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]),int(sys.argv[4]); D=np.load('/tmp/one/F_%d_%d.npz'%(Na,Nb)); S=D['S'].astype(float); B=D['B'].astype(float); r=np.arange(56,120,.004)
P=Sp(Na,Nb,Q); aB,xB,dB,_=P.major(B,it); N,cB=P.ser(aB); cB[0]+=dB; u=scan(N,cB,r); one=np.zeros(P.no); one[P.ids[(0,0)]]=1
# cost vector in a: d ser(r)/da_o = num_o J0(k_o r); as a function: gradient direction g*(that/den)
num=np.bincount(P.id[P.sel],P.mult(np.arange(P.M)[:,None],np.arange(P.K)[None])[P.sel],P.no); k=2*np.pi*np.sqrt(P.oN/12.)
def cvec(rs,ws):
    c=one*(1-sum(ws))
    for q,w in zip(rs,ws): j=np.where(k>0,J0(np.maximum(k,1e-9)*q),1); c=c+w*num*j/P.den*P.den[P.ids[(0,0)]]/num[P.ids[(0,0)]]
    return c
z=None; rs,ws=[],[]
for rd in range(12):
    t=time.time(); a,x,dS,z=P.major(S,it,cost=cvec(rs,ws),z=z); N,c=P.ser(a); c[0]+=dS; v=scan(N,c,r); w=v+u; i=w.argmax(); print('round %d: loss mean %.4f shift %.4f; sup S %.4f at %.2f, S+B/2 %.4f, S+B %.4f at %.2f B %.4f, %.0fs'%(rd,c[0]-S.mean(),dS,v.max(),r[v.argmax()],(v+u/2).max(),w.max(),r[i],u.max(),time.time()-t),flush=True)
    if len(rs)<20: ws=[q*.75 for q in ws]; rs.append(r[i]); ws.append(.25*(1 if rs else 1))
