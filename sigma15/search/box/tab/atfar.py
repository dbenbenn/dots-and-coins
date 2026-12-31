"""atfar.py R S : T at a far pair (mean over the T cell: nodes, raise; by angle steps) next to the thin value and the bound of one pair of C cells"""
import sys; sys.path[:0]=['box/tab']; from state import *; r,s=map(float,sys.argv[1:3]); torch.set_num_threads(4); S=State('box/tab/g2'); f=lambda x:int(np.searchsorted(S.NS,x,'right')-1); i,j=max(f(r),f(s)),min(f(r),f(s)); A=[0,1,2,4,8,12,20,40,100,200,330,338,340,341,342,344,350,400,512,700,900,1000,1015,1020,1023]; p=lambda *x:print(*['%6.2f'%y if isinstance(y,float) else y for y in x])
print('T cells',S.NS[i:i+2],S.NS[j:j+2],'level',S.lev[i,j],'parts',S.sp[i,j]); print('angle   ',*['%6d'%a for a in A]); g=S.g.TT; p('nodes   ',*g[i:i+2,j:j+2].mean((0,1))[A].tolist()); p('raise   ',*S.Z[i,j][A].tolist()); v=S.sub.get((i,j)); 
if v is not None: p('part max',*v.amax((0,1))[A].tolist()); p('part med',*v.view(-1,1024).median(0)[0][A].tolist())
Zt=Strings([(x,x+1e-7) for x in (r,s)],2048,16,2,0,P=1,DM=5)
for mo in 'FA': p('thin '+mo+'  ',*Zt.bound([0],Zt,[1],mode=mo)[0][0,0,0,0][A].tolist())
for st in ((1,1024,16,1,4,8,'F'),(.5,1024,16,1,4,8,'F'),(.5,1024,32,2,4,8,'F')):
    f_,na,nu,ns,DM,PN,mo=st; Z=Strings([cell(r,f_*h0(r)),cell(s,f_*h0(s))],na,nu,ns,1,P=PN,DM=DM); m,e,L=Z.bound([0],Z,[1],parts=True); a=m[0,0].amax((0,1))+L['dist'][0,0]+L['rest'][0,0]; T=torch.maximum(a[1:],a[:-1])+e[0,0].amax(0)+L['cov'][0,0]+L['angle'][0,0]; h=[x//2 for x in A]; print(st); p('  bound ',*T[h].tolist()); [p('  %-6s'%k,*L[k][0,0][h].tolist()) for k in L]; print('  cap %.2f'%min(cap(Z,[0,1])))
