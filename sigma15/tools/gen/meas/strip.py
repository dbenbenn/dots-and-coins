"""strip.py jobs TAG r:lev?:kx:ky:dm:tol:U:ku:ends ... | strip.py ev TAG : strips e = -1, X = first production cell of the T cell that contains r, Y = the cells between ends (1/256 of [S1, .001]), '-' = setting of rule.py; ev: Lean + 1505 S1 against T0 (first node, raise of the first part of s)"""
import sys; sys.path[:0]=['/tmp/sigma15-native/gen','lean/native/store']; from cmpb import *; import rule
S1=1.5e-4; tag=sys.argv[2]; NS=np.load('box/tab/g3/NS.npy'); lev=np.load('box/tab/g3/lev.npy')
if sys.argv[1]=='jobs':
    S=[];J=[]
    for q in sys.argv[3:]:
        o=q.split(':'); o+=['-']*(8-len(o)); r=float(o[0]); i=int(np.searchsorted(NS,r+1e-9,'right')-1); nm,hx,_=rule.choose(NS[i],0.,int(lev[i,0]),i,-1);hx=float(hx)*h0(NS[i]) if isinstance(hx,str) else hx; e=rule.SETS[nm]; g=lambda v,d:d if v=='-' else int(v); kx,dm,tol=[int(z) for z in e['oX'][1:-1].split(', ')]; ky=int(e['oY'][1:-1].split(', ')[0]); kx,ky,dm,tol,U,ku=[g(a,b) for a,b in zip(o[1:7],(kx,ky,dm,tol,e['U'],e['ku']))]; E=[int(v) for v in (o[7] if o[7]!='-' else '0,256').split(',')]
        n=max(1,int(np.ceil((NS[i+1]-NS[i])/hx-1e-6))); X=(NS[i],NS[i]+(NS[i+1]-NS[i])/n); gr=rule.GRIDS['G'+e['grid'][1:]]; b=G_+'B%d_%d_%d_%d%s.txt'%(*gr[:4],'f64n' if gr[0]<128 else 'f64n3e-7')
        for a,c in zip(E[:-1],E[1:]):
            Y=(S1+a*(1e-3-S1)/256,S1+c*(1e-3-S1)/256); S.append(dict(key=nm,q=q,i=i,X=X,Y=Y)); J.append(' '.join(map(str,[len(S)-1,b,b,int(e['kn']=='NS'),e['k'],e['K'],U,ku,*rc(X),*rc(Y),0,kx,dm,tol,ky])))
    pickle.dump(S,open(G_+tag+'.pkl','wb')); print(len(S))
    for p in range(4): open(G_+f'{tag}.{p}','w').write('\n'.join(J[p::2]) if p<2 else '')
else:
    d=torch.load('box/tab/g3/T.pt',weights_only=False,mmap=True); lin=lambda v:(v[...,1:]+v[...,:-1])/2; S=pickle.load(open(G_+tag+'.pkl','rb')); R=[]
    for z,h,t in read(tag):
        s=S[int(z[0])]; i=s['i']; pos=lambda x:float(np.clip((x-NS[i])/(NS[i+1]-NS[i]),0,1))
        if t is None: R.append((int(z[0]),s['q'],'refused')); continue
        n=2**int(z[4]); u=60000.*int(z[7])/2**60/(n*int(z[6])**2); t=t.reshape(2,2,n)*u; c=np.array([float(h[8])*u,float(h[9])*u]); L=np.minimum(lin(up2(t,n)),c[:,None,None]); T=d['TT'][i:i+2,0].numpy().astype(float); bl=lin(np.stack([(1-pos(x))*T[0]+pos(x)*T[1] for x in s['X']])); m=max(1,int(d['SM'][i,0])); a=int(np.clip(np.floor(pos(s['X'][0])*m+1e-4),0,m-1)); r=(d['SZ'][int(d['SX'][i,0])+a*m] if m>1 else d['Z'][i,0]).numpy().astype(float); e=(L.max(1)-bl).max(0)+1505*S1-r
        R.append((int(z[0]),'%-4s r %.5g y %.3g-%.3g %s | L + .23 - T0 mean %.2f max %.2f, positive part %.2f | s %s %s'%(s['key'],s['X'][0],*s['Y'],s['q'],e.mean(),e.max(),np.maximum(e,0).mean(),' '.join('%.0f'%(int(x)/1e6) for x in h[3:6]),'' if h[2]=='true' else 'RANGE')))
    for x in sorted(R): print(*x[1:])
