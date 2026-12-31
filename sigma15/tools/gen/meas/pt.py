"""pt.py SAMPLE TAG [G=g4] : Lean's bound against the tables T of a state (nodes, bilinear, raise of the part), pair by pair; a cell of Y below the first node: T of that node, raise of the first part, one strip offset added (.08)"""
import sys; sys.path[:0]=['/tmp/sigma15-native/gen']; from cmpb import *
d=torch.load('box/tab/%s/T.pt'%(sys.argv[3] if len(sys.argv)>3 else 'g4'),weights_only=False,mmap=True); NS=np.asarray(d['NS'],float); lin=lambda v:(v[...,1:]+v[...,:-1])/2; S=pickle.load(open(G_+sys.argv[1]+'.pkl','rb'))
def loc(x):
    if x[1]<=NS[0]+1e-9: return 0,np.zeros(2),True
    i=int(np.searchsorted(NS,(x[0]+x[1])/2)-1); return i,(np.array(x)-NS[i])/(NS[i+1]-NS[i]),False
def table(X,Y):
    i,p,zx=loc(X); j,q,zy=loc(Y); tb=np.stack([[(1-a)*(1-b)*d['TT'][i,j].numpy().astype(float)+a*(1-b)*d['TT'][i+1,j].numpy().astype(float)+(1-a)*b*d['TT'][i,j+1].numpy().astype(float)+a*b*d['TT'][i+1,j+1].numpy().astype(float) for b in q] for a in p])
    m=int(d['SM'][i,j]); k=lambda p:int(np.clip(np.floor(p.mean()*m),0,m-1)); R=(d['SZ'][int(d['SX'][i,j])+k(p)*m+k(q)] if m>1 else d['Z'][i,j]).numpy().astype(float); return lin(tb)+R,zx+zy
for z,h,t in read(sys.argv[2]):
    s=S[int(z[0])]
    if t is None: print(z[0],'refused',*s['X'],*s['Y']); continue
    n=2**int(z[4]); u=60000.*int(z[7])/2**60/(n*int(z[6])**2); t=t.reshape(2,2,n)*u; c=np.array([float(h[8])*u,float(h[9])*u]); L=np.minimum(lin(up2(t,n)),c[:,None,None]); T,st=table(s['X'],s['Y']); e=(L+.08*st-T).max((0,1)); lo=(L-(lin(s['U'])+s['V'][:,None,:])).max((0,1))
    print(z[0],z[1].split('/B')[-1][:-4],'n',n,'K',z[5],'k %s, %s dm %s tol %s'%(z[13],z[16],z[14],z[15]),'| %.5g-%.5g x %.3g-%.3g'%(*s['X'],*s['Y']),'| T %.2f Lean %.2f'%(T.mean(),L.mean()),'above T: mean %.3f max %.2f share %.2f'%(np.maximum(e,0).mean(),e.max(),(e>.005).mean()),'| loss mean %.2f'%lo.mean(),'| s '+' '.join('%.1f'%(int(x)/1e6) for x in h[3:6]),'RANGE' if h[2]!='true' else '')
