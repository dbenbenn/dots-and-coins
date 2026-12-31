"""spec.py r s f na nu far(0/1) [ns] : special pair against the value from 8192 modes: worst (bound - exact) by angle, with the budget from Phi (margin .3, one third)"""
import sys; a_=sys.argv; sys.path[:0]=['exact','box','.']; from pair import *; from fastv import gram; import os; r,s,f=map(float,a_[1:4]); na,nu,fr=map(int,a_[4:7]); ns=int(a_[7]) if len(a_)>7 else 1; LIB.settol(d(1e-3))
cr,cs=cell(r,f*h0(r)),cell(s,f*h0(s)); M,L=bound(cr,cs,nu,na,8,far=bool(fr),ns=ns,K=(1,1),P=8,DM=6); p,t=(r-cr[0])/(cr[1]-cr[0]),(s-cs[0])/(cs[1]-cs[0]); mn=((1-p)*(1-t)*M[0,0]+(1-p)*t*M[0,1]+p*(1-t)*M[1,0]+p*t*M[1,1]).numpy(); T=sum(L.values()).numpy()
th=np.r_[np.array([.0005,.001,.002,.003,.005,.0075,.01,.015,.02,.03,.05,.1,.2]),np.pi/3,np.pi*2/3,np.pi]; NK=8192; C=gram([r,s],NK,48,32768,3,3)[:,0,1].numpy(); ex=np.cos(np.outer(th,np.arange(NK)))@C; y=th/(2*np.pi)*na; k=np.floor(y).astype(int); g=y-k; at=lambda v:(1-g)*v[k%na]+g*v[(k+1)%na]
q={}; sys.argv=['x','wZ.pt','cert/wB2.pt','0','x']; os.environ['NODES']='latt'; exec(open('box/train2.py').read().split("if __name__=='__main__'")[0],q); LL=q['L'].detach()*q['mask'][:,:,None]; c=np.sqrt(np.maximum(r*r+s*s-2*r*s*np.cos(th),0)); R=torch.tensor(np.stack([th*0+r,th*0+s,c],1)).clamp(min=1e-3)
with torch.no_grad(): ph=(q['ker'](R,LL@LL.transpose(1,2))+q['lin'](R)).numpy()
o=['(%g, %g) %s'%(r,s,a_[3:])]
for i in range(len(th)): o.append('  angle %.4f third side %.4f: exact %.2f main %.2f loss %.2f; Phi %.2f budget %.2f  %s'%(th[i],c[i],ex[i],at(mn)[i],at(T)[i],ph[i],(-.3-ph[i])/3,'' if c[i]<1e-3 or at(mn)[i]+at(T)[i]-ex[i]<=(-.3-ph[i])/3 else '<<< %.2f'%(at(mn)[i]+at(T)[i]-ex[i]-(-.3-ph[i])/3)))
print('\n'.join(o))
