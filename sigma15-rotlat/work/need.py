"""need.py CERT.pt : for which z the pair credits are needed (two far; one far with the smaller side z), and how much of the allowance is used"""
import sys,os; os.environ.update(SB='1',JL='3',ES='.3',EC='.6',P0='1',TH='4'); C_=sys.argv[1]; sys.argv=['ft','0','x',C_]; sys.path.insert(0,'rotlat'); import ft,torch,numpy as np
def run(win): ft.inw=torch.tensor(np.any([(ft.zs>=a)&(ft.zs<=b) for a,b in win],0)); ft.inw2=torch.tensor(np.any([(ft._z2>=a)&(ft._z2<=b) for a,b in win],0)); return ft.far(ft.L,ft.t,ft.p*0)
with torch.no_grad(): a=run([(0,0)]); b=run([(0,56)])
z=ft.zs; bad=a[0].numpy()>-.05; i=np.flatnonzero(np.diff(np.r_[0,bad,0])); print('two far, credit needed for z in',[(round(z[p],4),round(z[q-1],4)) for p,q in zip(i[::2],i[1::2])]); 
w=a[0].numpy(); c=b[0].numpy()
for p,q in zip(i[::2],i[1::2]): k=p+w[p:q].argmax(); print('  worst without credit %.3f at %.3f; with it at most %.3f'%(w[k],z[k],c[p:q].max()))
o=a[2].numpy(); y=ft._z2; k=np.flatnonzero(o>-.05); print('one far, credit needed for',len(k),'of',len(o),'z:',np.unique(np.round(y[k],2))); print('three',float(a[1]))
