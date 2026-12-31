"""ptchk.py T.pt CERT.pt OUT.bin N : where is the point value of bbt below Phi of train2.py? OUT.bin from export3.py. Lists the worst triangles, with the parts of Phi."""
import sys,os; a_=sys.argv; sys.path.insert(0,'box'); sys.argv=['x',a_[1],a_[2],'0','x']; os.environ['NODES']='old'; os.environ['SLOSS']='.5'; exec(open('box/train2.py').read().split("NP=int(")[0]); import subprocess
C=sample(int(a_[4])); L=(L*mask[:,:,None]).detach(); v=(ker(C)+lin(C)).detach().numpy(); C=-np.sort(-C.numpy(),1)
o=np.array(subprocess.run(['box/tab/bbt',a_[3],'0','1','4','8','t'],input='\n'.join(' '.join('%.13f %.13f'%(x-1e-11,x+1e-11) for x in p) for p in C),capture_output=True,text=True).stdout.split(),float); e=o-v; i=np.argsort(e)
for lo,hi in ((0,.001),(.001,.0999),(.1,9e9)): m=(C[:,2]>=lo)&(C[:,2]<hi); print('smallest side from %g: %d points, least bound - Phi %.4f, below by .01: %d'%(lo,m.sum(),e[m].min(),(e[m]<-.01).sum()))
i=i[C[i,2]>=float(os.environ.get('SMIN','.001'))]
print('below by more than .02: %d, .1: %d of %d'%((e<-.02).sum(),(e<-.1).sum(),len(e)))
for k in i[:12]: print(C[k],'Phi %.3f bound %.3f diff %.3f'%(v[k],o[k],e[k]))
