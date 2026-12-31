import sys,os; sys.path.insert(0,os.getcwd()); sys.argv=['sur2.py','train','T33.pt','0','cert/sur5.pt']; os.environ['TH']='8'; exec(open('sur2.py').read().split("opt=torch.optim")[0])
L=L.detach()
for l,v in enumerate(lp.LV):
    if v[0]!='hi': print(v,q[l].round(4))
z=np.load('box/s5.bin.test.npz'); C=torch.tensor(z['C']); mine=z['v']; r1=(ker(C)+lin(C)).numpy(); e=mine-r1; j=np.argsort(-abs(e))[:12]
res=[r1]
for S_ in (65536,262144):
    setup.__globals__['lib']=C2; setup(S_); setup.__globals__['lib']=ctypes.CDLL(H+'/q.so'); setup(S_); res.append((ker(C[j])+lin(C[j])).numpy())
print('sides, mine, original with 16k / 64k / 256k samples')
for a,b in enumerate(j): print(C[b].numpy().round(5),'%.3f %.3f %.3f %.3f'%(mine[b],r1[b],res[1][a],res[2][a]))
print('quantiles of |diff|',np.quantile(abs(e),[.5,.9,.99,1]).round(3))
