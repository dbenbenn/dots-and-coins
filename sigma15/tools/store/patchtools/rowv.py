import sys,json,numpy as np,torch; sys.path.insert(0,'lean/native/store'); import onepass as O
D='/tmp/sigma15-native/fin'; T=torch.load('box/tab/g16/KEEP-T.pt',weights_only=False,mmap=True); p=json.load(open(D+'/plan.json'))
for c in sys.argv[1:]:
    c=tuple(map(int,c.split(',')))
    for f in p['files']:
        if c not in set(map(tuple,f['cells'])) or not __import__('os').path.exists(D+'/row/%s.row'%f['name']): continue
        k=O.keys(D,f); w=np.nonzero((k[:,0]==c[0])&(k[:,1]==c[1]))[0]; q=np.memmap(D+'/row/%s.row'%f['name'],np.uint8,'r').reshape(-1,1092); v=2*O.dec(np.array(q[w]))/65536-4; m=int(T['SM'][c]); o=np.stack([(T['SZ'][int(T['SX'][c])+a*m+b] if m>1 else T['Z'][c]).float().numpy()[:1024] for a,b in k[w,2:]]); e=v-o; n=np.unravel_index(e.argmax(),e.shape); j=int(n[1]); print(c,f['name'],f['set'],f['h'],f['hy'],'rows',len(w),'max excess %.2f at angle %d part %s'%(e.max(),j,k[w[n[0]],2:]),'new',v[n[0],max(0,j-3):j+4].round(1),'old',o[n[0],max(0,j-3):j+4].round(1),'above .5:',int((e[n[0]]>.5).sum()))
