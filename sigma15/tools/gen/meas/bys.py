# bys.py EXPORT.npz SET [T.pt] : need - table of the rectangles of a set by the s range, by r
import sys,torch,numpy as np
z=dict(np.load(sys.argv[1])); d=torch.load(sys.argv[3] if len(sys.argv)>3 else 'box/tab/g3/T.pt',weights_only=False,mmap=True); NS=np.asarray(d['NS'],float); i=np.nonzero(z['set']==sys.argv[2])[0]; o={}
for t in i:
    (c,e),m,p=z['ij'][t],int(z['m'][t]),int(z['part'][t]); R=(d['Z'][c,e] if m==1 else d['SZ'][int(d['SX'][c,e])+p]).numpy()[:1024]; x=z['z'][t]-R; a,b=divmod(p,m); w=lambda k,a:(NS[max(k,0)]+a*(NS[k+1]-NS[k])/m,NS[max(k,0)]+(a+1)*(NS[k+1]-NS[k])/m)
    o.setdefault((e,m),[]).append((w(e,b)[0],w(e,b)[1],w(c,a)[0],x.mean(),x.max(),int(x.argmax())))
for k in sorted(o): v=np.array(o[k]); print('s %.5f-%.5f m %d rows %3d r %.2f-%.2f need-table mean %+.3f worst mean %+.3f largest %+.2f at angle step %s'%(v[:,0].min(),v[:,1].max(),k[1],len(v),v[:,2].min(),v[:,2].max(),v[:,3].mean(),v[:,3].max(),v[:,4].max(),sorted({int(a) for a in v[:,5]})[:6]))
