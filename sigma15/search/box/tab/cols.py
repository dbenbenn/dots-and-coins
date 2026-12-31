"""cols.py T.pt : Lean's measured raises (lean/native/store/cols/*.npz) against the raises of T, by class: mean over angle and shape"""
import sys,glob; import numpy as np,torch
T=torch.load(sys.argv[1],weights_only=False,mmap=True); NS=np.asarray(T['NS'],float); SX,SM=T['SX'].numpy(),T['SM'].numpy(); tang=np.array([2,3.4641,4,5.2915,6.9282,7.2111,8.7178,2.2325])
def raises(ij,part):
    i,j=ij; m=int(SM[i,j]); s=int(SX[i,j]); return (T['SZ'][s+part] if m>1 and s>=0 else T['Z'][i,j]).float().numpy()
def tan(ij,X,Y): return any(((tang>=NS[k]-1e-3)&(tang<=NS[k+1]+1e-3)).any() for k in ij)
if __name__=='__main__':
    b=[0,1,2,4,8,16,32,64,128,256,512,768,960,1008,1024]
    print('bins of angle steps',b)
    for f in sorted(glob.glob('lean/native/store/cols/*.npz')):
        d=np.load(f); ij,part,z=d['ij'],d['part'],d['z']; e=np.array([z[k]-raises(ij[k],int(part[k])) for k in range(len(z))]); t=np.array([tan(ij[k],0,0) for k in range(len(z))])
        for lab,w in (('plain',~t),('tangent',t)):
            if w.any():
                x=e[w]; m=x.mean(1); print('%-4s%-8s %5d rows: mean of e: avg %5.2f 90%% %5.2f max %5.2f | pos part avg %.2f | by angle, average:'%(f.split('/')[-1][:-4],lab,w.sum(),m.mean(),np.percentile(m,90),m.max(),np.maximum(x,0).mean()),' '.join('%.2f'%x[:,p:q].mean() for p,q in zip(b,b[1:])),'| 90%:',' '.join('%.1f'%np.percentile(x[:,p:q].max(1),90) for p,q in zip(b,b[1:])))
