"""mvcache.py : after a change of the C cells (grid.refine): the strings of the cells that stayed the same go from the old cache files to the new ones; each old file is deleted when its copy is complete"""
import sys,glob; sys.path[:0]=['box/tab']; from grid import *; g=Grid(np.load('box/tab/g2/NS.npy')); new={f:g.cells(f)[0] for f in (2,1,.5,.25,.125)}
for b in sorted(glob.glob(CACHE+'/u*.bin'),key=os.path.getsize):
    if os.stat(b).st_blocks*512<2e8: continue
    o=b[:-4]; a=[int(x) for x in os.path.basename(o).split('_')[0:1][0][1:].split()]+[int(x) for x in os.path.basename(o).split('_')[1:7]]; na,nu,ns,far,P,DM,Q=a; C=np.loadtxt(o+'.txt'); d0=disk.readdone(o,len(C)); best=max(new,key=lambda f:-abs(len(new[f])-len(C))); N=new[best]; t=names(N,na,nu,ns,far,P,DM,Q)+'_C'
    if t==o or not d0.any() or abs(len(N)-len(C))>60: print('skip',os.path.basename(o),len(C),len(N)); continue
    at={(round(x,12),round(y,12)):i for i,(x,y) in enumerate(C)}; rb=recbytes(nu,ns,far,na); assert os.path.getsize(b)==rb*len(C); h=disk.lock(t); np.savetxt(t+'.txt',N,fmt='%.17g'); d1=disk.readdone(t,len(N)).copy(); fd=os.open(t+'.bin',os.O_RDWR|os.O_CREAT,0o644); os.ftruncate(fd,rb*len(N)); k=0
    with open(b,'rb') as r:
        for j,(x,y) in enumerate(N):
            i=at.get((round(x,12),round(y,12)))
            if i is None or not d0[i] or d1[j]: continue
            r.seek(i*rb); disk.write(fd,np.frombuffer(r.read(rb),np.uint8),j*rb); d1[j]=1; k+=1
    os.fsync(fd); os.close(fd); disk.writedone(t,d1); print('f %g %s -> %s: %d of %d finished cells'%(best,os.path.basename(o),os.path.basename(t),k,d0.sum()),flush=True)
    for e in ('.bin.done','.bin','.txt'): os.remove(o+e)
