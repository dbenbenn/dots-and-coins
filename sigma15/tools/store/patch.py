"""patch.py DIR NEW NAME.. : store directory NEW = DIR with the raises of the parts in DIR/need/NAME.{json,i32} replaced by those that Lean itself needs (StoG `needs`), rounded up to bins and bytes as in mkstore.py. Data modules without a changed byte are linked, the others must be made (mkdata.sh NEW)."""
import sys,json,os,shutil,glob,numpy as np
U=65536
if __name__=='__main__': D,E=sys.argv[1:3]; m=json.load(open(D+'/meta.json')); NB,w=m['nb'],m['w']; B=16*NB; LEN=4+17*NB
def enc(b):                                                 # b: rows x B, raises rz = Z/2 + 2 in units 1
    base=np.floor(b.min(1)*4096).astype(np.int64); fac=np.maximum(1,np.ceil((b.max(1)*U-base*16)/255)).astype(np.int64); v=np.ceil((b*U-base[:,None]*16)/fac[:,None]).astype(np.int64)
    assert v.min()>=0 and v.max()<=255 and base.min()>=0 and base.max()<U and fac.max()<U
    q=np.zeros((len(b),LEN),np.uint8); q[:,0]=base&255; q[:,1]=base>>8; q[:,2]=fac&255; q[:,3]=fac>>8; q[:,4:4+NB]=v.reshape(len(b),NB,16).max(2); q[:,4+NB:]=v; return q
def enc2(v):                                                # rows x 1024 raises of T/2 in units of 2^-16, for nb = 64, w = 1
    global NB,B,LEN
    NB,B,LEN=64,1024,1092; return enc(v/U)
if __name__=='__main__':
    for x in ['lib','src','need']: os.makedirs(E+'/'+x,exist_ok=True)
    for x in ['tv.bin','ix.bin']:
        if not os.path.exists(E+'/'+x): os.link(D+'/'+x,E+'/'+x)
    shutil.copy(D+'/rz.bin',E+'/rz.bin'); json.dump(m,open(E+'/meta.json','w')); ix=np.fromfile(D+'/ix.bin',np.uint32); rz=np.memmap(E+'/rz.bin',np.uint8,'r+').reshape(-1,LEN); ch=set(); n=0; add=[]
    N={}                                                       # a part may occur more than once (its rectangle, the strip, the corner): the largest need
    for nm in sys.argv[3:]:
        K=json.load(open(D+'/need/%s.json'%nm)); v=np.fromfile(D+'/need/%s.i32'%nm,np.int32).reshape(-1,1024); assert len(v)==len(K)
        for (c,e,a,b),y in zip(K,v):
            x=int(ix[c*(c+1)//2+e]); s=x&255; assert a<s and b<s and (c!=e or b<=a); t=(x>>8)+(a*(a+1)//2+b if c==e else a*s+b); N[t]=np.maximum(N[t],y) if t in N else y
    rows=sorted(N)
    for i in range(0,len(rows),4096):
        R=rows[i:i+4096]; v=np.array([N[t] for t in R]); r=v/U/2; assert r.max()<4000,'a part was refused'; r=np.maximum(r,0)
        q=enc(r.reshape(len(r),B,w).max(2)); dec=(q[:,1].astype(int)*256+q[:,0])[:,None]*16+(q[:,3].astype(int)*256+q[:,2])[:,None]*q[:,4+NB:]; add.append(2*(np.repeat(dec,w,1)/U-r).mean()); assert (np.repeat(dec,w,1)*2>=v).all()
        rz[R]=q; ch|={t//(160*1024) for t in R}; n+=len(R)
    rz.flush()
    for f in glob.glob(D+'/lib/Store*.olean')+glob.glob(D+'/lib/Set*.olean')+glob.glob(D+'/lib/Grid*.olean'):
        b=os.path.basename(f)
        if b=='Store.olean' or b=='StoreCert.olean' or any(b=='StoreRz%d.olean'%i for i in ch): continue
        if not os.path.exists(E+'/lib/'+b): os.link(f,E+'/lib/'+b)
    for i in ch:
        if os.path.exists(E+'/lib/StoreRz%d.olean'%i): os.remove(E+'/lib/StoreRz%d.olean'%i)
    print('rows replaced',n,'modules to make',sorted(ch),'mean rounding up',np.round(add,3))
