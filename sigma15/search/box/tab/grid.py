"""grid.py : T on ALL pairs of cells of the C grid. T = bilinear in (r, s) on the nodes NS with node values TT (main part of the bound at the nodes, 1025 angles) + a raise Z per pair of T cells and angle step pi/1024.
Every pair of T cells has a level = setting (f, na, nu, ns, DM, PN[, DM, PN, f of the smaller distance]) of its class; a T cell is cut into equal C cells of width at most f h0. Z = largest excess of the bound at the corners of the C cells over the bilinear part.
Distances below NS[0] = .001: T is constant there; their C cells count for the first T cell."""
import sys,os,time; sys.path[:0]=[os.path.dirname(os.path.abspath(__file__))]; from gram2 import *; from nodes import up
def upc(v):          # losses on the angle cells 2 pi / na -> the 1024 cells of T: repeated, or the maximum
    m=v.shape[-1]; return v if m==1024 else v.repeat_interleave(1024//m,-1) if m<1024 else v.reshape(*v.shape[:-1],1024,m//1024).amax(-1)
DS=-1          # depth for the smaller distance s of DC: 6 below 4.1, else 4
# settings (f, na, nu, ns, DM, PN, mode[, DM, PN, f of the smaller distance]); mode = products with K > 0 that are used (gram.keep): A all, P, F none
LAD={'DE':[(2,512,16,1,4,8,'F'),(2,2048,8,1,4,8,'F'),(1,2048,8,1,4,8,'F'),(1,4096,8,1,4,8,'F'),(.5,4096,16,1,4,8,'F')],          # both beyond 20: narrow tiles, few directions
     'DD':[(2,512,16,1,4,8,'F'),(2,1024,16,1,4,8,'F'),(1,1024,16,1,4,8,'F'),(.5,1024,16,1,4,8,'F'),(.5,2048,16,1,4,8,'F'),(.25,2048,16,2,4,4,'A')],          # both distances beyond 9.5: small steps matter most (ddl.py)
     'DC':[(2,512,16,1,4,8,'F',5,8,1),(2,1024,16,1,4,8,'F',5,8,.5),(2,1024,16,1,4,8,'F',5,8,.25),(1,1024,16,1,4,8,'F',5,8,.25),(.5,1024,16,1,4,8,'F',5,8,.25),(.5,2048,16,1,4,8,'F',5,8,.25),(.25,2048,32,2,4,4,'A',6,8,.25)],
     'A0':[(1,64,64,3,8,4,'A'),(.5,128,64,6,8,8,'A'),(.5,128,64,12,8,8,'A'),(.25,256,64,12,8,8,'A')],
     'AA':[(1,128,64,3,6,8,'A'),(1,256,64,3,6,8,'A'),(.5,256,64,3,6,8,'A'),(.5,256,64,6,6,8,'A'),(.25,512,64,6,6,8,'A')],
     'BA':[(1,512,32,2,6,8,'A'),(.5,512,64,2,6,8,'A'),(.5,1024,64,2,6,8,'A'),(.25,1024,64,2,6,8,'A')],
     'BB':[(1,512,32,1,5,8,'A'),(.5,512,32,1,5,8,'A'),(.5,1024,32,2,5,8,'A'),(.25,1024,32,2,6,8,'A'),(.25,2048,32,2,6,8,'A'),(.125,2048,32,4,6,8,'A')],
     'CA':[(1,512,16,2,5,8,'F',6,8,.5),(1,1024,32,2,5,8,'A',6,8,.5),(.5,1024,64,2,5,8,'A',6,8,.25),(.25,1024,64,2,6,8,'A',6,8,.25)],
     'CB':[(2,512,16,1,5,8,'F',5,8,1),(1,512,16,2,5,8,'F',5,8,.5),(1,1024,32,2,5,8,'A',5,8,.5),(.5,1024,32,2,5,8,'A',6,8,.25),(.25,1024,32,2,6,8,'A'),(.25,2048,32,2,6,8,'A'),(.125,2048,32,4,6,8,'A')],
     'CC':[(2,512,16,1,5,8,'F'),(1,512,16,2,5,8,'F'),(.5,1024,16,2,5,8,'F'),(.5,1024,32,2,5,8,'A'),(.25,1024,32,2,6,8,'A'),(.25,2048,32,2,6,8,'A'),(.125,2048,32,4,6,8,'A')]}
if os.environ.get('LADV','2')=='2':          # second ladder (28 December, state g3): deep splitting only for the smaller distance, few kinds of strings (f, nu, ns, DM) (tol.py, ddl.py, arcs.json)
    LAD={'DE':[(2,2048,8,1,3,8,'F'),(1,4096,8,1,3,8,'F'),(.5,4096,16,1,3,8,'F'),(.25,4096,16,1,3,8,'F')],
     'DD':[(2,1024,16,1,3,8,'F'),(1,1024,16,1,3,8,'F'),(.5,1024,16,1,3,8,'F'),(.5,2048,16,1,3,8,'F'),(.5,4096,16,1,3,8,'F'),(.25,4096,16,1,3,8,'F')],
     'DC':[(2,1024,16,1,3,8,'F',DS,8,.5),(2,1024,16,1,3,8,'F',DS,8,.25),(1,1024,16,1,3,8,'F',DS,8,.25),(.5,1024,16,1,3,8,'F',DS,8,.25),(.5,2048,16,1,3,8,'F',DS,8,.25),(.25,4096,16,1,3,8,'F',DS,8,.25)],
     'CA':[(2,1024,16,1,3,8,'F',8,8,.5),(1,1024,16,1,3,8,'F',8,8,.5),(1,1024,32,2,4,8,'A',6,8,.5),(.5,1024,32,2,4,8,'A',6,8,.25),(.25,1024,32,2,5,8,'A',6,8,.25)],
     'CB':[(1,1024,16,1,4,8,'F',6,8,.5),(1,1024,32,2,4,8,'A',6,8,.5),(.5,1024,32,2,4,8,'A',6,8,.25),(.5,2048,32,2,4,8,'A',6,8,.25),(.25,2048,32,2,4,8,'A',6,8,.25),(.125,2048,32,4,5,8,'A',6,8,.125)],
     'CC':[(1,1024,16,1,4,8,'F'),(1,1024,32,2,4,8,'A'),(.5,1024,32,2,4,8,'A'),(.5,2048,32,2,4,8,'A'),(.25,2048,32,2,4,8,'A'),(.125,2048,32,4,5,8,'A')],
     'BB':[(1,1024,32,2,5,8,'A'),(.5,1024,32,2,5,8,'A'),(.25,1024,32,2,5,8,'A'),(.25,2048,32,2,5,8,'A'),(.125,2048,32,4,6,8,'A')],
     'BA':[(1,1024,32,2,5,8,'A',6,8,1),(.5,1024,32,2,5,8,'A',6,8,.5),(.25,1024,32,2,5,8,'A',6,8,.25),(.125,2048,32,4,5,8,'A',6,8,.125)],
     'AA':[(1,256,64,3,6,8,'A'),(.5,256,64,3,6,8,'A'),(.5,256,64,6,6,8,'A'),(.25,512,64,6,6,8,'A')],
     'A0':[(.5,256,64,3,6,8,'A'),(.5,256,64,6,6,8,'A'),(.25,256,64,12,8,8,'A'),(.25,256,128,12,8,8,'A')]}   # A0 needs depth 8: raise 29 instead of 4 at (.001, .001) with depth 6
def cls(r,s): return ('A0' if r<.012 else 'AA' if r<.3 else 'BA' if r<4 else 'CA') if s<.3 else 'BB' if r<4 else 'DE' if s>=19.99 else 'DD' if s>=9.5 else 'DC' if r>=9.5 else 'CB' if s<4 else 'CC'          # by the lower ends of the T cells
def setting(r,s,l):          # setting of a pair of T cells (lower ends r >= s) at level l: beyond 9.5 splitting depth 4 is enough (3 times cheaper strings)
    st=list(LAD[cls(r,s)][l])
    if len(st)>7 and st[7]==DS: st[7]=6 if s<4.05 else 4
    if os.environ.get('LADV','2')=='2': return tuple(st)
    if r>=9.5: st[4]=min(st[4],4)
    if s>=9.5 and len(st)>7: st[7]=min(st[7],4)
    return tuple(st)
# C cells: the arcs of a disc at distance 2 are born with a square root: cells graded towards 2 from below. HOT: ranges where the partial sums of a cell move most (cellq.py): cells halved
GR2=2-np.array([6e-4,2.4e-4,1e-4,4e-5,1e-5]); HOT=[(1.93,1.935),(1.965,1.9675),(3.4581,3.47),(3.4916,3.4954),(3.2975,3.3045),(2.094,2.1035),(2.409,2.448),(2.538,2.557),(1.8216,1.8287),(1.875,1.8825),(1.467,1.4702),(1.4037,1.4076),(6.06,6.064),(8.7148,8.7178)]
def refine(e):          # breakpoints of the C cells of one T cell -> with the extra ones
    m=[(a+b)/2 for a,b in zip(e[:-1],e[1:]) if any(min(b,y)-max(a,x)>.4*(b-a) for x,y in HOT)]+[x for x in GR2 if e[0]<x<e[-1] and e[-1]<2+1e-9]
    if m and e[-1]>2-1e-9 and e[-1]<2+1e-9: e=e[(e<=GR2[0]+1e-9)|(e==e[-1])]
    return np.unique(np.r_[e,m])
ACC=ctypes.CDLL(HERE+'/acc2.so')
class Grid:
    def __init__(g,NS): g.NS=np.asarray(NS); g.K=len(NS)-1; g.S={}; g.cg={}; g.log=lambda *a:print(*a,flush=True)
    def cells(g,f):          # C cells for step factor f: array, offsets per T cell
        if f not in g.cg:
            c=[]; of=[0]
            for i in range(g.K):
                if i==0: m=max(1,int(np.ceil(g.NS[0]/(f*2e-4)-1e-9))); e=np.linspace(0,g.NS[0],m+1); c+=list(zip(np.maximum(e[:-1],1e-5),e[1:]))
                a,b=g.NS[i],g.NS[i+1]; m=max(1,int(np.ceil((b-a)/(f*h0((a+b)/2))-1e-9))); e=refine(np.linspace(a,b,m+1)); c+=list(zip(e[:-1],e[1:])); of.append(len(c))
            g.cg[f]=np.array(c),np.array(of)
        return g.cg[f]
    def count(g,f): return np.diff(g.cells(f)[1])
    def strings(g,st,far,want):
        f,na,nu,ns,DM,PN=st[:6]; c,_=g.cells(f); return Strings(c,na,nu,ns,far,P=PN,DM=DM,want=want)
    def nodal(g):          # main part (all products) at the nodes, from very thin cells that start at the node
        n=len(g.NS); TT=torch.zeros(n,n,1025); w=np.r_[np.minimum(np.diff(g.NS),.06*np.array([h0(x) for x in g.NS[:-1]])),0]; C=[(x,x+max(v,1e-9)) if i<n-1 else (x-1e-3,x) for i,(x,v) in enumerate(zip(g.NS,w))]; p=np.r_[np.zeros(n-1,int),1]; Z=Strings(C,2048,16,2,0,P=2,DM=5)
        for a in range(0,n,64):
            for b in range(0,a+64,64):
                I,J=list(range(a,min(a+64,n))),list(range(b,min(b+64,n))); M=Z.bound(I,Z,J)[0]; v=torch.stack([torch.stack([M[x,y,p[i],p[j]] for y,j in enumerate(J)]) for x,i in enumerate(I)]); TT[a:a+len(I),b:b+len(J)]=v; TT[b:b+len(J),a:a+len(I)]=v.transpose(0,1)
        g.TT=TT; return TT
    def raises(g,st,pairs,out,BL=0,m=1):
        """raise of the given pairs (I >= J) of T cells at the setting st, written with out(I, J, [m, m, 1024]): m x m equal parts of the T cell have their own raise"""
        q=np.array(sorted(pairs)); mo=st[6]; g._raises(st[:6]+st[7:],q,out,BL or (160 if len(q)>.3*len(set(q[:,0]))*len(set(q[:,1])) else 48),int(mo=='F'),mo,m)
    def _raises(g,st,q,out,BL,far,mo,ms=1):          # in groups whose strings take at most disk.MAXB
        of=g.cells(st[0])[1]; two=len(st)>6 and st[4:6]+st[:1]!=st[6:9]; ofs=g.cells(st[8])[1] if two else of; rb=recbytes(st[2],st[3],far,st[1]); a=0
        while a<len(q):
            S=set(); by=0; b=a
            while b<len(q):
                i,j=map(int,q[b]); T={(0,i),(1,j)} if two else {(0,i),(0,j)}; d=sum((ofs if t else of)[x+1]-(ofs if t else of)[x] for t,x in T-S)*rb
                if b>a and by+d>disk.MAXB: break
                S|=T; by+=d; b+=1
            g._raises1(st,q[a:b],out,BL,far,mo,ms); a=b
    def _raises1(g,st,q,out,BL,far,mo,ms=1):
        c,of=g.cells(st[0]); t0=time.time(); two=len(st)>6; same=two and st[4:6]+st[:1]==st[6:9]; two=two and not same; cs,ofs=g.cells(st[8]) if two else (c,of); w_=lambda u,of:np.concatenate([np.arange(of[i],of[i+1]) for i in sorted(set(u))]); Z=g.strings(st,far,w_(q[:,0] if two else q.ravel(),of)); Y=g.strings((st[8],)+st[1:4]+st[6:8],far,w_(q[:,1],ofs)) if two else Z; t1=time.time(); rows={}; npr=0; mo_='A' if far else mo; BL=max(8,min(128,int(1.5e9/max(sizes(Z),sizes(Y)))))          # C cells per block
        for i,j in q: rows.setdefault(i,[]).append(j)
        def pos(i,x): return np.clip((x-g.NS[i])/(g.NS[i+1]-g.NS[i]),0,1)
        Il=sorted(rows); a=0
        while a<len(Il):          # rows of T cells with about BL C cells; long T cells are cut
            b=a+1; n=of[Il[a]+1]-of[Il[a]]
            while b<len(Il) and n+of[Il[b]+1]-of[Il[b]]<=BL: n+=of[Il[b]+1]-of[Il[b]]; b+=1
            RI=Il[a:b]; ci=np.concatenate([np.arange(of[i],of[i+1]) for i in RI]); ti=np.concatenate([np.full(of[i+1]-of[i],k) for k,i in enumerate(RI)]); Jl=sorted({j for i in RI for j in rows[i]}); x=0
            res={}
            while x<len(Jl):
                y=x+1; n=ofs[Jl[x]+1]-ofs[Jl[x]]
                while y<len(Jl) and n+ofs[Jl[y]+1]-ofs[Jl[y]]<=BL: n+=ofs[Jl[y]+1]-ofs[Jl[y]]; y+=1
                RJ=Jl[x:y]; cj=np.concatenate([np.arange(ofs[j],ofs[j+1]) for j in RJ]); tj=np.concatenate([np.full(ofs[j+1]-ofs[j],k) for k,j in enumerate(RJ)]); E=torch.full((len(RI)*ms,len(RJ)*ms,1024),-1e9)
                for u in range(0,len(ci),BL):
                    A=ci[u:u+BL]; SP=spec(Z,A,0,mo_)
                    for v in range(0,len(cj),BL):
                        B=cj[v:v+BL]; U,Vc=prod(Z,SP,len(A),spec(Y,B,1,mo_),len(B)); npr+=len(A)*len(B); wi=torch.tensor(np.array([[pos(RI[k],c[z,e]) for e in (0,1)] for k,z in zip(ti[u:u+BL],A)])).float(); wj=torch.tensor(np.array([[pos(RJ[k],cs[z,e]) for e in (0,1)] for k,z in zip(tj[v:v+BL],B)])).float()
                        ii,jj=np.array(RI)[ti[u:u+BL]],np.array(RJ)[tj[v:v+BL]]
                        sa,sb=[(np.floor(w.numpy()[:,0].astype(float)*ms+1e-4).astype(int).clip(0,ms-1),np.ceil(w.numpy()[:,1].astype(float)*ms-1e-4).astype(int).clip(1,ms)) for w in (wi,wj)]
                        if 1:
                            U=U.contiguous(); pp=lambda z,t:np.ascontiguousarray(z,t).ctypes.data_as(ctypes.c_void_p); I64=np.int64; keep_=[np.ascontiguousarray(z,I64) for z in (ii,jj,ti[u:u+BL],tj[v:v+BL],np.stack(sa,1),np.stack(sb,1))]; q_=[z.ctypes.data_as(ctypes.c_void_p) for z in keep_]; T_=lambda z:ctypes.c_void_p(z.data_ptr()); l_=ctypes.c_long
                            wi,wj=wi.contiguous(),wj.contiguous(); cp_=np.ascontiguousarray(np.minimum.outer(cap(Z,A),cap(Y,B)),np.float32); ACC.acc(l_(len(A)),l_(len(B)),l_(1025),T_(U),T_(Vc),cp_.ctypes.data_as(ctypes.c_void_p),T_(wi),T_(wj),q_[0],q_[1],T_(g.TT),l_(g.TT.shape[0]),q_[2],q_[3],q_[4],q_[5],l_(len(RI)),l_(len(RJ)),l_(ms),T_(E),int(os.environ.get('TH','8')))
                for z,i in enumerate(RI):
                    for w,j in enumerate(RJ):
                        if j in rows[i]: out(i,j,E[z*ms:z*ms+ms,w*ms:w*ms+ms].clone())
                x=y
            a=b
        g.log('  %s mode %s: %d T-cell pairs, %d C pairs, %s; strings %.0fs products %.0fs'%(st,mo,len(q),npr,Z.log.strip(),t1-t0,time.time()-t1))
