"""onepass.py : files of pairs in one pass (StoW `runF`, theorem StoX `runF_ok`).
base(D) : StoreY (nodes), StoreB (nodes and index: the table without values)
file    : Str<name>.lean, compiled to machine code. The strings of one side of the file (`keep`) stay in memory, packed; the sides of the other distance go through in chunks. For every rectangle: products, the raise
          they need, its bytes and the check against exactly this raise; all computed once, when One<name> starts. Sides, chunks and rectangles are in D/row/<name>.dat, nodal values in D/row/<name>.slice (from D/tv.bin).
          One<name>.lean: rows -> D/row/<name>.{key,row}, literal, the theorems.
One<name>.use : the cells and strips lie below every table with these nodes and parts, at least these nodal values and at least the stored raises: it does not depend on the raises of any state."""
import os,sys,json,numpy as np
H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H); import mkpair as P
def base(D):
    for x in ('src','lib','so','row','log'): os.makedirs(D+'/'+x,exist_ok=True)
    m=json.load(open(D+'/meta.json')); hd='set_option autoImplicit false\nnamespace SigmaFifteen.Sto.Data\n'
    open(D+'/src/StoreY.lean','w').write(hd+'@[noinline] def nodesY : Array Nat := #%s\nend SigmaFifteen.Sto.Data\n'%m['Y'])
    open(D+'/src/StoreIx0.lean','w').write('import Solutions.Sigma15.StoR\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\nnamespace SigmaFifteen.Sto.Data\ndef ixN : Array Nat := nat_files% "'+D+'/ix.bin" 0 4096 '+str(-(-os.path.getsize(D+'/ix.bin')//4096))+'\n@[noinline] def Ix0 : Array Nat := #[ixN.foldr (fun x a => a <<< 32768 + x) 0]\nend SigmaFifteen.Sto.Data\n')          # as in mkdata.sh
    open(D+'/src/StoreB.lean','w').write('import StoreIx0\nimport StoreY\n'+hd+'@[noinline] def rawB : Raw where\n  Y := nodesY\n  oT := %d\n  w := %d\n  nb := %d\n  ix := thunks %d Ix0\n  tv := #[]\n  rz := #[]\nend SigmaFifteen.Sto.Data\n'%(m['oT'],m['w'],m['nb'],4*m['pairs']))
CH0=32                            # string cells of a chunk (plan: `ch`; fewer where a cell has very many jobs)
def file(D,name,st,cells,h,hy=None,s1=None,parts=None,keep='y',ch=None):
    """keep: the side whose strings stay in memory ('y' the second distances, 'x' the first); the sides of the other one go through in chunks of about CH string cells.
    parts = list of [c, e, a0, a1, b0, b1]: of these cells or strips only the parts a0 <= a < a1, b0 <= b < b1; several files together make them. A cell without an entry is complete."""
    CH=ch or CH0; m=json.load(open(D+'/meta.json')); Y=np.array(m['Y'])/2**28; ix=np.fromfile(D+'/ix.bin',np.uint32); sp=lambda c,e:int(ix[c*(c+1)//2+e]&255); b1=round((s1 or P.S1)*2**28); W=np.diff(m['Y']); kx=keep=='x'; os.makedirs(D+'/row',exist_ok=True)
    cells=sorted({tuple(map(int,c)) for c in cells},key=lambda c:(c[1],c[0]) if kx else c); PT={}; [PT.setdefault((x[0],x[1]),[]).append(x[2:]) for x in parts or []]; assert cells and (-1,-1) not in PT and set(PT)<=set(cells); full=lambda c:c not in PT
    def ends(c,s,a,h): return P.ends((Y[c+1]-Y[c])/s if c>=0 else Y[0]-(s1 or P.S1),h,Y[c]+a*(Y[c+1]-Y[c])/s if c>=0 else None)
    K={}; units={}                         # kept sides (T cell, part, parts) -> number, ends; by streamed T cell: its rectangles (streamed side, kept side)
    def reg(T,k,h):
        if k not in T: T[k]=(len(T),ends(k[0],k[2],k[1],h))
        return k
    st_={}
    for c,e in cells:
        s=sp(max(c,0),max(e,0)); assert W[max(c,0)]%s==0 and W[max(e,0)]%s==0,'parts must have whole ends (mkstore.py)'
        u=units.setdefault(e if kx else c,dict(R=[],cells=[])); u['cells'].append((c,e))
        for a in range(s if c>=0 else 1):
            for b in range(1 if e<0 else a+1 if c==e else s):
                if not full((c,e)) and not any(q[0]<=a<q[1] and q[2]<=b<q[3] for q in PT[c,e]): continue
                x=(c,a,s if c>=0 else 1); y=(e,b,s if e>=0 else 1); v,k=(y,x) if kx else (x,y); reg(st_,v,(hy or h) if kx else h); reg(K,k,h if kx else (hy or h)); u['R'].append((v,k))
    nc=lambda T,k:len(T[k][1])-1; L=[]; DC=[]; DS=[]; cur=[[],[]]
    def put(R,C):                          # a chunk: rectangles R; cells C that it covers alone
        V={}; [V.setdefault(v,len(V)) for v,_ in R]; G={}
        for v,k in R: G.setdefault(k,[]).append(v)
        tot=sum(nc(st_,v)*nc(K,k) for v,k in R); lim=min(max(tot/48,16),256); J=[]
        for k,vs in G.items():             # groups with the same kept side, cut so that all threads have work
            g=[]; w=0
            for v in vs:
                g.append((K[k][0],V[v]) if kx else (V[v],K[k][0])); w+=nc(st_,v)*nc(K,k)
                if w>=lim: J.append(g); g=[]; w=0
            if g: J.append(g)
        J.sort(key=lambda g:-len(g)); L.append((list(V),J,[c for c in C if c[1]>=0 and full(c)],[c[0] for c in C if c[1]<0<=c[0] and full(c)],(-1,-1) in C))
    for u in units.values():
        vs=list(dict.fromkeys(v for v,_ in u['R'])); n=sum(nc(st_,v) for v in vs)
        if (n>2*CH and len(vs)>1 and (-1,-1) not in u['cells']):        # this T cell alone is more than a chunk: its parts go through one after the other
            if cur[0]: put(*cur); cur=[[],[]]
            g=[]; w=0
            for i,v in enumerate(vs):
                g.append(v); w+=nc(st_,v)
                if w>=CH or i==len(vs)-1: q=set(g); put([r for r in u['R'] if r[0] in q],[]); g=[]; w=0
            DC+=[c for c in u['cells'] if c[1]>=0 and full(c)]; DS+=[c for c,e in u['cells'] if e<0 and full((c,e))]
        else:
            cur[0]+=u['R']; cur[1]+=u['cells']
            if sum(nc(st_,v) for v in {v for v,_ in cur[0]})>=CH: put(*cur); cur=[[],[]]
    if cur[0]: put(*cur)
    nl=lambda l,f:[len(l)]+[x for a in l for x in f(a)]; fs=lambda T:lambda k:[max(k[0],0),k[1],k[2],int(k[0]<0),b1 if k[0]<0 else 0]+nl(T[k][1],lambda e:[int(e)])
    dat=nl(list(K),fs(K))+nl(L,lambda c:nl(c[0],fs(st_))+nl(c[1],lambda g:nl(g,list))+nl(c[2],list)+nl(c[3],lambda x:[x])+[int(c[4])])+nl(DC,list)+nl(DS,lambda x:[x])
    f=D+'/row/'+name; open(f+'.dat','w').write(' '.join(map(str,dat))+' '); n=sum(len(g) for c in L for g in c[1])
    need={}                                # nodal values: for every node k the interval of the l that occur
    for c,e in cells:
        for k in (max(c,0),max(c,0)+1):
            for l in (max(e,0),max(e,0)+1): a,b=max(k,l),min(k,l); z=need.setdefault(a,[b,b]); z[0]=min(z[0],b); z[1]=max(z[1],b)
    k0=min(need); tv=np.memmap(D+'/tv.bin',np.uint8,'r'); r=[]; o=0
    with open(f+'.slice','wb') as g:
        for k in range(k0,max(need)+1):
            if k not in need: r.append((0,0,0)); continue
            a,b=need[k]; i=(k*(k+1)//2+a)*3075; q=np.array(tv[i:i+(b-a+1)*3075]).reshape(-1,3).astype(np.uint32); v=q[:,0]|q[:,1]<<8|q[:,2]<<16; g.write((np.stack([v>>s&63 for s in (0,6,12,18)],1)+48).astype(np.uint8).tobytes()); r.append((a,b-a+1,o)); o+=(b-a+1)*1025
    kb='true' if kx else 'false'
    open(D+'/src/Str%s.lean'%name,'w').write(f'''import Solutions.Sigma15.StoW
import StoreB
import Set{st}
{P.HEAD}namespace SigmaFifteen.Sto.One{name}
open Data
@[noinline] def dat : Fil := rdF (include_str "{f}.dat")
def K : List Side := dat.K
def L : List Chunk := dat.L
@[noinline] def sl : Slice := ⟨{k0}, #{r}, (include_str "{f}.slice").toUTF8⟩
@[noinline] def T : Tab := sl.tab rawB.tab
@[noinline] def B : Kept := kept {kb} Set{st}.Z Set{st}.E nodesY K
@[noinline] def U : List (ByteArray × Bool) := runF {kb} T Set{st}.Z Set{st}.E Set{st}.o 1048576 K B L
end SigmaFifteen.Sto.One{name}
''')
    hyp='{Q : Tab} (e1 : Q.Y = rawB.tab.Y) (e2 : Q.oT = rawB.tab.oT) (e4 : Q.sp = rawB.tab.sp) (h : sl.le Q = true) (h4 : leK d Q ks = true)'; args=f'Set{st}.rect (T := T) rfl h1 h2 h3 e1 e2 e4 (Slice.le_ok h) h4'
    open(D+'/src/One%s.lean'%name,'w').write(f'''import Str{name}
import Solutions.Sigma15.StoX
{P.HEAD}namespace SigmaFifteen.Sto.One{name}
open Data
def C : List (ℕ × ℕ) := L.flatMap Chunk.C ++ dat.D
def S : List ℕ := L.flatMap Chunk.S ++ dat.DS
def co : Bool := L.any Chunk.co
def ks : List RK := keysF {kb} K L
def P : List (RK × Bool × Bool) := allF {kb} K L
#eval writeK "{f}" ks U
def rowN : Array ℕ := nat_files% "{f}.row" 0 1118208 {-(-n//1024)}
@[noinline] def d : Array (Thunk ByteArray) := thunks 1118208 rowN
theorem h1 : globF {kb} T Set{st}.Z Set{st}.E K L dat.D dat.DS = true := by native_decide
theorem h2 : U.all (fun u => u.2) = true := by native_decide
theorem h3 : leLit d U = true := by native_decide
theorem use {hyp} :
    (∀ c ∈ C, Cell 12 One.b15 One.q15 Q c.1 c.2) ∧ (∀ c ∈ S, Strip 12 One.b15 One.q15 Q c) ∧ (co = true → Part 12 One.b15 One.q15 Q 0 0 0 0 true true) :=
  runF_ok {args}
theorem parts {hyp} : ∀ k ∈ P, Part 12 One.b15 One.q15 Q k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2 :=
  runF_part {args}
end SigmaFifteen.Sto.One{name}
#print axioms SigmaFifteen.Sto.One{name}.use
''')
    return sum(nc(st_,v) for v in st_),sum(nc(K,k) for k in K),n
# ---- driver: python onepass.py CMD DIR ..; plan.json from drive.py plan
#   sets  DIR                     : modules Grid*, Set* and their libraries DIR/so/SET.so; StoreY, StoreB
#   run   DIR JOBS THREADS [i/n]  : all files of the plan (one.sh), longest first; resumes: a file is done when DIR/lib/OneNAME.olean exists
#   rows  DIR NEW                 : store NEW: the table with exactly the raises of the files (needs all files); then mkdata.sh NEW. For training: dec(rows of rz.bin) = raise of T/2 in 2^-16, 1024 angle steps, order of ix.bin
#   export DIR OUT.npz            : raises of the finished files in the unit and order of box/tab
#   all   DIR NEW                 : modules Use* and PairAll in NEW (cells, strips, corner of its table `raw`)
def plan(D): p=json.load(open(D+'/plan.json')); P.TANG[:]=p.get('tang',[]); return p
def sets(D):
    import subprocess as sp
    base(D)
    for s,a in plan(D)['sets'].items():
        P.setup(D,s,**a); f=D+'/src/Set%s.lean'%s; t=open(f).read()
        t=t.replace('import Solutions.Sigma15.StoK','import Solutions.Sigma15.StoX').replace('end SigmaFifteen.Sto.Set'+s,f'theorem rect : Rect g One.q15 Z E o :=\n  rect_set (g := g) Grid{a["grid"]}.vol gL gd (V := V) rfl (Bs := Grid{a["grid"]}.Bs) Grid{a["grid"]}.good (der := der) (L := L) rfl (B := B) rfl (ks := ks) rfl (Bool.and_eq_true_iff.1 zB_ok).2 (Bool.and_eq_true_iff.1 zB_ok).1 e1 e2 e3 e4 e5 e6 eB eB\'\nend SigmaFifteen.Sto.Set'+s); open(f,'w').write(t)
        if not (os.path.exists(D+'/so/%s.so'%s) and os.path.exists(D+'/lib/Set%s.olean'%s) and os.path.getmtime(D+'/so/%s.so'%s)>os.path.getmtime(D+'/libsto.so')): sp.run(['bash',H+'/mkso.sh',D,s,'StoreY','StoreIx0','StoreB','Grid'+a['grid'],'Set'+s],check=True)
def run(D,J,T,share='0/1'):
    import subprocess,threading,time,concurrent.futures as cf
    i,n=map(int,share.split('/')); F=plan(D)['files'][i::n]; os.makedirs(D+'/log',exist_ok=True); done=lambda f:os.path.exists(D+'/lib/One%s.olean'%f['name']); todo=[f for f in F if not done(f)]
    tot=sum(f['hours'] for f in todo); lk=threading.Lock(); z=[0,0.,0]; t0=time.time(); print(len(F)-len(todo),'done before,',len(todo),'files to do, about %.1f thread hours'%tot,flush=True)
    def one(f):
        m=f['name']; t=time.time(); file(D,m,f['set'],f['cells'],f['h'],f['hy'],f.get('s1'),f.get('parts'),f.get('keep','y'),f.get('ch')); r=subprocess.run(['bash',H+'/one.sh',D,m,f['set']],capture_output=True,text=True,env=dict(os.environ,TH=str(T),LEAN_NUM_THREADS=str(T))); o=r.stdout+r.stderr; ok=r.returncode==0 and done(f) and 'sorry' not in o
        open(D+'/log/One%s.txt'%m,'w').write(o)
        with lk:
            z[0]+=1; z[1]+=f['hours']; z[2]+=not ok; print('%s %.0f s (%.0f planned at %d threads) %s | %d of %d, %.0f %%, failed %d, about %.1f h left'%(m,time.time()-t,f['hours']*3600/T,T,'ok' if ok else 'FAILED',z[0],len(todo),100*z[1]/max(tot,1e-9),z[2],(time.time()-t0)/3600*(tot-z[1])/max(z[1],1e-9)),flush=True)
            if not ok: open(D+'/fail.txt','a').write('== %s exit %d\n%s\n'%(m,r.returncode,o[-1500:]))
        for x in ('so/Str%s.so','c/Str%s.c','c/Str%s.o','row/%s.slice','row/%s.dat'):
            if ok and os.path.exists(D+'/'+x%m): os.remove(D+'/'+x%m)
        return ok
    with cf.ThreadPoolExecutor(J) as ex: r=list(ex.map(one,todo))
    print('END',sum(r),'ok',len(r)-sum(r),'failed',flush=True); return all(r)
def dec(q): return (q[:,1].astype(np.int64)*256+q[:,0])[:,None]*16+(q[:,3].astype(np.int64)*256+q[:,2])[:,None]*np.minimum(q[:,68:],np.repeat(q[:,4:68],16,1))
def keys(D,f): return np.fromfile(D+'/row/%s.key'%f['name'],np.uint16).reshape(-1,4).astype(np.int64)
def kid(K): return ((K[:,0]*4096+K[:,1])*256+K[:,2])*256+K[:,3]
lev=lambda f:int(f.get('patch') or 0)          # 0: a file of the plan, 1: `patch`, 2: a patch of patches ..
def patched(D,F):                          # by level l: parts (as numbers) that finished files of a higher level prove once more with finer steps: the rows of the files of level l do not count there
    K=[(lev(f),kid(keys(D,f))) for f in F if lev(f) and os.path.exists(D+'/lib/One%s.olean'%f['name'])]
    return [np.unique(np.concatenate([np.zeros(0,np.int64)]+[k for v,k in K if v>l])) for l in range(1+max([0]+[lev(f) for f in F]))]
def rows(D,E,part=False):                  # part: missing rows keep the raise of DIR/rz.bin (tests)
    import patch as X
    m=json.load(open(D+'/meta.json')); assert m['nb']==64 and m['w']==1; ix=np.fromfile(D+'/ix.bin',np.uint32); N=int(m['rows']); out=np.zeros((N,1092),np.uint8); have=np.zeros(N,bool); again={}
    F=plan(D)['files']; miss=[f['name'] for f in F if not os.path.exists(D+'/lib/One%s.olean'%f['name'])]; assert part or not miss,('not done',len(miss),miss[:5])
    pk=patched(D,F)
    for f in F:
        if f['name'] in miss: continue
        g=D+'/row/'+f['name']; K=np.fromfile(g+'.key',np.uint16).reshape(-1,4).astype(np.int64); q=np.fromfile(g+'.row',np.uint8).reshape(-1,1092); assert len(K)==len(q)
        if len(pk[lev(f)]): w=~np.isin(kid(K),pk[lev(f)]); K,q=K[w],q[w]
        if not len(K): continue
        c,e,a,b=K.T; x=ix[c*(c+1)//2+e].astype(np.int64); s=x&255; t=(x>>8)+np.where(c==e,a*(a+1)//2+b,a*s+b)
        first=np.zeros(len(t),bool); first[np.unique(t,return_index=True)[1]]=True; new=first&~have[t]
        for i in np.nonzero(~new)[0]: again.setdefault(int(t[i]),[]).append(q[i].copy())
        out[t[new]]=q[new]; have[t]=True
    for t,l in again.items():              # a part in several files (cell and strip): the largest raise, encoded again
        v=np.maximum.reduce([dec(y[None])[0] for y in [out[t]]+l]); out[t]=X.enc2(v[None])[0]; assert (dec(out[t][None])[0]>=v).all()
    print('rows',N,'from files',int(have.sum()),'in several files',len(again))
    if not have.all(): assert part,'parts without a row'; old=np.fromfile(D+'/rz.bin',np.uint8).reshape(-1,1092); out[~have]=old[~have]
    os.makedirs(E+'/lib',exist_ok=True); os.makedirs(E+'/src',exist_ok=True); out.tofile(E+'/rz.bin'); json.dump(m,open(E+'/meta.json','w'))
    for x in ('tv.bin','ix.bin','plan.json'):
        if not os.path.lexists(E+'/'+x) or os.path.islink(E+'/'+x):          # never a symbolic link: mkdata.sh reads its size
            if os.path.lexists(E+'/'+x): os.remove(E+'/'+x)
            os.link(os.path.realpath(D+'/'+x),E+'/'+x)
def export(D,out):                         # raises of the finished files for the tables: ij (r cell, s cell), m parts, part = a m + b, z (n, 1024): Z over TT in the unit of T, i.e. T = TT + z
    ix=np.fromfile(D+'/ix.bin',np.uint32); K=[]; q=[]; st=[]; F=plan(D)['files']; pk=patched(D,F)
    for f in F:
        g=D+'/row/'+f['name']
        if os.path.exists(D+'/lib/One%s.olean'%f['name']) and os.path.exists(g+'.row'): k=keys(D,f); w=~np.isin(kid(k),pk[lev(f)]); K.append(k[w]); q.append(np.fromfile(g+'.row',np.uint8).reshape(-1,1092)[w]); st+=[f['set']]*len(K[-1])
    K=np.concatenate(K); q=np.concatenate(q); c,e,a,b=K.T; m=(ix[c*(c+1)//2+e]&255).astype(np.int64); np.savez(out,ij=K[:,:2],m=m,part=a*m+b,z=np.concatenate([(2*dec(q[i:i+8192])/65536-4).astype(np.float32) for i in range(0,len(q),8192)]),set=np.array(st)); print('rows',len(K),'->',out)
def all_(D,E):
    import subprocess
    p=plan(D); F=p['files']; N=p['N']; hd='set_option maxHeartbeats 0\nset_option maxRecDepth 1000000\nset_option autoImplicit false\nnamespace SigmaFifteen.Sto\nopen Data\n'; pk=patched(D,F); AF=[f for f in F if np.isin(kid(keys(D,f)),pk[lev(f)]).any()]; an={f['name'] for f in AF}; PF=[f for f in F if f.get('patch')]
    assert not any([-1,-1] in f['cells'] for f in AF+PF); W=[f for f in F if f['name'] not in an]; G=[W[i:i+16] for i in range(0,len(W),16)]          # AF: files that lost parts to a patch; they go the way of the parts (StoXs `runF_part_skip`)
    if PF: open(E+'/src/Skip.lean','w').write('import Solutions.Sigma15.StoXs\n'+''.join('import One%s\n'%f['name'] for f in PF)+hd+''.join('def PK%d : List RK := '%l+' ++ '.join('One%s.ks'%f['name'] for f in PF if lev(f)>l)+'\n' for l in range(max(map(lev,PF))))+'end SigmaFifteen.Sto\n')
    # nodes and parts of the new table are those of StoreB: some minutes of type checking, once
    open(E+'/src/StoreEq.lean','w').write('import Store\nimport StoreB\nimport Solutions.Sigma15.StoX\nset_option autoImplicit false\nnamespace SigmaFifteen.Sto.Data\ntheorem eqY : raw.tab.Y = rawB.tab.Y := rfl\ntheorem eqO : raw.tab.oT = rawB.tab.oT := rfl\ntheorem eqS : raw.tab.sp = rawB.tab.sp := rfl\nend SigmaFifteen.Sto.Data\n')
    for i,L in enumerate(G):
        s='import StoreEq\n'+''.join('import One%s\n'%f['name'] for f in L)+hd; n=[f['name'] for f in L]
        for f,a in zip(L,n): s+=f'theorem u{a} : (∀ c ∈ One{a}.C, Cell 12 One.b15 One.q15 raw.tab c.1 c.2) ∧ (∀ c ∈ One{a}.S, Strip 12 One.b15 One.q15 raw.tab c) ∧ (One{a}.co = true → Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) := One{a}.use (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)\n'
        cat=lambda x:' ++ '.join('One%s.%s'%(a,x) for a in n); alt='('*(len(n)-1)+'h'+''.join(' | h)' for _ in n[1:])
        pf=lambda pr:('  simp only [List.mem_append] at hc\n' if len(n)>1 else '')+(f'  rcases hc with {alt}\n'+''.join('  · exact u%s%s c h\n'%(a,pr) for a in n) if len(n)>1 else '  exact u%s%s c hc\n'%(n[0],pr))
        s+=f'def C{i} : List (ℕ × ℕ) := {cat("C")}\ndef S{i} : List ℕ := {cat("S")}\ntheorem c{i} : ∀ c ∈ C{i}, Cell 12 One.b15 One.q15 raw.tab c.1 c.2 := by\n  intro c hc; unfold C{i} at hc\n{pf(".1")}theorem s{i} : ∀ c ∈ S{i}, Strip 12 One.b15 One.q15 raw.tab c := by\n  intro c hc; unfold S{i} at hc\n{pf(".2.1")}'
        for f in L:
            if [-1,-1] in f['cells']: s+=f'theorem corner : Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true := u{f["name"]}.2.2 (by native_decide)\n'
        open(E+'/src/Use%d.lean'%i,'w').write(s+'end SigmaFifteen.Sto\n#print axioms SigmaFifteen.Sto.c%d\n'%i)
    Z=[f for f in F if f.get('parts') or f['name'] in an or (AF and f.get('patch'))]; X=sorted({(q[0],q[1]) for f in Z for q in f.get('parts') or []}); H=[Z[i:i+16] for i in range(0,len(Z),16)]; nU=len(G); PM=[]
    if Z:                                  # cells made of several files: all parts of these files (Par0 ..), then one statement for the cells
        ty=lambda S:f'∀ k ∈ {S}, Part 12 One.b15 One.q15 raw.tab k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 k.2.1 k.2.2'
        def un(n,L,nm,pr): return f'def {nm} : List (RK × Bool × Bool) := {" ++ ".join(L)}\ntheorem p{nm} : {ty(nm)} := by\n  intro k hk; unfold {nm} at hk\n'+(('  simp only [List.mem_append] at hk\n  rcases hk with '+'('*(len(L)-1)+'h'+' | h)'*(len(L)-1)+'\n'+''.join('  · exact %s k h\n'%a for a in pr)) if len(L)>1 else '  exact %s k hk\n'%pr[0])
        for i,L in enumerate(H):
            n=[f['name'] for f in L]; s='import StoreEq\n'+'import Skip\n'*(len(AF)>0)+''.join('import One%s\n'%a for a in n)+hd; pl=lambda a:f'allS {"true" if next(f for f in L if f["name"]==a).get("keep","y")=="x" else "false"} One{a}.K One{a}.L PK{lev(next(f for f in L if f["name"]==a))}' if a in an else f'One{a}.P'
            for f,a in zip(L,n): s+=f'theorem v{a} : {ty("("+pl(a)+")")} := runF_part_skip Set{f["set"]}.rect (T := One{a}.T) rfl One{a}.h1 One{a}.h2 One{a}.h3 eqY eqO eqS (Slice.le_ok (by native_decide)) (by native_decide)\n' if a in an else f'theorem v{a} : {ty(f"One{a}.P")} := One{a}.parts (Q := raw.tab) eqY eqO eqS (by native_decide) (by native_decide)\n'
            open(E+'/src/Par%d.lean'%i,'w').write(s+un(i,['(%s)'%pl(a) for a in n],'KP%d'%i,['v'+a for a in n])+'end SigmaFifteen.Sto\n'); PM.append('Par%d'%i)
        s=''.join('import Par%d\n'%i for i in range(len(H)))+hd+un(0,['KP%d'%i for i in range(len(H))],'KP',['pKP%d'%i for i in range(len(H))])
        s+=f'def C{nU} : List (ℕ × ℕ) := {[c for c in X if c[1]>=0]}{"".join(" ++ One%s.C"%f["name"] for f in AF)}\ndef S{nU} : List ℕ := {[c for c,e in X if e<0]}{"".join(" ++ One%s.S"%f["name"] for f in AF)}\ntheorem vK : covK raw.tab.sp KP C{nU} S{nU} = true := by native_decide\n'
        s+=f'theorem c{nU} : ∀ c ∈ C{nU}, Cell 12 One.b15 One.q15 raw.tab c.1 c.2 := (covK_ok vK pKP).1\ntheorem s{nU} : ∀ c ∈ S{nU}, Strip 12 One.b15 One.q15 raw.tab c := (covK_ok vK pKP).2\nend SigmaFifteen.Sto\n#print axioms SigmaFifteen.Sto.c{nU}\n'
        open(E+'/src/Use%d.lean'%nU,'w').write(s)
    k=range(len(G)+(len(Z)>0)); cat=lambda x:' ++ '.join('%s%d'%(x,i) for i in k); alt='('*(len(k)-1)+'h'+''.join(' | h)' for _ in k[1:])
    pf=lambda x:('  simp only [List.mem_append] at h\n  rcases h with %s\n'%alt if len(k)>1 else '')+''.join('  %sexact %s%d %s h\n'%('· ' if len(k)>1 else '',x,i,'(c, c\')' if x=='c' else 'c') for i in k)
    open(E+'/src/PairAll.lean','w').write('import Solutions.Sigma15.StoJ\n'+''.join('import Use%d\n'%i for i in k)+hd+f'''theorem covC : covA ({cat("C")}) {N} = true := by native_decide
theorem covS : covL ({cat("S")}) {N} = true := by native_decide
theorem size : raw.Y.size = {N+1} := by native_decide
theorem pairs_all : ∀ c c', c' ≤ c → c + 1 < raw.Y.size → Cell 12 One.b15 One.q15 raw.tab c c' := fun c c' h1 h2 => by
  have h := covA_ok covC c c' h1 (Nat.lt_of_succ_lt_succ (Nat.lt_of_lt_of_eq h2 size))
{pf("c")}theorem strips_all : ∀ c, c + 1 < raw.Y.size → Strip 12 One.b15 One.q15 raw.tab c := fun c h2 => by
  have h := covL_ok covS c (Nat.lt_of_succ_lt_succ (Nat.lt_of_lt_of_eq h2 size))
{pf("s")}end SigmaFifteen.Sto
''')
    # results of an older version of the checker must not be mixed with the new one: nothing else would notice it
    W=os.path.expanduser('~/claude/prove2me_workspace/.lake/build/lib/lean/Solutions/Sigma15/StoX.olean'); old=[f['name'] for f in p['files'] if os.path.exists(D+'/lib/One%s.olean'%f['name']) and os.path.getmtime(D+'/lib/One%s.olean'%f['name'])<os.path.getmtime(W)]; assert not old,('files older than StoX.olean, run them again',len(old),old[:5])
    for x in [f for f in os.listdir(D+'/lib') if f.endswith('.olean') and f[:3] in ('One','Set','Str','Gri') or f in ('StoreB.olean','StoreY.olean')]:
        if not os.path.exists(E+'/lib/'+x): os.link(D+'/lib/'+x,E+'/lib/'+x)
    return ['StoreEq']+['Skip']*(len(PF)>0)+PM+['Use%d'%i for i in k]+['PairAll']
if __name__=='__main__':
    c,D=sys.argv[1],os.path.abspath(sys.argv[2]); A=sys.argv[3:]
    if c=='sets': sets(D)
    elif c=='run': sys.exit(not run(D,int(A[0]),int(A[1]),*A[2:3]))
    elif c=='rows': rows(D,os.path.abspath(A[0]),part=A[1:]==['part'])
    elif c=='export': export(D,A[0])
    elif c=='all': print(' '.join(all_(D,os.path.abspath(A[0]))),'-> batch.py: StoreEq alone first, then Par*, then Use*, then PairAll')
