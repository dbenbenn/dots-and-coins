"""drive.py : all pairs of T cells of a store directory, in files by setting and block; every step resumes.
  plan  DIR STATE RULE.py [MAXH] [MAXG] : DIR/plan.json for onepass.py. STATE has lev.npy, NS.npy (box/tab/state.py). RULE.py defines SETS = {name: arguments of mkpair.setup}, choose(r, s, lev, c, e) -> (name, h, hy) (widths of the sides, mkpair.ends),
                                        hours(name, X, Y, products) with X, Y = lists of (distance, cells), kept, use, chunk (bytes and time of the kept side), TANG.
                                        A file keeps one side (`keep`): a band of its parts with at most MAXG GB, whose strings are at most a third of MAXH; everything of the other side goes by, cut at MAXH thread hours. `parts`: cells of which the file has only some parts.
  sample DIR FRAC [MAXH] [SEED] [TOT] [SKIP] : DIR/plan-sample.json from plan.json: of every set (except SKIP, with commas) blocks of neighbors (r x s) around random T cell pairs, together FRAC of the set, at least 6 blocks (sets of less than 100 pairs: 2):
                                        3 x 4 in sets of 5000 pairs and more, 2 x 2 from 100 on, smaller where 6 blocks need more than TOT x .5 thread hours (1.6 for 5000 pairs and more); of a cell of more than .2 h one random part; strips evenly over r. `block` of a file: number of the block of every cell
  sets  DIR                           : the modules Set*
  need  DIR JOBS THREADS [i/n]        : Need*, the raises that Lean needs (DIR/need); i/n: only this share of the files
  patch DIR NEW                       : store NEW with these raises (patch.py); then mkdata.sh NEW
  check DIR JOBS THREADS [i/n]        : Pair* -> DIR/lib (on the patched store)
  all   DIR                           : module PairAll: every cell, strip and the corner
  state DIR                           : what is done, refused, open
A file that fails is listed in DIR/fail.txt with the last lines of its output, the others go on. Results appear under their final name only when the program ended without error."""
import sys,os,json,subprocess,runpy,time,threading,concurrent.futures as cf,numpy as np
H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H); import mkpair as P
cmd,D=sys.argv[1],os.path.abspath(sys.argv[2])
def plan(): p=json.load(open(D+'/plan.json')); P.TANG[:]=p.get('tang',[]); return p
def share(F,a): i,n=map(int,(a or '0/1').split('/')); return F[i::n]
class Pl:                                          # cells, parts and costs of the entries of a plan
    def __init__(self,R): m=json.load(open(D+'/meta.json')); self.Y=np.array(m['Y'])/2**28; self.ix=np.fromfile(D+'/ix.bin',np.uint32); self.nc=cells(self.Y); self.R=R
    def sp(self,c,e): c,e=max(c,0),max(e,0); return int(self.ix[c*(c+1)//2+e]&255)
    def sides(self,k,L,parts=None):                # string cells of the sides (c, parts, a) of both distances, products
        X={}; Z={}; q=0; T={}; [T.setdefault((x[0],x[1]),[]).append(x[2:]) for x in parts or []]
        for c,e in L:
            s=self.sp(c,e); u=s if c>=0 else 1; v=s if e>=0 else 1; x=self.nc(c,u,k[1]); y=self.nc(e,v,k[2])
            for a in range(u):
                for b in range(min(v,a+1) if c==e>=0 else v):
                    if (c,e) not in T or any(t[0]<=a<t[1] and t[2]<=b<t[3] for t in T[c,e]): X[c,u,a]=x[a]; Z[e,v,b]=y[b]; q+=x[a]*y[b]
        return X,Z,q
    def cost(self,k,L,parts=None):                 # thread hours, GB kept if the s side or the r side stays
        X,Z,q=self.sides(k,L,parts); t=lambda T:[(self.Y[z[0]] if z[0]>=0 else 0.,n) for z,n in T.items()]
        return self.R['hours'](k[0],t(X),t(Z),q)+q*self.R['use'](k[0],'y'),sum(Z.values())*self.R['kept'](k[0],'y'),sum(X.values())*self.R['kept'](k[0],'x')
    def bands(self,k,L,side,MAXH,MAXG,KS=3):            # files of one setting with this side kept: a band of kept sides (cell, parts, part), as many as fit into MAXG, with everything of the other side; cut along that side if longer than MAXH
        i=1 if side=='y' else 0; g={}; nk=lambda z:self.nc(z[0],z[1],k[1+i])[z[2]]; hr=self.R['hours']; tm=lambda T,d:[(self.Y[z[0]] if z[0]>=0 else 0.,n) for z,n in T.items()]
        for c in L:
            s=self.sp(*c); v=s if c[i]>=0 else 1
            for b in range(v): g.setdefault((c[i],v,b),[]).append(c)
        u=self.R['kept'](k[0],side); F=[]; cur=[]; a=b_=0.
        for z in sorted(g):
            w=nk(z)*u
            t=hr(k[0],*(([],tm({z:nk(z)},0)) if i else (tm({z:nk(z)},0),[])),0)
            if cur and (a+w>MAXG or b_+t>MAXH/KS): F.append(cur); cur=[]; a=b_=0.          # its strings: at most this share of the time, they are computed again when the band is cut
            cur.append(z); a+=w; b_+=t
        F.append(cur); out=[]
        for B in F:
            us=self.R['use'](k[0],side); S={}                                   # by streamed cell: sides, products, entries
            for z in B:
                for c in g[z]:
                    s=self.sp(*c); o=c[1-i]; w=s if o>=0 else 1; x=self.nc(o,w,k[2-i]); r=S.setdefault(o,[{},0,{}]); r[2].setdefault(tuple(c),[]).append(z[2])
                    for a in range(w):
                        if c[0]==c[1]>=0 and (z[2]>a if i else a>z[2]): continue
                        r[0][o,w,a]=x[a]; r[1]+=x[a]*nk(z)
            Z=tm({z:nk(z) for z in B},0); hk=hr(k[0],*(([],Z) if i else (Z,[])),0); h=[(o,hr(k[0],*((tm(r[0],0),[]) if i else ([],tm(r[0],0))),r[1])+r[1]*us) for o,r in sorted(S.items())]; n=max(1,int(np.ceil(sum(x for _,x in h)/max(MAXH-hk,1.)))); lim=sum(x for _,x in h)/n; J=[]; a=0.
            def put():
                e=[]; C=[]
                for o in J:
                    for c,b in S[o][2].items():
                        C.append(c); s=self.sp(*c); w=s if c[1-i]>=0 else 1; v=s if c[i]>=0 else 1; b=sorted(b)
                        if len(b)==v: continue
                        while b:
                            m=1
                            while m<len(b) and b[m]==b[0]+m: m+=1
                            e.append([*c,0,w,b[0],b[0]+m] if i else [*c,b[0],b[0]+m,0,w]); b=b[m:]
                m=[sum(S[o][0].values()) for o in J]; g_=float(sum(nk(z) for z in B)*u); w=self.R['cellgb'](k[0],side); ch=self.R['chunk'](k[0],side); ch=max(ch//2,ch-max(m)+1); x=y=0          # onepass.file closes a chunk after the T cell with which it has ch string cells; a T cell of more than 2 ch is cut
                for v in m: x+=min(v,2*ch); y=max(y,x); x=x if x<ch else 0
                out.append(dict(cells=C,parts=e,keep=side,ch=ch,hours=float(a+hk),gb=g_,mem=g_+1.2*y*w+2,kept=len(B)))
            for o,x in h:
                if J and a+x>lim*1.02: put(); J=[]; a=0.
                J.append(o); a+=x
            put()
        return out
def cells(Y):                                      # number of cells of the sides (c, a, s), a < s; c < 0: the strip near 0
    memo={}
    def nc(c,s,h):
        k=(c,s,tuple(h) if isinstance(h,list) else h)
        if k not in memo: memo[k]=[len(P.ends(Y[0]-P.S1,h))-1] if c<0 else [len(P.ends((Y[c+1]-Y[c])/s,h,Y[c]+a*(Y[c+1]-Y[c])/s))-1 for a in range(s)]
        return memo[k]
    return nc
def make(st,R,MAXH,MAXG):
    q=Pl(R); Y=q.Y; N=len(Y)-1; NS=np.load(st+'/NS.npy'); lev=np.load(st+'/lev.npy'); assert len(NS)==N+1 and abs(NS-Y).max()<1e-7,'state and store have different nodes'
    P.TANG[:]=R.get('TANG',[]); B={}; F=[]
    for c in range(N):
        for e in range(-1,c+1): B.setdefault(R['choose'](Y[c],Y[max(e,0)] if e>=0 else 0.,int(lev[c,max(e,0)]),c,e),[]).append((c,e))
    for k in sorted(B,key=str):
        V=[q.bands(k,B[k],i,MAXH,MAXG,s) for i in 'yx' for s in (3,5)]; V=min(V,key=lambda V:sum(f['hours'] for f in V))
        for f in V: f.update(set=k[0],h=k[1],hy=k[2],name='%s_%d'%(k[0],len(F))); F.append(f)
    k=R['choose'](0.,0.,int(lev[0,0]),-1,-1); h=q.cost(k,[(-1,-1)]); F.append(dict(name='corner',set=k[0],h=k[1],hy=k[2],cells=[(-1,-1)],parts=[],keep='y',ch=8,hours=float(h[0]),gb=float(h[1])))
    F.sort(key=lambda f:-f['hours']); assert len({f['name'] for f in F})==len(F) and len({tuple(c) for f in F for c in f['cells']})==N*(N+1)//2+N+1
    json.dump(dict(sets={s:R['SETS'][s] for s in {f['set'] for f in F}},N=N,tang=P.TANG,files=F),open(D+'/plan.json','w'))
    print(len(F),'files, thread hours %.1f, longest file %.2f, at most %.1f GB kept, memory of a file at most %.1f GB'%(sum(f['hours'] for f in F),F[0]['hours'],max(f['gb'] for f in F),max(f.get('mem',0) for f in F)))
    for s in sorted({f['set'] for f in F}): L=[f for f in F if f['set']==s]; print('  ',s,len(L),'files %.1f h, longest %.1f, kept %s, at most %.1f GB, memory %.1f'%(sum(f['hours'] for f in L),max(f['hours'] for f in L),'/'.join(sorted({f['keep'] for f in L})),max(f['gb'] for f in L),max(f.get('mem',0) for f in L)))
def sample(R,FR,MAXH,seed,TOT,skip):
    p=plan(); q=Pl(R); rg=np.random.default_rng(seed); K={}; F=[]; nb=0
    for f in p['files']:
        for c in f['cells']: K.setdefault((f['set'],f['h'],f['hy']),set()).add(tuple(c))
    for k in sorted(K):
        if k[0] in skip: continue
        S=K[k]; L=sorted(c for c in S if c[1]>=0); Z=sorted(c for c in S if c[1]<0<=c[0]); t=len(L); many=t>=100; lim=(1.6 if t>=5000 else .5)*TOT; B=[]; u,v=0,0
        def one(c):                                # a cell of more than .2 h: one random part
            if q.cost(k,[c])[0]<=.2: return None
            s=q.sp(*c); a=int(rg.integers(s)) if c[0]>=0 else 0; b=0 if c[1]<0 else int(rg.integers(a+1 if c[0]==c[1] else s)); return [*c,a,a+1,b,b+1]
        cs=lambda z:q.cost(k,[c for c,_ in z],[x for _,x in z if x])[0]
        for u,v in ((3,4),(2,2),(1,2),(1,1)) if t>=5000 else ((2,2),(1,2),(1,1)) if many else ((1,1),):          # the largest blocks of which 6 are within the limit
            B=[]; used=set(); h=0; n=min(6 if many else 2,t); m=max(n,round(min(FR*t/u/v,60)))
            for i in rg.permutation(t):
                if len(B)>=m: break
                c,e=L[i]
                if (c,e) in used: continue
                z=[((x,y),one((x,y))) for x in range(c-u//2,c-u//2+u) for y in range(e-v//2,e-v//2+v) if (x,y) in S and (x,y) not in used]; g=cs(z)
                if len(B)>=n and h+g>lim: break
                B.append(z); used|={c for c,_ in z}; h+=g
            if h<=lim: break
        B+=[[(Z[i],one(Z[i]))] for i in sorted({round(x) for x in np.linspace(0,len(Z)-1,min(len(Z),max(1,min(6,round(len(Z)/40)))))})] if Z else []          # strips: evenly over r
        g=[]
        def put(g): C=[c for _,z in g for c,_ in z]; X=[x for _,z in g for _,x in z if x]; h=q.cost(k,C,X); F.append(dict(name='s%s_%d'%(k[0],len(F)),set=k[0],h=k[1],hy=k[2],cells=C,parts=X,keep='y',ch=R['chunk'](k[0],'y'),block=[j for j,z in g for _ in z],hours=float(h[0]),gb=float(h[1])))
        for z in B:
            if g and cs([x for _,y in g for x in y]+z)>MAXH: put(g); g=[]
            g=g+[(nb,z)]; nb+=1
        if g: put(g)
    F.sort(key=lambda f:-f['hours']); json.dump(dict(p,files=F,sets={s:p['sets'][s] for s in {f['set'] for f in F}}),open(D+'/plan-sample.json','w')); print(len(F),'files',nb,'blocks',sum(len(f['cells']) for f in F),'pairs and strips, thread hours %.1f, longest %.2f, at most %.1f GB kept'%(sum(f['hours'] for f in F),F[0]['hours'],max(f['gb'] for f in F)))
    for s in sorted(p['sets']): Q=[f for f in F if f['set']==s]; print('  ',s,'%d cells in %d blocks %.2f h'%(sum(len(f['cells']) for f in Q),sum(len(set(f['block'])) for f in Q),sum(f['hours'] for f in Q)),end=';')
def run(F,J,T,kind):
    os.makedirs(D+'/log',exist_ok=True); os.makedirs(D+'/need',exist_ok=True); done=(lambda f:os.path.exists(D+'/need/%s.ok'%f['name'])) if kind=='Need' else (lambda f:os.path.exists(D+'/lib/Pair%s.olean'%f['name']))
    todo=[f for f in F if not done(f)]; tot=sum(f['hours'] for f in todo); lk=threading.Lock(); z=[0,0.,0]; t0=time.time(); print(len(F)-len(todo),'done before,',len(todo),'files to do, about %.1f thread hours'%tot,flush=True)
    def one(f):
        n=f['name']; P.pairs(D,n,f['set'],[tuple(c) for c in f['cells']],f['h'],hy=f['hy'],need=kind=='Need'); t=time.time(); tmp='%s/lib/Pair%s.olean'%(D,n)
        r=subprocess.run(['bash',H+'/run.sh',D,kind+n]+(['olean.part'] if kind=='Pair' else []),capture_output=True,text=True,env=dict(os.environ,TH=str(T),LEAN_NUM_THREADS=str(T))); out=r.stdout+r.stderr; ok=r.returncode==0 and 'error' not in out
        if kind=='Need' and ok:
            v=np.fromfile(D+'/need/%s.i32'%n,np.int32); K=json.load(open(D+'/need/%s.json'%n)); ok=len(v)==1024*len(K)
            if ok and v.max()>=2**30: ok=False; b=sorted({tuple(k[:2]) for k,x in zip(K,v.reshape(-1,1024)) if x.max()>=2**30}); out+='\nrefused cells %s'%b
            if ok: open(D+'/need/%s.ok'%n,'w').write('%.0f s\n'%(time.time()-t))
        if kind=='Pair' and ok: os.replace(tmp+'.part',tmp)
        open(D+'/log/%s%s.txt'%(kind,n),'w').write(out)
        with lk:
            z[0]+=1; z[1]+=f['hours']; z[2]+=not ok; print('%s %s %.0f s (%.0f planned at %d threads) %s | %d of %d, %.0f %%, failed %d, %.1f h left'%(kind,n,time.time()-t,f['hours']*3600/T,T,'ok' if ok else 'FAILED',z[0],len(todo),100*z[1]/max(tot,1e-9),z[2],(time.time()-t0)/3600*(tot-z[1])/max(z[1],1e-9)),flush=True)
            if not ok: open(D+'/fail.txt','a').write('== %s%s\n%s\n'%(kind,n,out[-1500:]))
        return ok
    with cf.ThreadPoolExecutor(J) as ex: r=list(ex.map(one,todo))
    print('END',sum(r),'ok',len(r)-sum(r),'failed',flush=True); return all(r)
def all_():
    p=plan(); F=p['files']; N=p['N']; A=[f['name'] for f in F if any(e>=0 for _,e in f['cells'])]; S=[f['name'] for f in F if any(e<0<=c for c,e in f['cells'])]; co=[f['name'] for f in F if [-1,-1] in f['cells']][0]
    part=[F[i:i+64] for i in range(0,len(F),64)]; hd='set_option maxHeartbeats 0\nset_option maxRecDepth 1000000\nset_option autoImplicit false\nnamespace SigmaFifteen.Sto\nopen Data\n'
    for i,L in enumerate(part):                    # 64 files at a time: one statement for their cells, one for their strips
        n=[f['name'] for f in L]; cat=lambda x:' ++ '.join('Pair%s.%s'%(a,x) for a in n)
        pf=lambda th:'  simp only [List.mem_append] at hc\n  rcases hc with '+'('*(len(n)-1)+'h'+''.join(' | h)' for _ in n[1:])+'\n'+''.join('  · exact Pair%s.%s c h\n'%(a,th) for a in n)
        open(D+'/src/PairG%d.lean'%i,'w').write(''.join('import Pair%s\n'%a for a in n)+hd+f'def C{i} : List (ℕ × ℕ) := {cat("C")}\ndef S{i} : List ℕ := {cat("S")}\ntheorem c{i} : ∀ c ∈ C{i}, Cell 12 One.b15 One.q15 raw.tab c.1 c.2 := by\n  intro c hc; unfold C{i} at hc\n{pf("cells")}theorem s{i} : ∀ c ∈ S{i}, Strip 12 One.b15 One.q15 raw.tab c := by\n  intro c hc; unfold S{i} at hc\n{pf("strips")}end SigmaFifteen.Sto\n')
    k=range(len(part)); cat=lambda x:' ++ '.join('%s%d'%(x,i) for i in k); alt='('*(len(part)-1)+'h'+''.join(' | h)' for _ in k[1:])
    pf=lambda x:f'  simp only [List.mem_append] at h\n  rcases h with {alt}\n'+''.join('  · exact %s%d %s h\n'%(x,i,'(c, c\')' if x=='c' else 'c') for i in k)
    open(D+'/src/PairAll.lean','w').write('import Solutions.Sigma15.StoJ\n'+''.join('import PairG%d\n'%i for i in k)+hd+f'''theorem covC : covA ({cat("C")}) {N} = true := by native_decide
theorem covS : covL ({cat("S")}) {N} = true := by native_decide
theorem size : raw.Y.size = {N+1} := by native_decide
theorem pairs_all : ∀ c c', c' ≤ c → c + 1 < raw.Y.size → Cell 12 One.b15 One.q15 raw.tab c c' := fun c c' h1 h2 => by
  have h := covA_ok covC c c' h1 (Nat.lt_of_succ_lt_succ (Nat.lt_of_lt_of_eq h2 size))
{pf("c")}theorem strips_all : ∀ c, c + 1 < raw.Y.size → Strip 12 One.b15 One.q15 raw.tab c := fun c h2 => by
  have h := covL_ok covS c (Nat.lt_of_succ_lt_succ (Nat.lt_of_lt_of_eq h2 size))
{pf("s")}theorem corner : Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true := Pair{co}.corner
end SigmaFifteen.Sto
''')
    for x in ['PairG%d'%i for i in k]+['PairAll']:
        if not os.path.exists(D+'/lib/%s.olean'%x): subprocess.run(['bash',H+'/run.sh',D,x,'olean'],check=True)
    print('PairAll made')
if cmd=='plan': make(sys.argv[3],runpy.run_path(sys.argv[4]),float(sys.argv[5]) if len(sys.argv)>5 else 24,float(sys.argv[6]) if len(sys.argv)>6 else 12)
elif cmd=='sample': A=sys.argv[3:]+['']*5; sample(runpy.run_path(H+'/rule.py'),float(A[0]),float(A[1] or 2),int(A[2] or 1),float(A[3] or 1),A[4].split(','))
elif cmd=='sets':
    for s,a in plan()['sets'].items(): P.setup(D,s,**a); os.path.exists(D+'/lib/Set%s.olean'%s) or subprocess.run(['bash',H+'/run.sh',D,'Set'+s,'olean'],check=True)
elif cmd=='need': sys.exit(not run(share(plan()['files'],(sys.argv[5:] or [0])[0]),int(sys.argv[3]),int(sys.argv[4]),'Need'))
elif cmd=='check': sys.exit(not run(share(plan()['files'],(sys.argv[5:] or [0])[0]),int(sys.argv[3]),int(sys.argv[4]),'Pair'))
elif cmd=='patch':
    F=plan()['files']; miss=[f['name'] for f in F if not os.path.exists(D+'/need/%s.ok'%f['name'])]; assert not miss,('needs missing',miss[:10]); E=os.path.abspath(sys.argv[3])
    subprocess.run([sys.executable,H+'/patch.py',D,E]+[f['name'] for f in F],check=True); json.dump(plan(),open(E+'/plan.json','w'))
elif cmd=='all': all_()
elif cmd=='state':
    F=plan()['files']; a=[f for f in F if os.path.exists(D+'/need/%s.ok'%f['name'])]; b=[f for f in F if os.path.exists(D+'/lib/Pair%s.olean'%f['name'])]
    for t,L in (('need',a),('check',b)): print(t,len(L),'of',len(F),'files, %.1f of %.1f hours'%(sum(f['hours'] for f in L),sum(f['hours'] for f in F)))
