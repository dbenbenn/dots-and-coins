"""pbulk.py: the inequalities of part C for all z cells of allow.json (machine program of PrVp/PrZp, waves from the P side), one set of Lean modules per z cell.

  pbulk.py init RUN --allow allow.json --series DIR [--only K:lo:hi ...] [--slices 22] [--rows 8] [--replace] [--relib]
        again with other --only: adds stretches. The program is frozen with the first init.
        RUN/src: node modules PkN_N<K><i> (waves as orbit representatives) and parts PkB_<K><c>_<k0>; RUN/lib: the oleans of the program; RUN/libpair.so (from pso.sh)
  pbulk.py run RUN [-j THREADS] [--only K:lo:hi ...]      needs lean, RUN and an olean tree of Mathlib (WS, default ~/claude/prove2me_workspace), not the repo.
        One Lean process at a time with THREADS threads; what is compiled is skipped. A failed part does not stop the run; its base cells are written to RUN/failed.txt
  pbulk.py probe RUN [-j THREADS] [--step 8] [--cap 200000]    cost of each z cell on every 8th row, and the base cells that fail or need many boxes (probe.txt)
  pbulk.py hard RUN [-n 1000]     hard roots of part C for each z cell (hard.txt)
  pbulk.py fails RUN [-j THREADS]     where the failed base cells fail: position, refused box, gap (RUN/report.txt)
  pbulk.py status RUN
  pbulk.py join RUN BULKRUN     in the workspace: theorems of the z cells, HypE / HypJ for the groups of BULKRUN (bulk.py, same allow.json and series), then FarBounds; with BULKRUN/src/FarData.lean also module FarB

Series files wd-K-z.txt: P0, then `a b m C D` (unit 2^-30), exactly symmetric (C/symwd.py), modes 0..M for every frequency.
"""
import sys,os,re,json,time,shutil,subprocess,argparse,threading,hashlib,concurrent.futures as cf
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); sys.dont_write_bytecode=True
from bulk import enc,zi,put,load,OPT,WS,PRE
SO=os.path.expanduser('~/.cache/rotlatD/libpair.so'); TOL,NP,DP='0.01',6,34
# further programs, added later for some z cells only: module with the heuristic ('' if it is in the first program), its name. Everything else is BesSp (program) and BesS (soundness for every heuristic). The first program stays frozen.
# A tuple is a heuristic; a dict is a whole checker with the statement of chkV_sound (BesTp, BesT): program module, proof module, checker, test of one box, heuristic (diagnosis), soundness theorem.
Z='SigmaFifteen.FarR.Pair.Z.'
PROGS={'2':('PrYp',Z+'spY'),'3':{'mod':'PrYq','proof':'PrYr','ck':Z+'chkY3','bx':Z+'boxY3','sp':Z+'spY3','snd':Z+'chkY3_sound'},
       '4':{'mod':'PrYs','proof':'PrYt','ck':Z+'chkY4','bx':Z+'boxY4','sp':Z+'spY4','snd':Z+'chkY4_sound'},
       # program 5: the box tests of 3 and 1/2 (from depth 10 on); 5 with the heuristic of 3, 6 with that of 4. The diagnosis uses both tests from the root on: it can pass a root that the proof refuses, not the other way round
       '5':{'mod':'PrYu','proof':'PrYv','ck':Z+'chkY5','bx':'(fun Pf H h0 bp0 bp1 z0 z1 s t b => SigmaFifteen.FarR.Pair.P5.boxV Pf H h0 bp0 bp1 z0 z1 s t true b)','sp':Z+'spY3','snd':Z+'chkY5_sound'},
       '6':{'mod':'PrYu','proof':'PrYv','ck':Z+'chkY5x','bx':'(fun Pf H h0 bp0 bp1 z0 z1 s t b => SigmaFifteen.FarR.Pair.P5.boxV Pf H h0 bp0 bp1 z0 z1 s t true b)','sp':Z+'spY4','snd':Z+'chkY5x_sound'},
       # program 5 (heuristic of 3); a refused root is tried again below and above z = 2 (BesX, BesY). 'cs': the theorem is ChkSound itself
       '7':{'mod':'BesX','proof':'BesY','ck':'SigmaFifteen.Bes.Q.chkY5z','bx':'(fun Pf H h0 bp0 bp1 z0 z1 s t b => SigmaFifteen.FarR.Pair.P5.boxV Pf H h0 bp0 bp1 z0 z1 s t true b)','sp':Z+'spY3','snd':'SigmaFifteen.Bes.Q.chkY5z_sound','cs':1},
       # program 6 of part C (polar boxes of x - w are split in z while 4 h3 > h0) with the cut and the halvings of 7; 8 with the heuristic of 3, 9 with that of 4
       '8':{'mod':'BesX6','proof':'BesY6','ck':'SigmaFifteen.Bes.Q.chkY6z','bx':'(fun Pf H h0 bp0 bp1 z0 z1 s t b => SigmaFifteen.FarR.Pair.P5.boxV Pf H h0 bp0 bp1 z0 z1 s t true b)','sp':'(fun bp0 bp1 z0 z1 s t b => '+Z+'yzSplit b ('+Z+'spY3 bp0 bp1 z0 z1 s t b))','snd':'SigmaFifteen.Bes.Q.chkY6z_sound','cs':1},
       '9':{'mod':'BesX6','proof':'BesY6','ck':'SigmaFifteen.Bes.Q.chkY6xz','bx':'(fun Pf H h0 bp0 bp1 z0 z1 s t b => SigmaFifteen.FarR.Pair.P5.boxV Pf H h0 bp0 bp1 z0 z1 s t true b)','sp':'(fun bp0 bp1 z0 z1 s t b => '+Z+'yzSplit b ('+Z+'spY4 bp0 bp1 z0 z1 s t b))','snd':'SigmaFifteen.Bes.Q.chkY6xz_sound','cs':1}}
def orb(a,b):
    r=[(a,b)]
    for _ in range(5): p,q=r[-1]; r.append(((p-q)//2,(3*p+q)//2))
    d={}
    for p,q in r: d.setdefault((p,q),1)
    for p,q in r: d.setdefault((-p,q),-1)
    return d
def reps(fn):
    """P0, M and the data of one frequency per orbit; refuses a list that is not exactly symmetric"""
    with open(fn) as f: P0=int(f.readline()); W={}; [W.setdefault((a,b),{}).__setitem__(m,(C,D)) for a,b,m,C,D in (map(int,l.split()) for l in f if l.strip())]
    M=max(max(c) for c in W.values()); seen=set(); out=[]
    for f in sorted(W):
        if f in seen: continue
        c=W[f]; assert sorted(c)==list(range(M+1)),'%s: modes of %s are not 0..%d'%(fn,f,M)
        for g,s in orb(*f).items():
            seen.add(g); assert g in W and all(W[g].get(m)==(C,s*D) for m,(C,D) in c.items()),'%s is not symmetric at %s, %s (C/symwd.py)'%(fn,f,g)
        out+=[f[0],f[1]]+[x for m in range(M+1) for x in c[m]]
    return P0,M,out,sum(map(len,W.values()))
def sel(cells,only,K):
    o=[x.split(':') for x in only or []]
    return [c for c in cells if not o or any(k==K and float(l)-1e-9<=c[1]/2**28 and c[2]/2**28<=float(h)+1e-9 for k,l,h in o)]
def covers(u,al):
    """covC of BesU.lean"""
    def g(c):
        x=c[0]
        for d in u:
            if d[0]<=x and d[2]<=c[2]:
                if c[1]<=d[1]: return True
                x=max(x,d[1])
        return False
    return all(map(g,al))
def init(a):
    """adds cells to RUN. Names come from the position in allow.json alone (cell E7, node NE7), so stretches can be added in any order and nothing compiled is lost; the series files are copied to RUN/series"""
    R=a.run; [os.makedirs(R+d,exist_ok=True) for d in ('/src','/log','/lib/Solutions/Sigma15','/lib/Solutions/Sigma15R','/series')]
    A=json.load(open(a.allow)); al={K:[[zi(l),zi(h),round(t*65536,3)] for l,h,t in sorted(A[K])] for K in 'EJ'}; f=R+'/cfg.json'
    cfg=json.load(open(f)) if os.path.exists(f) else {'allow':al,'nodes':{},'cells':[],'slices':a.slices,'rows':a.rows}
    if cfg['allow']!=al: raise SystemExit('RUN belongs to another allow.json')
    if not a.cells and cfg.get('work',al)!=al: raise SystemExit('RUN uses other cells than allow.json: give --cells')
    U=json.load(open(a.cells)) if a.cells else A; cfg['work']={K:[[zi(l),zi(h),round(t*65536,3)] for l,h,t in sorted(U[K])] for K in 'EJ'}   # the cells in use: those of allow.json or unions and shifts of them (bes/zcells.py)
    for K in 'EJ': assert covers(cfg['work'][K],al[K]),'the cells in use do not cover those of allow.json with values at most theirs'
    lib(R,a.relib); W={(K,c[0],c[1]) for K in 'EJ' for c in cfg['work'][K]}; gone=[c for c in cfg['cells'] if (c['K'],c['z0'],c['z1']) not in W]; old={c['name']:c for c in cfg['cells'] if c not in gone}; new=[]
    if gone: print('no longer in use:',*[c['name'] for c in gone])
    for K in 'EJ':
        base=[(zi(l),zi(h)) for l,h,_ in sorted(A[K])]; zs=sorted({z for c in base for z in c}); ix={z:'N%s%d'%(K,i) for i,z in enumerate(zs)}; nm={c:'%s%d'%(K,i) for i,c in enumerate(base)}   # cells and nodes of allow.json keep their names, others are named by z
        full=[[K,zi(l),zi(h),(l,h)] for l,h,_ in sorted(U[K])]; want=sel(full,a.only,K); [ix.setdefault(z,'N%sz%d'%(K,z)) for c in full for z in c[1:3]]
        S=[s for s in load(a.series,K) if s[1]=='wd']; done=set()
        for c in want:
            for z in c[3]:
                n=ix[zi(z)]
                if n in done: continue
                done.add(n); s=min(S,key=lambda t:abs(t[0]-z),default=None)
                if s is None or abs(s[0]-z)>(6e-6 if zi(z) in zs else 1e-7): raise SystemExit('no wave file for %s %r'%(K,z))
                sha=hashlib.sha256(open(s[2],'rb').read()).hexdigest(); o=cfg['nodes'].get(n); X=R+'/src/PkN_%s.lean'%n
                if o and o['sha']==sha and os.path.exists(X): continue
                if o and o['sha']!=sha:
                    if not a.replace: raise SystemExit('node %s (z = %r) has another series file already; --replace takes the new one and its cells are run again'%(n,z))
                    print('node',n,'is replaced')
                P0,M,v,nw=reps(s[2]); b='wd-%s-%.7f.txt'%(K,z); shutil.copy2(s[2],R+'/series/'+b); cfg['nodes'][n]={'z':z,'file':b,'sha':sha}
                put(X,'''import Solutions.Sigma15R.BesQp
'''+OPT+'''namespace SigmaFifteen.Bes.Pk.%s
/-! node z = %r of %s: %d waves, modes 0 .. %d -/
def P0 : Int := %d
def l : List WD := Q.expand %d "%s"
def nd : FarR.Pair.Pp.ND := Q.mkND P0 l
theorem ndE : nd = Q.mkND P0 l := rfl
theorem sym : symOK l = true := by native_decide
theorem pre : (FarR.Pair.Pp.prep 7 P0 l).isSome = true := by native_decide
end SigmaFifteen.Bes.Pk.%s
'''%(n,z,K,nw,M,P0,M,''.join(map(enc,v)),n)); print(n,z,s[2],nw,'waves',flush=True)
        for c in full:
            if c in want: new.append(dict({'name':nm.get((c[1],c[2]),'%sz%d_%d'%(K,c[1],c[2]-c[1])),'K':K,'z0':c[1],'z1':c[2],'n0':ix[c[1]],'n1':ix[c[2]]},**({} if a.prog=='1' else {'prog':a.prog})))
    if a.prog!='1': lib2(R,a.prog)
    for c in new:
        o=old.get(c['name']); k=cfg['slices']
        if o and prog(o)!=prog(c) and not a.replace and all(proved(R,o,k0) for k0 in cuts(o,k)): print(c['name'],'is proved with program',prog(o),'and stays'); continue
        old[c['name']]=c
        for k0 in cuts(c,k): put(R+'/src/%s.lean'%pm(c,k0),part(c,k0,last(c,k,k0),cfg['rows']))
    cfg['cells']=sorted(old.values(),key=lambda c:(c['K'],c['z0'])); put(f,json.dumps(cfg)); print('%d cells in this run, %d of them named now'%(len(old),len(new)))
def closure(roots):
    """all modules of the workspace (not Mathlib) that these import"""
    todo=list(roots); seen=[]
    while todo:
        x=todo.pop(); f='%s/%s.lean'%(WS,x.replace('.','/'))
        if x in seen or not os.path.exists(f): continue
        seen.append(x)
        for l in open(f):
            m=re.match(r'(?:public )?import (?:all )?([\w.]+)',l)
            if m: todo.append(m[1])
            elif l.strip() and not l.startswith(('--','module','/-')): break
    return seen
def extra(R):
    return {f:json.load(open(R+'/'+f)) for f in os.listdir(R) if re.fullmatch(r'lib\d+\.list',f)}
def libhash(R,prog='1'):
    if prog!='1':
        h=hashlib.sha256(open(R+'/lib.id','rb').read())
        for x in sorted(extra(R)['lib%s.list'%prog]): h.update(x.encode()); h.update(open(R+'/lib/'+x,'rb').read())
        h.update(open(R+'/libpair%s.so'%prog,'rb').read()); return h.hexdigest()
    other={os.path.basename(x) for l in extra(R).values() for x in l}
    h=hashlib.sha256()
    for d,_,F in sorted(os.walk(R+'/lib/Solutions')):
        for f in sorted(F):
            if f.endswith('.olean') and f not in other: h.update(f.encode()); h.update(open(d+'/'+f,'rb').read())
    h.update(open(R+'/libpair.so','rb').read()); return h.hexdigest()
def wsdiff(R):
    """oleans of the program in RUN that differ from those of the workspace"""
    return [f for d,_,F in os.walk(R+'/lib/Solutions') for f in F if f.endswith('.olean') and open(d+'/'+f,'rb').read()!=open(WS+'/.lake/build/lib/lean/'+os.path.relpath(d,R+'/lib')+'/'+f,'rb').read()]
def lib(R,relib=False):
    """oleans and library of the program, frozen with the first init: an old library must not vouch for new definitions, and compiled parts hold only for the program they were made with. --relib takes the present program and throws away every compiled node and part"""
    here=os.path.dirname(os.path.abspath(__file__)); [shutil.copy2(here+'/'+f,R) for f in ('bulk.py','pbulk.py','pso.sh','../C/hardroots.py') if here!=os.path.abspath(R)]; i=R+'/lib.id'
    if os.path.exists(i) and not relib:
        if open(i).read()!=libhash(R): raise SystemExit('the program in RUN was changed (lib.id)')
        d=wsdiff(R)
        if d: raise SystemExit('the workspace has another program than RUN: %s. Restore it, or --relib (all parts anew)'%d)
        return
    subprocess.run(['bash',here+'/pso.sh'],check=True); shutil.rmtree(R+'/lib/Solutions')
    for x in sorted(closure(['Solutions.Sigma15R.BesQ'])):
        src=WS+'/'+x.replace('.','/')+'.lean'; f=WS+'/.lake/build/lib/lean/'+x.replace('.','/')+'.olean'; t=R+'/lib/'+x.replace('.','/')+'.olean'
        if os.path.getmtime(f)<os.path.getmtime(src): raise SystemExit('%s is newer than its olean'%src)
        os.makedirs(os.path.dirname(t),exist_ok=True); shutil.copy2(f,t)
    shutil.copy2(SO,R+'/libpair.so'); shutil.copy2(WS+'/lean-toolchain',R); n=0
    for f in os.listdir(R+'/lib'):
        if f.startswith('Pk'): os.remove(R+'/lib/'+f); n+=1
    if n: print('the program changed: %d compiled modules of this run are discarded'%n)
    open(i,'w').write(libhash(R))
def lib2(R,prog):
    """adds a further program, frozen in the same way; the first one is not touched"""
    q=PROGS[prog]; f=R+'/lib%s.id'%prog; top=[q['mod'],'BesTp'] if isinstance(q,dict) else [q[0],'BesSp']
    if os.path.exists(f):
        if open(f).read()!=libhash(R,prog): raise SystemExit('program %s in RUN was changed'%prog)
        return
    P=PRE.replace('/','.'); L=[]; ol=lambda x:WS+'/.lake/build/lib/lean/'+x.replace('.','/')+'.olean'
    first=closure([P+'BesQ']); new=[x for x in closure([P+m for m in top if m]) if x not in first]
    for x in new:
        if os.path.getmtime(ol(x))<os.path.getmtime(WS+'/'+x.replace('.','/')+'.lean'):   # only the time changed? compile again and compare
            t=os.path.expanduser('~/.cache/rotlatD/again.olean'); subprocess.run(['lake','env','lean','-o',t,x.replace('.','/')+'.lean'],cwd=WS,check=True,capture_output=True)
            if open(t,'rb').read()!=open(ol(x),'rb').read(): raise SystemExit('%s is not the compiled form of its source'%ol(x))
    subprocess.run(['bash',os.path.dirname(os.path.abspath(__file__))+'/pso.sh',prog]+[x.split('.')[-1] for x in new if not x.endswith('.BesSp')],check=True)
    for x in new:
        y=x.replace('.','/')+'.olean'; L.append(y); t=R+'/lib/'+y
        if os.path.exists(t) and open(t,'rb').read()!=open(ol(x),'rb').read(): raise SystemExit('%s differs from the one of another program in RUN'%y)
        if not os.path.exists(t): shutil.copy2(ol(x),t)
    put(R+'/lib%s.list'%prog,json.dumps(sorted(L))); shutil.copy2(SO.replace('.so',prog+'.so'),R); put(f,libhash(R,prog)); print('program',prog,':',*L)
def prog(c): return c.get('prog','1')
def whole(c): return prog(c)!='1' and isinstance(PROGS[prog(c)],dict)
def fn(c,f):
    """the function f of the program of this cell"""
    return 'Q.'+f+('' if prog(c)=='1' else 'C' if whole(c) else 'H')
def spn(c,diag=False):
    """its extra arguments: the heuristic, or the checker (for the diagnosis: test of one box and heuristic)"""
    q=PROGS.get(prog(c)); return '' if prog(c)=='1' else q[1]+' ' if not whole(c) else q['bx']+' '+q['sp']+' ' if diag else q['ck']+' '
def pimp(c):
    q=PROGS.get(prog(c)); m=['BesQ']+([] if prog(c)=='1' else ['BesTp',q['mod']] if whole(c) else ['BesSp',q[0]]); return ''.join('import Solutions.Sigma15R.%s\n'%x for x in m if x)
def sndt(c):
    """ChkSound of its checker, from the theorem of part C"""
    if PROGS[prog(c)].get('cs'): return PROGS[prog(c)]['snd']
    return '(by intro _ _ _ _ h0 h1 _ _ h2 h3 _ _ _ _ _ hb _ _ _ hin a b c d e f g; exact %s SigmaFifteen.FarR.OneB.Sm.cosOK h0 h1 h2 h3 hb hin a b c d e f g)'%PROGS[prog(c)]['snd']
def pm(c,k0): return 'PkB_%s_%d'%(c['name'],k0)
DEP=os.path.dirname(os.path.abspath(__file__))+'/depth.json' # {cell: depth}: cells not named have DP; a proved part holds for the depth in its source
if not os.path.exists(DEP): DEP=os.path.dirname(os.path.dirname(DEP))+'/pairs/depth.json'
DEPTH=json.load(open(DEP)) if os.path.exists(DEP) else {}
def dep(c):
    """depth of the recursion and rows per task (None: as in cfg.json); in depth.json a number, [depth, rows] or [depth, rows, first slices of the parts]"""
    v=DEPTH.get(c['name'],[64,1] if 'z' in c['name'] else DP); return v[:2] if isinstance(v,list) else [v,None]
# single rows proved with another program (BesV): RUN/rows.json {cell: [[slice, row, program, depth], ...]}. Such a row is a part of its own, number 1000 (slice + 1) + row, and is left out of the part of its slice (rows per task: 1).
RWS=os.path.dirname(DEP)+'/rows.json'; ROWS=json.load(open(RWS)) if os.path.exists(RWS) else {}
def exc(c): return {1000*(x[0]+1)+x[1]:x for x in ROWS.get(c['name'],[])}
# whole parts with another program than the cell (the other parts stay proved): RUN/progs.json {cell: {first slice: program}}
PGS=os.path.dirname(DEP)+'/progs.json'; PARTS=json.load(open(PGS)) if os.path.exists(PGS) else {}
def pc(c,k0):
    """the cell with the program of this part"""
    x=exc(c).get(k0); p=x[2] if x else PARTS.get(c['name'],{}).get(str(k0)); return dict(c,prog=p) if p else c
def mixed(c): return bool(exc(c)) or any(p!=prog(c) for p in PARTS.get(c['name'],{}).values())
def tl(c,k0,k1,w):
    """the list of tasks of a part"""
    x=exc(c).get(k0)
    if x: return '[(%d, %d, 1)]'%(x[0],x[1])
    l='Q.tasksOf %d %d %d'%(k0,k1,w); y=[x for x in exc(c).values() if k0<=x[0]<k1]; assert not y or w==1,'single rows need one row per task'
    return '(%s).filter (fun t => !(%s))'%(l,' || '.join('(t.1 == %d && t.2.1 == %d)'%(x[0],x[1]) for x in y)) if y else l
def cuts(c,k): return cuts0(c,k)+sorted(exc(c))
def cuts0(c,k):
    """first slices of the parts of a cell: every k-th, or the third entry in depth.json"""
    v=DEPTH.get(c['name']); return v[2] if isinstance(v,list) and len(v)>2 else list(range(0,44,k))
def last(c,k,k0): return ([x for x in cuts0(c,k) if x>k0]+[44])[0] if k0<44 else k0+1
def args(c): return '%s.nd %s.nd (Int.ofNat %d) (Int.ofNat %d) %s %s %d %d'%(c['n0'],c['n1'],c['z0'],c['z1'],'true' if c['K']=='E' else 'false',TOL,NP,dep(c)[0])
def part(c,k0,k1,w):
    w=dep(c)[1] or w; x=exc(c).get(k0); ar=args(c).rsplit(' ',1)[0]+' %d'%x[3] if x else args(c); L=tl(c,k0,k1,w); c=pc(c,k0)
    return 'import PkN_%s\nimport PkN_%s\n'%(c['n0'],c['n1'])+pimp(c)+OPT+"""namespace SigmaFifteen.Bes.Pk.%s
open FarR.Pair
/-! cell of %s: z from %.7f to %.7f, slices %d to %d -/
theorem ok_%d : %s Pgen rules_gen p0_gen %s%s (%s) = 0 := by native_decide
end SigmaFifteen.Bes.Pk.%s
"""%(c['name'],c['K'],c['z0']/2**28,c['z1']/2**28,k0,k1-1,k0,fn(c,'tasksBad'),spn(c),ar,L,c['name'])
# ---------------------------------------------------------------- running
def thr(R,j):
    """threads for the next Lean process: j, or with a file RUN/threads (numbers: many few load GB) `many` if the load of all others (5-minute load without our own pair processes) leaves room for two processes with `many` threads below `load` and GB of memory are available, else `few`"""
    f=R+'/'+os.environ.get('THREADS_FILE','threads') # a second queue has its own file
    if not os.path.exists(f): return j
    many,few,load,gb=map(int,open(f).read().split()); av=int(re.search(r'MemAvailable: *(\d+)',open('/proc/meminfo').read())[1])>>20
    own=sum(int(m[1]) for m in re.finditer(r'(?m)^\S*/bin/lean -j (\d+) .*/Pk[BPQR]_',subprocess.run(['ps','-eo','args'],capture_output=True,text=True).stdout))
    return many if os.getloadavg()[1]-own+2*many<=load and av>=gb else few
class Run:
    def __init__(s,a):
        s.R=os.path.abspath(a.run)
        if open(s.R+'/lib.id').read()!=libhash(s.R): raise SystemExit('the program in RUN was changed (lib.id)')
        for f in extra(s.R):
            q=f[3:-5]
            if open(s.R+'/lib%s.id'%q).read()!=libhash(s.R,q): raise SystemExit('program %s in RUN was changed'%q)
        s.cfg=json.load(open(s.R+'/cfg.json')); s.j=a.j; s.ws=os.path.expanduser(a.ws); s.t0=time.time(); s.lim=a.limit; s.lk=threading.Lock()
    def say(s,*a): print(time.strftime('%d. %H:%M:%S'),*a,flush=True)
    def path(s,full):
        p=[s.R+'/lib']+[d for q in sorted(os.listdir(s.ws+'/.lake/packages')) for d in [s.ws+'/.lake/packages/%s/.lake/build/lib/lean'%q] if os.path.isdir(d)]
        return ':'.join([s.ws+'/.lake/build/lib/lean']+p if full else p)
    def lean(s,X,deps=(),full=False,j=1,force=False,quiet=False,prog='1'):
        """compiles src/X.lean unless its olean is newer than source and deps; returns (ok, output)"""
        src='%s/src/%s.lean'%(s.R,X); ol='%s/lib/%s.olean'%(s.R,X); lg='%s/log/%s.log'%(s.R,X); mt=os.path.getmtime
        if not force and os.path.exists(ol) and all(mt(ol)>=mt(f) for f in [src]+['%s/lib/%s.olean'%(s.R,d) for d in deps]): return True,open(lg).read()
        t=time.time(); e=dict(os.environ,LEAN_PATH=s.path(full),LEAN_NUM_THREADS=str(j)); new='%s/lib/%s.new'%(s.R,X)
        p=subprocess.Popen(['lean','-j',str(j),'--load-dynlib=%s/libpair%s.so'%(s.R,'' if prog=='1' else prog),'-R',s.R+'/src','-o',new,src],cwd=s.R,env=e,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        try: out=p.communicate(timeout=60*s.lim)[0]; to=False
        except subprocess.TimeoutExpired: p.terminate(); out=p.communicate()[0]; to=True
        open(lg,'w').write(out+'\n-- %.1f s, %d threads, exit %d%s\n'%(time.time()-t,j,p.returncode,', time limit' if to else '')); ok=p.returncode==0 and 'error' not in out
        if ok: os.replace(new,ol)
        elif os.path.exists(new): os.remove(new)
        if not quiet or not ok: s.say(X,'ok' if ok else 'TIME LIMIT' if to else 'FAILED','%.0f s'%(time.time()-t))
        return ok,out
    def need(s,X,deps=(),full=False,j=1):
        ok,o=s.lean(X,deps,full,j)
        if not ok: raise SystemExit('%s failed:\n%s'%(X,o[:3000]))
        return o
    def cells(s,only,work=False):
        h=open(s.R+'/hold').read().split() if work and os.path.exists(s.R+'/hold') else []; C=[c for c in s.cfg['cells'] if sel([[c['K'],c['z0'],c['z1']]],only,c['K'])]
        if [c for c in C if c['name'] in h]: s.say('held back (file hold):',*[c['name'] for c in C if c['name'] in h])
        return [c for c in C if c['name'] not in h]
    def nodes(s,cells):
        n=sorted({x for c in cells for x in (c['n0'],c['n1'])},key=lambda x:(x[1],int(x[2:])))
        with cf.ThreadPoolExecutor(min(s.j,6)) as ex: list(ex.map(lambda x:s.need('PkN_'+x),n))
def bads(o): return [tuple(map(int,x)) for x in re.findall(r'BAD (\d+) (\d+) (\d+)',o)]
def pid(R,c,k0):
    """what a part was proved with: its source, the sources of its two nodes, the program. Written next to the olean (.id), so that a part never counts for other data, whatever the file times say"""
    c=pc(c,k0); h=hashlib.sha256(open(R+'/lib.id','rb').read()+(b'' if prog(c)=='1' else open(R+'/lib%s.id'%prog(c),'rb').read()))
    for X in (pm(c,k0),'PkN_'+c['n0'],'PkN_'+c['n1']): h.update(open(R+'/src/%s.lean'%X,'rb').read())
    return h.hexdigest()
def proved(R,c,k0):
    f=R+'/lib/%s'%pm(c,k0); return os.path.exists(f+'.olean') and os.path.exists(f+'.id') and open(f+'.id').read()==pid(R,c,k0)
def checks(r,c,kind=None,n=None):
    """results of probe and hard for a cell, kept with the checksums of its two wave files in RUN/checks.json"""
    f=r.R+'/checks.json'; d=json.load(open(f)) if os.path.exists(f) else {}; sh=[r.cfg['nodes'][c[x]]['sha'] for x in ('n0','n1')]+([] if prog(c)=='1' else ['program '+prog(c)]); e=d.get(c['name'],{})
    if e.get('sha')!=sh: e={'sha':sh}
    if kind: e[kind]=n; d[c['name']]=e; put(f,json.dumps(d))
    return e
def near2(c): return min(abs(c[x]/2**28-2) for x in ('z0','z1'))<.005
def free(e,c):
    """may the proof start? hard roots passed, and the probe too unless the cell is near z = 2; or released with its stretch"""
    return e.get('hard')==0 and (near2(c) or e.get('probe')==0) or bool(e.get('released'))
def release(a):
    """releases the cells of --only if the cells --by (the tightest ones of the stretch) passed the hard roots with their present files; not near z = 2"""
    r=Run(a); B=[c for c in r.cfg['cells'] if c['name'] in (a.by or [])]
    if len(B)<2 or any(checks(r,c).get('hard')!=0 for c in B): raise SystemExit('not released: hard roots of %s'%a.by)
    for c in r.cells(a.only):
        if near2(c): r.say(c['name'],'is near z = 2: needs its own hard roots'); continue
        checks(r,c,'released',' '.join(a.by))
    r.say('released by',*a.by)
def run(a):
    pick=None
    if a.only and '@' in a.only[0]: o,x=a.only[0].split('@'); a.only=[o]; pick=set(map(int,x.split(',')))   # K:lo:hi@0,1,8 : only the parts with these first slices
    r=Run(a); C=r.cells(a.only,True); X=[c['name'] for c in C if not a.force and not free(checks(r,c),c)]
    if X: r.say('left out, not released with these files (--force runs them):',*X); C=[c for c in C if c['name'] not in X]
    r.nodes(C); P=[(c,k0) for c in C for k0 in cuts(c,r.cfg['slices']) if pick is None or k0 in pick]; done=0; bad=[]
    def one(t):
        nonlocal done
        c,k0=t; i0=pid(r.R,c,k0); ok,o=(True,'') if proved(r.R,c,k0) else r.lean(pm(c,k0),j=max(1,thr(r.R,a.j)//a.p),force=True,prog=prog(pc(c,k0)))
        if ok and pid(r.R,c,k0)!=i0: ok,o=False,'the source changed during the run'
        if ok: put(r.R+'/lib/%s.id'%pm(c,k0),i0)
        with r.lk:
            done+=1
            if not ok:
                b=bads(o); bad.append(pm(c,k0)); f=open(r.R+'/failed.txt','a'); f.write('%s %s'%(time.strftime('%F %T'),pm(c,k0))+(': '+' '.join('%d,%d,%d'%x for x in b) if b else ': '+' '.join(o.split())[:300])+'\n'); f.close()
            r.say('%d of %d parts'%(done,len(P)),'%d failed'%len(bad) if bad else '')
        return ok
    with cf.ThreadPoolExecutor(a.p) as ex: list(ex.map(one,P))
    st=r.R+'/../bes/bl.sh'                                   # bosgame: fetch what beelink has proved and write the status table
    if os.path.exists(st): subprocess.run(['timeout','120','bash',st,'pull'],stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
    r.say('done in %.1f min;'%((time.time()-r.t0)/60),'FAILED %s (failed.txt; pbulk.py fails)'%bad if bad else 'all %d parts are proved'%len(P) if not X else '%d parts are proved, %d cells left out'%(len(P),len(X))); sys.exit(1 if bad or X else 0)
def evalmod(r,X,c,body): put(r.R+'/src/%s.lean'%X,'import PkN_%s\nimport PkN_%s\n'%(c['n0'],c['n1'])+pimp(c)+OPT+'open SigmaFifteen.Bes SigmaFifteen.Bes.Pk\n'+body); return r.lean(X,j=thr(r.R,r.j),force=True,quiet=True,prog=prog(c))[1]
def probe(a):
    """number of boxes of each z cell, on every `step`-th row, with a cap for each base cell"""
    r=Run(a); C=r.cells(a.only,True); r.nodes(C)
    for c in C:
        rows='((List.range 44).flatMap fun k => (List.range %d).map fun i => (k, %d * i + (k * 5) %% %d))'%(256//a.step,a.step,a.step); t=time.time()
        o=evalmod(r,'PkP_'+c['name'],c,'#eval do for x in %s %s%s %d %d %s do IO.println s!"R {x.1.1} {x.1.2} {x.2.1} {x.2.2}"\n'%(fn(c,'probe'),spn(c,True),args(c),a.cap,a.big,rows))
        L=[(int(k),int(i),int(b),[(int(u),int(v),w=='true') for u,v,w in re.findall(r'\((\d+), \(?(\d+), (true|false)\)?\)',l)]) for k,i,b,l in re.findall(r'R (\d+) (\d+) (\d+) (.*)',o)]
        tot=sum(x[2] for x in L); F=[(k,i,u,v) for k,i,_,l in L for u,v,w in l if w]; H=[(k,i,u,v) for k,i,_,l in L for u,v,w in l if not w]
        s='%s z %.6f to %.6f: %.3g boxes on 1/%d of the rows, %.2f thread h for the cell; %d base cells fail (cap %d), %d need at least %d boxes'%(c['name'],c['z0']/2**28,c['z1']/2**28,tot,a.step,(time.time()-t)*thr(r.R,r.j)*a.step/3600,len(F),a.cap,len(H),a.big)
        checks(r,c,'probe',len(F) if len(L)==44*(256//a.step) else -1); r.say(s if L else 'no result: '+o[:500]); f=open(r.R+'/probe.txt','a'); f.write(s+'\n'+''.join('  fails %d %d %d boxes %d\n'%x for x in F)+''.join('  big %d %d %d boxes %d\n'%x for x in H)); f.close()
def nodes(a): r=Run(a); r.nodes(r.cells(a.only))
def hard(a):
    """the hard roots of part C (C/hardroots.py): n at random and n next to the singular places, for every cell; failures with position and gap in RUN/hard.txt"""
    r=Run(a); C=r.cells(a.only,True); r.nodes(C); gen=r.R+'/hardroots.py'; bad=0
    cp=dict(l.split() for l in open(r.R+'/caps') if l.strip()) if os.path.exists(r.R+'/caps') else {} # lines NAME CAP: a larger box cap for single cells
    for c in C:
        L=[tuple(map(int,l.split())) for l in subprocess.run([sys.executable,gen,repr(c['z0']/2**28),repr(c['z1']/2**28),'1' if c['K']=='E' else '0',str(a.n),str(a.n),'1'],capture_output=True,text=True,check=True).stdout.splitlines()]; t=time.time()
        o=evalmod(r,'PkQ_'+c['name'],c,'#eval do for s in %s %s%s %d [%s] do IO.println s\n'%(fn(c,'reports'),spn(c,True),args(c),int(cp.get(c['name'],a.cap)),', '.join(map(str,L)))); ok=re.findall(r'^ROOT .* passes, (\d+) boxes',o,re.M); F=[l for l in o.splitlines() if l.startswith('ROOT') and 'passes' not in l]
        s='%s z %.6f to %.6f: %d hard roots, %d pass, %d fail, mean %.0f and at most %d boxes, %.0f s'%(c['name'],c['z0']/2**28,c['z1']/2**28,len(L),len(ok),len(F),sum(map(int,ok))/max(1,len(ok)),max(map(int,ok),default=0),time.time()-t)
        if len(ok)+len(F)!=len(L): s+=' INCOMPLETE '+o[:400]
        checks(r,c,'hard',len(L)-len(ok) if len(L)>=a.n else -1); bad+=len(ok)!=len(L); r.say(s); open(r.R+'/hard.txt','a').write(s+'\n'+''.join('  '+l+'\n' for l in F))
    sys.exit(1 if bad else 0)
def fails(a):
    r=Run(a)
    for c in r.cfg['cells']:
        b=[]
        for k0 in cuts(c,r.cfg['slices']):
            lg=r.R+'/log/%s.log'%pm(c,k0)
            if os.path.exists(lg): b+=bads(open(lg).read())
        if not b: continue
        o=evalmod(r,'PkR_'+c['name'],c,'#eval do for s in %s %s%s %d %s do IO.println s\n'%(fn(c,'reports'),spn(c,True),args(c),a.cap,'['+', '.join(map(str,b[:a.max]))+']'))
        s='%s, z %.6f to %.6f, %d failed base cells\n%s'%(c['name'],c['z0']/2**28,c['z1']/2**28,len(b),o); print(s); open(r.R+'/report.txt','a').write(s+'\n')
def status(a):
    r=Run(a)
    for c in r.cfg['cells']:
        K=cuts(c,r.cfg['slices']); st=''; h=0
        for k0 in K:
            X=pm(c,k0); lg=r.R+'/log/%s.log'%X; t=open(lg).read() if os.path.exists(lg) else ''; m=re.search(r'-- ([\d.]+) s, (\d+) threads',t); h+=float(m[1])*int(m[2])/3600 if m else 0
            st+='+' if proved(r.R,c,k0) else '-' if t else '.'
        print(c['name'],'z %.6f %.6f'%(c['z0']/2**28,c['z1']/2**28),st,'%.2f thread h'%h)
# ---------------------------------------------------------------- joining
def cell(r,c):
    """the theorem of a z cell (module PkC_), in the workspace"""
    R=r.R; K=cuts(c,r.cfg['slices']); w=r.cfg['rows']
    ts=lambda c:('Q.tasks_sound','Q.TaskOK ','Q.node'+c['K'],'BesR') if prog(c)=='1' else ('Q.tasksS_sound','Q.TaskS '+spn(c),'Q.nodeS'+c['K'],'BesS') if not whole(c) else ('Q.tasksC_sound','Q.TaskC '+spn(c),'Q.nodeC%s %s'%(c['K'],sndt(c)),'BesT\nimport Solutions.Sigma15R.'+PROGS[prog(c)]['proof'])
    w=dep(c)[1] or w; n=c['name']; l=lambda k:tl(c,k,last(c,r.cfg['slices'],k),w)
    snd,tk,nd,mo=ts(c); ar=args(c); one=lambda k:'%s ok_%d'%(snd,k)
    if mixed(c):                                               # parts of several programs: BesV
        tk='Q.TaskA '; nd='Q.nodeA'+c['K']; ar=args(c).rsplit(' ',2)[0]; mo='BesV'+''.join('\nimport Solutions.Sigma15R.'+PROGS[p]['proof'] for p in sorted({prog(pc(c,k)) for k in K}) if isinstance(PROGS[p],dict))
        def one(k): q=pc(c,k); return '(%s ok_%d).any%s'%(ts(q)[0],k,' '+sndt(q) if whole(q) else '')
    def ap(K): return '(%s)'%one(K[0]) if len(K)==1 else '((%s).app %s)'%(one(K[0]),ap(K[1:]))
    def ls(K): return l(K[0]) if len(K)==1 else '%s ++ (%s)'%(l(K[0]),ls(K[1:]))
    put(R+'/src/PkC_%s.lean'%n,'import Solutions.Sigma15R.%s\n'%mo+''.join('import %s\n'%pm(c,k) for k in K)+OPT+"""namespace SigmaFifteen.Bes.Pk.%s
theorem parts : %s%s (%s) := %s
theorem cov : Q.covL (%s) = true := by native_decide
/-- **the inequality of the z cell** -/
theorem H : Q.C%s (%s.P0, %s.l) (%s.P0, %s.l) %d %d := %s %s.ndE %s.ndE %s.sym %s.sym %s.pre %s.pre rfl parts cov
end SigmaFifteen.Bes.Pk.%s
"""%(n,tk,ar,ls(K),ap(K),ls(K),c['K'],c['n0'],c['n0'],c['n1'],c['n1'],c['z0'],c['z1'],nd,c['n0'],c['n1'],c['n0'],c['n1'],c['n0'],c['n1'],n)); r.need('PkC_'+n,[pm(c,k) for k in K],True)
def cells(a):
    """the theorems of all z cells that are proved so far"""
    r=Run(a); d=wsdiff(r.R)
    if d: raise SystemExit('the workspace has another program than RUN: %s'%d)
    C=[c for c in r.cells(a.only) if all(proved(r.R,c,k) for k in cuts(c,r.cfg['slices']))]
    for c in C: cell(r,c)
    r.say('%d z cells have their theorem'%len(C))
def join(a):
    r=Run(a); R=r.R; B=os.path.abspath(a.bulk); bc=json.load(open(B+'/cfg.json'))
    miss=[pm(c,k) for c in r.cfg['cells'] for k in cuts(c,r.cfg['slices']) if not proved(R,c,k)]; part0={x['name'] for x in r.cfg['cells'] for k in cuts(x,r.cfg['slices']) if not proved(R,x,k)}
    if miss and not a.partial: raise SystemExit('%d parts are not proved yet: %s ...'%(len(miss),miss[:10]))
    d=wsdiff(R)
    if d: raise SystemExit('the workspace has another program than RUN: %s'%d)
    for L in 'EJ':
        assert [[c['z0'],c['z1']] for c in r.cfg['cells'] if c['K']==L]==[x[:2] for x in bc[L]]==[x[:2] for x in r.cfg.get('work',r.cfg['allow'])[L]],'not all cells in use are in both runs'
    for d in ('lib','src'):                                    # the modules of bulk.py next to ours
        for f in os.listdir(B+'/'+d):
            if re.match(r'Bk(Com|Sb|Dat|B|F|Join)|FarData',f) and f.endswith(('.olean','.lean')): shutil.copy2('%s/%s/%s'%(B,d,f),'%s/%s/%s'%(R,d,f))
    for f in os.listdir(B+'/log'): shutil.copy2(B+'/log/'+f,R+'/log/'+f) if f.startswith(('Bk','FarData')) else None
    with cf.ThreadPoolExecutor(min(a.j,4)) as ex: list(ex.map(lambda c:cell(r,c),[c for c in r.cfg['cells'] if c['name'] not in part0]))
    ix={'E':0,'J':0}; G=[]
    for g in bc['groups']:
        L=g['K']; cs=[c for c in r.cfg['cells'] if c['K']==L][ix[L]:ix[L]+g['cells']]; ix[L]+=g['cells']; ns=[cs[0]['n0']]+[c['n1'] for c in cs]; n=g['name']; assert all(x['n1']==y['n0'] for x,y in zip(cs,cs[1:]))
        if any(c['name'] in part0 for c in cs): r.say('group',n,'waits for',*[c['name'] for c in cs if c['name'] in part0]); continue
        t='trivial'
        for c in reversed(cs): t='⟨⟨rfl, Pk.%s.H⟩, %s⟩'%(c['name'],t)
        put(R+'/src/PkH_%s.lean'%n,'import Solutions.Sigma15R.BesR\nimport BkDat_%s\n'%n+''.join('import PkC_%s\n'%c['name'] for c in cs)+OPT+"""namespace SigmaFifteen.Bes.PkH.%s
open SigmaFifteen.Bes.Bk
def w : List (ℤ × List WD) := [%s]
theorem all : Q.All%s w %s.cl 0 := %s
/-- **the hypothesis of the group %s** -/
theorem hyp : Hyp%s %s.NM %s.Ns %s.p %s.A %s.cl := Q.hyp%s (w := w) (ts := %s.ts) (by native_decide) (by native_decide) all
end SigmaFifteen.Bes.PkH.%s
"""%(n,', '.join('(Pk.%s.P0, Pk.%s.l)'%(x,x) for x in ns),L,n,t,n,L,n,n,n,n,n,L,n,n)); G.append((n,['PkC_'+c['name'] for c in cs]))
    for n,d in G: r.need('PkH_'+n,d+['BkDat_'+n],True)
    if miss: r.say('partial join: %d groups have their hypothesis, %d parts are not proved yet'%(len(G),len(miss))); return
    put(R+'/src/PkAll.lean','import BkJoin\n'+''.join('import PkH_%s\n'%n for n,_ in G)+OPT+"""/-- **the far bounds**, all cells -/
theorem SigmaFifteen.Bes.Pk.bounds : SigmaFifteen.FarR.FarBounds 452854 473170 493487 50463 SigmaFifteen.Bes.Bk.cE SigmaFifteen.Bes.Bk.cJ := SigmaFifteen.Bes.Bk.bounds %s
#print axioms SigmaFifteen.Bes.Pk.bounds
"""%' '.join('SigmaFifteen.Bes.PkH.%s.hyp'%n for n,_ in G)); o=r.need('PkAll',['PkH_'+n for n,_ in G]+['BkJoin'],True)
    ax=set(re.findall(r"[\w.']+",o.split('axioms:')[1].split(']')[0])) if 'axioms:' in o else {o}
    r.say('axioms',sorted(x for x in ax if 'native_decide' not in x),'and',sum('native_decide' in x for x in ax),'native_decide equations')
    if os.path.exists(R+'/src/FarData.lean'):
        put(R+'/src/FarB.lean',"""import FarData
import PkAll
import Solutions.Sigma15R.BesU
set_option autoImplicit false
set_option maxRecDepth 100000
namespace SigmaFifteen.FarR.Data
/-- the cells in use cover those of the certificate, with values at most theirs -/
theorem covE : covC SigmaFifteen.Bes.Bk.cE farE = true := by decide +kernel
theorem covJ : covC SigmaFifteen.Bes.Bk.cJ farJ = true := by decide +kernel
/-- **the bounds of the far field** -/
theorem bounds : FarBounds farC.t1 farC.t2 farC.t3 farC.B farC.E farC.J := SigmaFifteen.Bes.Pk.bounds.cover covE covJ
end SigmaFifteen.FarR.Data
"""); r.need('FarData',[],True); r.need('FarB',['FarData','PkAll'],True)
A=argparse.ArgumentParser(description=__doc__,formatter_class=argparse.RawDescriptionHelpFormatter); S=A.add_subparsers(dest='cmd',required=True)
x=S.add_parser('init'); x.add_argument('run'); x.add_argument('--allow',required=True); x.add_argument('--series',required=True); x.add_argument('--only',action='append'); x.add_argument('--cells',help='the z cells in use (data/zcells.json); default: those of allow.json'); x.add_argument('--slices',type=int,default=22,help='slices per part'); x.add_argument('--prog',default='1',help='program for these cells (PROGS)'); x.add_argument('--relib',action='store_true',help='take the present program; all compiled parts are lost'); x.add_argument('--replace',action='store_true',help='allow other series files for nodes that are there'); x.add_argument('--rows',type=int,default=8,help='rows per task (divides 256)')
for c in ('run','release','cells','nodes','probe','hard','fails','status','join'):
    x=S.add_parser(c); x.add_argument('run')
    if c=='join': x.add_argument('bulk'); x.add_argument('--partial',action='store_true',help='only the cells and groups that are complete')
    x.add_argument('-j',type=int,default=4,help='threads in all'); x.add_argument('--only',action='append'); x.add_argument('--ws',default=WS); x.add_argument('--limit',type=float,default=600,help='minutes for one part')
    x.add_argument('-p',type=int,default=1,help='parts at the same time'); x.add_argument('--cap',type=int,default=200000); x.add_argument('--big',type=int,default=1000); x.add_argument('--step',type=int,default=8); x.add_argument('--max',type=int,default=60); x.add_argument('-n',type=int,default=1000); x.add_argument('--force',action='store_true'); x.add_argument('--by',action='append')
if __name__=='__main__': a=A.parse_args(); globals()[a.cmd](a)
