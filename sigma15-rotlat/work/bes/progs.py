# progs.py : programs 8 and 9 for the parts near z = 2 that are neither proved nor running (SKIP: parts of a cell run that is active, it read progs.json at its start)
import sys,json,os,subprocess,re; sys.dont_write_bytecode=True; sys.path.insert(0,'pairs'); import pbulk as p
R=os.path.abspath('pairs'); C={c['name']:c for c in json.load(open(R+'/cfg.json'))['cells']}; SKIP=set(sys.argv[1:])
run=set(re.findall(r'PkB_(\w+_\d+)\.lean',subprocess.run(['ps','-eo','args'],capture_output=True,text=True).stdout+subprocess.run(['ssh','beelink','ps -eo args'],capture_output=True,text=True,check=True).stdout)); G=json.load(open(R+'/progs.json')); o=[]
for n,q in {'Jz536865543_139587':'8',**{x:'9' for x in 'J79 J80 J81 J85'.split()}}.items():
    c=C[n]
    for k in p.cuts(c,22):
        if p.proved(R,c,k) or '%s_%d'%(n,k) in run|SKIP: continue
        G.setdefault(n,{})[str(k)]=q; p.PARTS=G; p.put(R+'/src/%s.lean'%p.pm(c,k),p.part(c,k,p.last(c,22,k),p.dep(c)[1] or 8)); o.append('%s_%d:%s'%(n,k,q))
p.put(R+'/progs.json',json.dumps(G)); print(*o); print('proved parts still',sum(p.proved(R,c,k) for c in C.values() for k in p.cuts(c,22)))
