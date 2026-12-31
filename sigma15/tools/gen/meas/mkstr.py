import sys,json
S='/home/claude/claude/disk42-search/fifteen/lean/native/store'; sys.path.insert(0,S); sys.argv=['drive.py','none','/tmp/sigma15-native/gen/plan']; exec(compile(open(S+'/drive.py').read().replace('__file__',repr(S+'/drive.py')),'d','exec'))
R=runpy.run_path(S+'/rule.py'); q=Pl(R); full=plan(); F=[]
W={}
for f in full['files']:
    for c,e in f['cells']:
        if e<0<=c: W[c]=(f['set'],f['h'],f['hy'])
T={'5':[70,120,71,140,142,223,385,547],'a':[67,69,70,71,118,120,79,139,140,142,223]}          # strips by the cell of r
for z,L in T.items():
    B={}
    for c in L:
        if c in W: k=W[c]; B.setdefault((k[0],k[1],k[2].split('~')[0]+'~'+z),[]).append((c,-1))
    for k,C in B.items(): h=q.cost(k,C); F.append(dict(name='t%s_%s'%(k[0],z),set=k[0],h=k[1],hy=k[2],cells=[list(c) for c in C],parts=[],keep='y',ch=R['chunk'](k[0],'y'),block=list(range(len(C))),hours=float(h[0]),gb=float(h[1]))); print(F[-1]['name'],C,'%.3f h'%h[0])
Z='/tmp/sigma15-native/gen/zr'; F_='/tmp/sigma15-native/fin/'
for x in ('c','lib','log','row','so','src'): os.makedirs(Z+'/'+x,exist_ok=True)
for x in ('ix.bin','meta.json','rz.bin','tv.bin','libsto.so'):
    if not os.path.lexists(Z+'/'+x): os.symlink(os.path.realpath(F_+x),Z+'/'+x)
import glob
for x in glob.glob(F_+'lib/*.olean')+glob.glob(F_+'so/*.so')+glob.glob(F_+'src/*.lean'):
    y=x.replace(F_,Z+'/'); os.path.exists(y) or os.link(x,y)
json.dump(dict(full,files=F),open(Z+'/plan.json','w'))
