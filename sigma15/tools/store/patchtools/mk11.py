"""mk11.py PART : round 11, cells of the final list by hand-chosen set and steps -> OUT plan"""
import sys,json
exec(open('/tmp/sigma15-native/cost1.py').read().split("for f in p['files']")[0])
L=[(x[0],x[1],x[5]) for x in json.load(open(__import__('os').environ.get('LIST','box/tab/g34/list.json')))]; lev={}
import glob
for f in p['files']+[f for k in glob.glob('/tmp/sigma15-native/finP*[0-9]/plan.json') for f in json.load(open(k))['files']]:
    for c in f['cells']: lev[tuple(c)]=max(lev.get(tuple(c),0),int(f.get('patch') or 0))
def mk(name,s,h,hy,cells):
    o=[]
    for l in sorted({lev[c]+1 for c in cells}):
        A=sorted(c for c in cells if lev[c]+1==l); x=cost(s,h,hy,A); o.append(dict(name=name+('' if l==1 else '_l%d'%l),set=s,cells=A,h=h,hy=hy,keep='y' if x['kepty']<=x['keptx'] else 'x',ch=R.chunk(s,'x'),hours=float(x['hours']+x['usex']),gb=float(min(x['keptx'],x['kepty'])),patch=l,parts=None)); print(o[-1]['name'],s,h,hy,'level',l,len(A),round(o[-1]['hours'],2),'h',o[-1]['gb'],'GB',A[:5])
    return o
def of(*s): return [(a,b) for a,b,t in L if t in s]
def save(files,out): files.sort(key=lambda f:f['hours']); json.dump({**p,'files':files},open(out,'w')); print(out,round(sum(f['hours'] for f in files),1),'h')
def mkdir(n):
    import os; D='/tmp/sigma15-native/'+n; os.makedirs(D+'/log',exist_ok=True)
    for x in ('c','ix.bin','lib','libsto.so','meta.json','row','rz.bin','so','src','tv.bin'):
        if not os.path.exists(D+'/'+x): os.symlink('/tmp/sigma15-native/fin/'+x,D+'/'+x)
    return D+'/plan.json'
