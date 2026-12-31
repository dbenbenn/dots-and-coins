"""plansplit.py PLAN.json STATE : the thread hours of a plan of lean/native/store/drive.py by class and level, split into strings and products, and what strings would cost if each (setting, cell) were computed only once (own reading of rule.py; read only)"""
import sys,json,collections; import numpy as np; sys.path[:0]=['lean/native/store']; import rule as U, mkpair as P
plan=json.load(open(sys.argv[1])); P.TANG[:]=plan.get('tang') or U.TANG; NS=np.load(sys.argv[2]+'/NS.npy'); SM=np.load(sys.argv[2]+'/sp.npy'); S=collections.defaultdict(lambda:np.zeros(6)); seen={}; m={}
def nc(c,s,h):
    k=(c,s,json.dumps(h))
    if k not in m: m[k]=[len(P.ends(NS[0]-P.S1,h))-1] if c<0 else [len(P.ends((NS[c+1]-NS[c])/s,h,NS[c]+a*(NS[c+1]-NS[c])/s))-1 for a in range(s)]
    return m[k]
def split(name,X,Y,q): z=np.zeros((0,)); return U.hours(name,X,[],0),U.hours(name,[],Y,0),U.hours(name,[],[],q)-U.hours(name,[],[],0)
for f in plan['files']:
    L=f['cells']; X={}; Y={}; q=0; n=f['set']
    for c,e in L:
        s=max(int(SM[max(c,0),max(e,0)]),1); x=nc(c,s if c>=0 else 1,f['h']); y=nc(e,s if e>=0 else 1,f['hy']); X[c,s]=sum(x); Y[e,s]=sum(y); q+=sum(x[a]*sum(y[:a+1]) for a in range(s)) if c==e>=0 else sum(x)*sum(y)
    d=lambda c:NS[c] if c>=0 else 0.; hx,hy,p=split(n,[(d(c),k) for (c,_),k in X.items()],[(d(c),k) for (c,_),k in Y.items()],q); a=S[n]; a[0]+=1; a[1]+=len(L); a[2]+=hx+hy; a[3]+=p; a[4]+=f['hours']
    for role,D in (('x',X),('y',Y)):
        for (c,s),k in D.items():
            w=(n,role,c,s,json.dumps(f['h' if role=='x' else 'hy']))
            if w not in seen: seen[w]=1; a[5]+=split(n,[(d(c),k)] if role=='x' else [],[(d(c),k)] if role=='y' else [],0)[0 if role=='x' else 1]
print('%-6s %6s %8s %9s %9s %9s %9s'%('set','files','T cells','strings','products','plan','str once'))
for n in sorted(S,key=lambda n:-S[n][4]): print('%-6s %6d %8d %9.1f %9.1f %9.1f %9.1f'%(n,*S[n]))
print('%-6s %6d %8d %9.1f %9.1f %9.1f %9.1f'%('all',*sum(S.values())))
