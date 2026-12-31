# cmpt.py : wall x threads of the sample files against the new time formula
import sys,json,re
S='/home/claude/claude/disk42-search/fifteen/lean/native/store'; sys.path.insert(0,S); sys.argv=['drive.py','none','/tmp/sigma15-native/gen/plan']; exec(compile(open(S+'/drive.py').read().replace('__file__',repr(S+'/drive.py')),'d','exec'))
R=runpy.run_path(S+'/rule.py'); q=Pl(R); p=plan(); G='/tmp/sigma15-native/gen/'; H=R['hours']; A=[]
tt=lambda T:[(q.Y[z[0]] if z[0]>=0 else 0.,n) for z,n in T.items()]
for w,fn in (('bee','smpb.log'),('bos','smpc.log')):
    F={f['name']:f for f in json.load(open(G+'bx/plan.json'))['files']}
    for l in open(G+fn):
        m=re.match(r'(\w+) (\d+) s .* (\d+) threads\) ok',l)
        if not m: continue
        f=F[m[1]]; X,Z,n=q.sides((f['set'],f['h'],f['hy']),f['cells'],f['parts']); k=f['set']; u=n*R['use'](k,'y')*3600; a=[H(k,tt(X),[],0)*3600,H(k,[],tt(Z),0)*3600,H(k,[],[],n)*3600]; t=int(m[2])*8
        print('%-9s %s %6d s, new plan %6.0f = X %5.0f Y %5.0f products %5.0f transforms %5.0f  ratio %.2f (old %.2f) | x %d y %d q %d rect %d'%(m[1],w,t,sum(a)+u,*a,u,t/(sum(a)+u),t/f['hours']/3600,sum(X.values()),sum(Z.values()),n,len(f['cells']))); A.append((t,a[0]+a[1],a[2]+u,w))
x=np.array([[b,c,1] for _,b,c,w in A]); y=np.array([a[0] for a in A]); print(np.linalg.lstsq(x/y[:,None],np.ones(len(y)),rcond=None)[0],'sum ratio',y.sum()/x[:,:2].sum())
