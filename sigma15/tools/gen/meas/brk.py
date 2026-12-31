# brk.py [planfile] : per set: thread hours of strings and products of the plan, share computed more than once
import sys,json
S='/home/claude/claude/disk42-search/fifteen/lean/native/store'; sys.path.insert(0,S); A=sys.argv[1:]; sys.argv=['drive.py','none',A[0] if A else '/tmp/sigma15-native/gen/plan']; exec(compile(open(S+'/drive.py').read().replace('__file__',repr(S+'/drive.py')),'d','exec'))
R=runpy.run_path(S+'/rule.py'); q=Pl(R); p=plan(); H=R['hours']; T={}
tt=lambda T:[(q.Y[z[0]] if z[0]>=0 else 0.,n) for z,n in T.items()]
for f in p['files']:
    k=(f['set'],f['h'],f['hy']) ; X,Z,n=q.sides(k,[tuple(c) for c in f['cells']],f['parts']); r=T.setdefault(f['set'],[0,0,0,{}, {},0]); r[0]+=H(k[0],tt(X),[],0); r[1]+=H(k[0],[],tt(Z),0); r[2]+=H(k[0],[],[],n); r[3].update({(a,str(k[1])):b for a,b in X.items()}); r[4].update({(a,str(k[2])):b for a,b in Z.items()}); r[5]+=n
s=[0]*4
for a,r in sorted(T.items(),key=lambda x:-sum(x[1][:3])):
    ux=H(a,[(q.Y[z[0][0]] if z[0][0]>=0 else 0.,n) for z,n in r[3].items()],[],0); uy=H(a,[],[(q.Y[z[0][0]] if z[0][0]>=0 else 0.,n) for z,n in r[4].items()],0); u=R['LAD'][R['INFO'][a][0]][R['INFO'][a][1]]
    print('%-5s total %6.1f | X strings %6.1f (once %5.1f) Y %6.1f (once %5.1f) products %6.1f | cells X %d Y %d, pairs %.2e | n %d'%(a,sum(r[:3]),r[0],ux,r[1],uy,r[2],sum(r[3].values()),sum(r[4].values()),r[5],u[1])); s=[s[0]+r[0]+r[1],s[1]+ux+uy,s[2]+r[2],0]
print('strings %.0f, once %.0f, products %.0f'%tuple(s[:3]))
