"""lanes.py : for every set the smallest and largest nodal value of the table and the place of its lanes in [0, 2^46) (StoG tabP, corners): .25 + T 2^(30 + k) / (60000 ku); below 0 the lane is cut to 0 (every rectangle refused), raises come on top"""
import sys,torch,numpy as np; sys.path[:0]=['lean/native/store']; import rule
d=torch.load('box/tab/g3/T.pt',weights_only=False,mmap=True); TT=d['TT']; NS=np.asarray(d['NS'],float); lev=np.load('box/tab/g3/lev.npy'); n=len(NS); mx=np.full((n,n),-1e9); mn=np.full((n,n),1e9)
for i in range(n): a=TT[i,:i+1].numpy(); mx[i,:i+1]=a.max(-1); mn[i,:i+1]=a.min(-1)
mx=np.maximum(mx,mx.T); mn=np.minimum(mn,mn.T); M={}
for i in range(n-1):
    for j in range(i+1):
        k=rule.choose(NS[i],NS[j],int(lev[i,j]),i,j)[0]; v=M.setdefault(k,[-9e9,9e9]); v[0]=max(v[0],mx[i:i+2,j:j+2].max()); v[1]=min(v[1],mn[i:i+2,j:j+2].min())
for k,(a,b) in sorted(M.items()): s=rule.SETS[k]; S=2**(30+s['k'])/(60000*s['ku']); print('%s T %.1f .. %.1f lanes %.3f .. %.3f'%(k,b,a,.25+b*S,.25+a*S),'***' if .25+b*S<.05 or .25+a*S>.9 else '')
