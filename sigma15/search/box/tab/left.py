"""left.py T.pt CERT.pt BB.hard.npz OUT.bin(export3) : what is left at the boxes the branch and bound did not settle: Phi, the point value of bbt, and the difference (looseness)"""
import sys,os; a_=sys.argv; sys.path.insert(0,'box'); sys.argv=['x',a_[1],a_[2],'0','x']; os.environ['NODES']='old'; os.environ['SLOSS']='.5'; exec(open('box/train2.py').read().split("NP=int(")[0]); import subprocess
L=(L*mask[:,:,None]).detach(); C=np.load(a_[3])['C']; C=-np.sort(-C,1); C=C[C[:,2]>.1]; ph=lambda C:(ker(torch.tensor(C))+lin(torch.tensor(C))).numpy(); v=ph(C)
o=np.array(subprocess.run(['box/tab/bbt',a_[4],'0','1','4','8','t'],input='\n'.join(' '.join('%.13f %.13f'%(x-1e-11,x+1e-11) for x in p) for p in C),capture_output=True,text=True).stdout.split(),float); T_=float(os.environ.get('TG','-.3'))
print(len(C),'triangles; Phi 5/50/95 %%: %s; point value above target: %d; Phi above target: %d'%(np.percentile(v,[5,50,95]).round(2),(o>T_).sum(),(v>T_).sum())); G={}
for c,x,y in zip(C,v,o): G.setdefault(tuple(c.round(1)),[]).append((x,y,*c))
g=sorted(G.items(),key=lambda t:-max(z[0] for z in t[1])); print(len(g),'places'); 
for k,z in g[:14]: z=max(z); print(len(G[k]),'Phi %.3f point %.3f'%z[:2],np.round(z[2:],5))
