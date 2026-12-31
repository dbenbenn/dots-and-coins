"""who.py CERT.pt SPOTS.npz TNEW.pt TOLD.pt FINAL.npz [T .06]: which of Lean's rows push the certificate up: at the mined spots (weights exp(Phi/T)) the raise of each corner in TNEW and TOLD, summed by set and by cell of distances"""
import sys,os,numpy as np,torch,collections; A=sys.argv; torch.set_num_threads(6); os.environ['NODES']='old'; os.environ.setdefault('SLOSS','.5'); os.environ.setdefault('FARX','0'); tau=float(A[6]) if len(A)>6 else .06
def load(T): sys.argv=['x',T,A[1],'0','x']; q={}; exec(open('box/train2.py').read().split("if __name__=='__main__'")[0],q); return q
R=torch.cat([torch.tensor(np.load(f)['C']) for f in A[2].split(',')]); O=[]
for T in A[3:5]:
    q=load(T); r=R.clamp(min=float(q['NS'][0]),max=float(q['NS'][-1])-1e-6); NT=q['NT']; i=(torch.searchsorted(NT,r.contiguous(),right=True)-1).clamp(0,q['BS']-2); a=((r-NT[i])/(NT[i+1]-NT[i])).float(); z=[]; ang=[]
    for x,y,u in q['corners'](R): k=(torch.acos(u)/np.pi*q['NTH']).long().clamp(0,q['NTH']-1); z.append(q['rz'](i[:,x],i[:,y],a[:,x],a[:,y],q['zix'][k])); ang.append(k); 
    with torch.no_grad(): phi=q['ker'](R)+q['lin'](R)
    O.append((torch.stack(z,1),phi)); ix=i; C=[(x,y) for x,y,u in q['corners'](R)]; NS=np.asarray(q['NS']); del q
v=O[0][1].numpy(); w=np.exp((v-v.max())/tau); w[v<-.35]=0; dz=(O[0][0]-O[1][0]).numpy(); print(len(v),'spots, Phi new: max %.3f, above -.1: %d, -.2: %d; Phi with old raises, same spots: weighted mean %.3f against %.3f'%(v.max(),(v>-.1).sum(),(v>-.2).sum(),(w*O[1][1].numpy()).sum()/w.sum(),(w*v).sum()/w.sum()))
D=np.load(A[5]); st={(int(a),int(b)):s for (a,b),s in zip(D['ij'],D['set'])}; S=collections.defaultdict(lambda:[0,0.,0.]); cell=collections.defaultdict(lambda:[0,0.,0])
for c,(x,y) in enumerate(C):
    I=torch.maximum(ix[:,x],ix[:,y]).numpy(); J=torch.minimum(ix[:,x],ix[:,y]).numpy()
    for n in np.nonzero(w>1e-3)[0]:
        k=(int(I[n]),int(J[n])); s=S[st.get(k,'-')]; s[0]+=1; s[1]+=w[n]; s[2]+=w[n]*dz[n,c]; e=cell[k]; e[0]+=1; e[1]+=w[n]*dz[n,c]; e[2]=max(e[2],dz[n,c])
W=w.sum(); print('set: corners, share of the weight, contribution to Phi (new minus old)'); [print('  %-5s %6d %.3f %+.4f'%(s,x[0],x[1]/W,x[2]/W)) for s,x in sorted(S.items(),key=lambda t:-t[1][2])]
print('cells with the largest contribution'); [print('  %s %-4s r %.5f..%.5f s %.5f..%.5f n %d contribution %+.4f largest %+.2f'%(k,st.get(k,'-'),NS[k[0]],NS[k[0]+1],NS[k[1]],NS[k[1]+1],e[0],e[1]/W,e[2])) for k,e in sorted(cell.items(),key=lambda t:-t[1][1])[:25]]
