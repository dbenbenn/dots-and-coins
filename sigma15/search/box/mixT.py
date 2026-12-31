"""mixT.py R A.pt OUT.pt : A (with losses) below distance R, T40 (exact, no losses) beyond: tests the core alone"""
import torch,numpy as np,sys
R=float(sys.argv[1]); a,b=[torch.load(f,weights_only=False) for f in (sys.argv[2],'T40.pt')]; NS=a['NS']; ZE=a['ZE']; lo=ZE[:-1]//32; hi=(ZE[1:]-1)//32; Zb=torch.stack([b['Z'][...,l:h+1].max(-1).values for l,h in zip(lo,hi)],-1)
f=NS>=R; Q=a['Q'].clone(); Q[f]=b['Q'][f]; Q[:,f]=b['Q'][:,f]; far=np.r_[NS[1:]>=R,True]; Z=a['Z'].clone(); Z[far]=Zb[far]; Z[:,far]=Zb[:,far]; e=np.where(far)[0][0]; Z[e]+=a['Z'][e].clamp(min=0)+1; Z[:,e]+=a['Z'][:,e].clamp(min=0)+1; torch.save({'Q':Q,'Z':Z,'NS':NS,'q':a['q'],'ZE':ZE},sys.argv[3]); print('first far cell',NS[e],NS[e+1])
