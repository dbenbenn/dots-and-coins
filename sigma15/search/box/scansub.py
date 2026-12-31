"""loss of part C for small distances against the number of sub-bands per level and the relative step"""
import sys; sys.path.insert(0,'box'); src=open('box/loss2f.py').read().replace('h=np.minimum(rho*R0,hmax)','h=np.where(R0<.3,np.maximum(RL*R0,2e-4),np.minimum(.0054*R0,.016))'); assert 'RL' in src; exec(src); R0=np.array([.002,.005,.01,.02,.05,.1,.2,.3,.6,1,2.02,3.46,5,8]); nr=len(R0); print('distances',R0)
for ns,RL,nu in ((1,.02,16),(2,.02,16),(4,.02,16),(8,.02,16),(4,.05,16),(8,.05,16),(4,.05,8)):
    o=run(nu,1024,ns,0,0,4); s=o.sum(0); print('bands x%d step %.2f r, bins %d: equal'%(ns,RL,nu),np.diag(s).round(2),'| .002 with',s[0].round(2),'| .02 with',s[3].round(2),'| .1 with',s[5].round(2),'| parts at .01',o[:,2,2].round(2),flush=True)
