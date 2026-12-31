"""loss of part C with direction bins that shrink towards 0 degrees (touching copies): edges = uniform bins, the first one halved G times"""
import sys; sys.path.insert(0,'box'); src=open('box/loss2f.py').read().replace('h=np.minimum(rho*R0,hmax)','h=np.full(len(R0),HF)').replace('for b in range(nu):','for b in range(len(ED)-1):').replace('u0,u1=[np.pi/6*(b+e)/nu for e in (0,1)]','u0,u1=ED[b],ED[b+1]').replace('*1e4/nu','*1e4*(u1-u0)*6/np.pi'); assert src.count('ED')==3 and '(u1-u0)' in src and 'HF' in src,src.count('ED'); exec(src); R0=np.array([.002,.01,.05,.15,.3,.6,1,1.42,1.7,2.02,2.5,3.46,4.02,5,7,8.5]); nr=len(R0)
def edges(nu,G,G2=0): w=np.pi/6/nu; e=np.r_[0,[w*2.**-k for k in range(G,0,-1)],w*np.arange(1,nu)]; f=np.pi/6-np.r_[[w*2.**-k for k in range(1,G2+1)],0]; return np.r_[e,f] if G2 else np.r_[e,np.pi/6]
print('distances',R0)
for nu,G,G2,HF in ((16,0,0,.008),(16,4,0,.008),(16,8,0,.008),(12,8,0,.008),(16,8,3,.008),(16,8,0,.016),(24,8,0,.016)):
    ED=edges(nu,G,G2); o=run(nu,1024,1,0,0,6); s=o.sum(0); print('%d bins (%d+%d+%d) step %.3f: equal'%(len(ED)-1,nu,G,G2,HF),np.diag(s).round(2)); print('      with .01:',s[1].round(2),'| with 2.02',s[9].round(2))
