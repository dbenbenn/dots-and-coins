"""loss of part C for small distances: rotation measured from the direction (kappa 1) or not (0); absolute steps"""
import sys; sys.path.insert(0,'box'); src=open('box/loss2f.py').read().replace('h=np.minimum(rho*R0,hmax)','h=np.full(len(R0),HF)').replace('D_.digits(','DK.digitsk(').replace('K,P(buf))','K,ctypes.c_double(KAP),P(buf))'); assert 'KAP' in src and 'HF' in src; exec(src); DK=ctypes.CDLL('./box/digk.so'); R0=np.array([.002,.01,.05,.15,.3,.6,1,1.3,1.42,1.7,2.5,4.5,7]); nr=len(R0)
for KAP in (0.,1.):
    for na,HF in ((1024,.016),(1024,.008),(2048,.008)):
        o=run(16,na,1,0,0,6); s=o.sum(0); print('kappa %d cells %d step %.3f: equal'%(KAP,na,HF),np.diag(s).round(2)); print('      with .01:',s[1].round(2)); print('      with 1.0:',s[6].round(2))
