"""loss of part C for far partners (beyond 14) against the step HF of their distances and the number of rotation cells"""
import sys; sys.path.insert(0,'box'); src=open('box/loss2f.py').read().replace('h=np.minimum(rho*R0,hmax)','h=np.where(R0<9,np.minimum(rho*R0,hmax),HF)'); assert 'HF' in src; exec(src); near=[.5,1.5,2.5,4.5,7]; far=[11.3,15.2,20.7,29.4,43.9]; R0=np.array(near+far); nr=len(R0)
for nu,na,HF in ((16,1024,.3),(16,1024,.1),(16,2048,.1),(16,2048,.05),(16,4096,.1),(16,4096,.05),(32,4096,.05)):
    o=run(nu,na,1,.0054,.016,6); print('bins %d cells %d far step %.2f'%(nu,na,HF)); 
    for nm,x in (('tile',o[0]),('dist',o[1]),('left',o[2]),('sum',o.sum(0))): print('   %s far-near'%nm,x[5:,:5].mean(1).round(2),'far-equal',np.diag(x)[5:].round(2),'far-far %.2f'%np.mean([x[5+i,5+j] for i in range(5) for j in range(i)]))
