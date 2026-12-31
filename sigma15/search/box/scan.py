import sys; sys.path.insert(0,'box'); exec(open('box/loss2f.py').read()); from concurrent.futures import ThreadPoolExecutor
def cnt(rho,hm,a=.3,b=9.):   # number of grid distances between .3 and 9
    c=hm/rho; return int((np.log(max(min(c,b),a)/a)/rho)+max(0,(b-max(c,a))/hm))
print('bins  cells step(r<=) distances pairs | tile dist left | per pair median, 90%, max | bits per product cost ~ pairs*bins*cells')
for nu,na in ((32,2048),(16,1024),(32,1024),(16,512)):
    for rho,hm in ((.0054,.016),(.0107,.032),(.0214,.064),(.043,.128)):
        o=run(nu,na,1,rho,hm,6); s=o.sum(0); u=s[np.tril_indices(nr)]; n=cnt(rho,hm); print('%3d %5d  %.3f  %5d %8d | %.3f %.3f %.3f | %.3f %.3f %.2f | %.2e'%(nu,na,hm,n,n*n/2,*np.median(o,(1,2)),np.median(u),np.quantile(u,.9),u.max(),n*n/2*nu*na),flush=True)
