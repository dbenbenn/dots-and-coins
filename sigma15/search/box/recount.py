"""recount.py samples... : cost of part C with the real number of products (costsum.py assumed 18 per bin with 20-bit digits).
Per direction bin only bands inside the hexagon count. Strings with a common factor are added first: for a coefficient matrix k (D, N): main x_i (sum_j k_ij y_j): 1 product per i;
losses per i: (dl+va) gr', gr (dl'+va'), rs up', up rs', w w': 5 per i. i in {D, N} in bands 1-3, {N} above. Main part: 1 or 4 corners (not shared with neighbors). Slots: 28 bits (8-bit digits, 4096 cells)."""
import sys,numpy as np; exec(open('box/costsum.py').read().split("T=V=N=P=0")[0])
act={}
def prods(nu,corners):
    if (nu,corners) not in act:
        z=0
        for b in range(nu):
            hx=1/np.cos(np.pi/6*(b+1)/nu)**2; nb=int(np.clip(np.ceil((hx-1)*36-1e-9),0,12)); z+=(5+corners)*(2*min(nb,3)+max(nb-3,0))
        act[nu,corners]=z
    return act[nu,corners]
for cn in (1,4):
    T=V=P=0
    for (i,j),v in sorted(D.items()):
        A=(E[i+1]-E[i])*(E[j+1]-E[j])*(.5 if i==j else 1); t=np.array([A/(p[0]**2*h0(r)*h0(s))*prods(int(p[2]),cn)*np.array([1,p[1]/2048*28/20*1e-4/3600]) for r,s,p in v if p]); P+=t[:,0].mean(); T+=t[:,1].mean(); V+=t[:,1].var()/(len(t)-1)
    print('main part at %d corner(s): %.2g products, %.0f +- %.0f CPU hours; products per bin (8 bins): %.0f'%(cn,P,T,V**.5,prods(8,cn)/8))
