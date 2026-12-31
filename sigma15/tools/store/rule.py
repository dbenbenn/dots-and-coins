"""rule.py : settings of drive.py (SETS, choose, hours) by class and level of the ladder of box/tab/grid.py; also read by native/pairs/cost2.py.
A set is a class with a level, e.g. CB2. GRIDS: the bins of each grid module, nu ns SR UH EY of native/gen/genbins.py (FINE = 64).
MEAS: levels at which Lean's bound was compared with the tables (native/gen/NOTES.md); at the others the options are taken over from the measured ones of the class."""
import os,sys; _T=os.path.abspath(os.path.dirname(os.path.abspath(__file__))+'/../../../box/tab'); sys.path[:0]=[_T]
import numpy as np
from grid import LAD,cls,h0
from kcost import nst
FINE=64; GRIDS={f'G{nu}_{ns}':(nu,ns,sr,uh,ey) for nu,ns,sr,uh,ey in ((8,1,2,4,3e-6),(16,1,2,2,3e-6),(32,2,1,2,3e-6),(32,4,1,2,3e-6),(32,1,1,2,3e-6),(16,2,2,2,3e-6),(64,3,1,1,3e-6),(64,6,1,1,3e-6),(64,12,1,1,3e-7),(128,12,1,1,3e-7))}
MEAS={('DE',0),('DE',2),('DD',1),('DD',2),('DC',0),('DC',1),('CA',0),('CA',2),('CB',1),('CC',0),('BB',4),('BA',3),('AA',3),('A0',2),('A0',3)}
A0W=5e-5          # width of the cells of both distances in A0 (2.5e-5 below .004)
def parts(c,l,f,ro):          # k, the parts of a cell of step factor f; role 0: X
    if c=='A0': return 1
    if c=='AA': return 4          # the peak at angle 0 for r near s is quadratic in the width of a part (6.2 with 1 part, 1.2 with 4)
    if c in('BB','BA'): return 4 if f>=.5 and (c=='BB' or ro==0) else 2 if c=='BB' or ro==0 or f>=.5 else 1          # with 2 parts at f = .5 dl is .1 between 2 and 2.4
    if c in('DE','DD'): return 4          # cells twice as wide as in the ladder (steps), with 4 parts: mean loss .07 to .1 higher, still below the tables (DE2 -.07, worst mean 0)
    if c=='CA' and l<2: return 8 if ro==0 else 1
    return {2:8,1:8 if c in('CB','CA') else 4,.5:4 if c!='DC' else 2,.25:2,.125:2}[f]
def hotk(k,f): return max(2*k,8 if f>=.25 else 4)          # parts of the cells next to a touching distance
def opt(c,l): return dict(K=2 if c=='DE' else 4,dm=16 if c=='A0' else 10,tol=100 if c=='A0' else 300 if c in('AA','BA','BB') else 1000)
def steps(c,l): u=LAD[c][l]; g=lambda f:min(1,2*f) if c in('DE','DD') else f; return g(u[0]),g(u[9] if len(u)>9 else u[0])          # step factors of X and Y
# cheaper settings than the ladder's, by class and level (measured: native/gen/cost-table.md): n angles, nu, ns grid, K tiles for an angle, f, h step factors, kx, ky parts
OV={'DE2':dict(n=2048,K=4),'DC2':dict(h=.5,kx=2,ky=4),'CB2':dict(ns=1),'CA2':dict(kx=4),'BB1':dict(ns=1),'BB3':dict(n=1024),'BB4':dict(ns=2),'BA3':dict(ns=2,n=1024),'AA3':dict(ns=3)}
def par(c,l):
    u=LAD[c][l]; f,h=steps(c,l); S=opt(c,l); p=dict(n=u[1],nu=u[2],ns=u[3],mo=u[6],f=f,h=h,kx=parts(c,l,f,0),ky=parts(c,l,h,1),**S); p.update(OV.get(c+str(l),{})); return p
def width(c,f,r): return A0W if c=='A0' else f*h0(r)
# T cells next to a distance where a disc begins to touch: cells halved towards it (mkpair.ends, h = '...t'), strings with 8 parts (4 at f = .125), 14 halvings, tolerance 200. Sets with x: the first distance is such a cell, y: the second, z: both
TANG=[(2.,1e-4,4e-4),(12**.5,1.5e-3,1.5e-3)]; HOT=((1.985,2.0059),(3.444,3.4841))
hot=lambda r:any(a<=r<b for a,b in HOT)
SETS={}; INFO={}
# The table in lanes, with u = 2^(76+k) / (60000 ku 2^46): (T - 4) u + 1/4 > 0 (the least raise of the store is -4, the offset o = 2^60 is 1/4) and T u < 3/4 (StoG `tabP`), else every rectangle of the cell is refused.
# So ku grows with the number of angles. A doubled ku costs nothing visible (DE2, 2048 angles: 1e-5). F: T from 0 to 14.5; BB4 has T down to -7.8, BB4x -4.9. A03: T up to 80; there a larger ku loses (many small bins).
KU={'A03':737202711,'BB4':2948810846,**{c+str(l):356137868*2**(int(np.log2(par(c,l)['n']))-10) for c in LAD for l,u in enumerate(LAD[c]) if par(c,l)['mo']!='A' and par(c,l)['n']>1024}}
for c in LAD:
    for l,u in enumerate(LAD[c]):
        for v in ('','x','y','z') if c in('BA','BB','CA','CB') else ('',):
            p=par(c,l); na,nu,ns=p['n'],p['nu'],p['ns']; A=p['mo']=='A'; o=lambda k,f,t:f"⟨{hotk(k,f)}, 14, 200⟩" if t else f"⟨{k}, {p['dm']}, {p['tol']}⟩"
            # ku: 356137868 (F) and 1474405423 (A) are the units measured; others: KU
            SETS[c+str(l)+v]=dict(grid=f'F{nu}_{ns}',kn='NS' if A else 'FS',k=int(np.log2(na)),U=1024 if na>=2048 or c=='A0' else 2048,ku=KU.get(c+str(l),1474405423 if A else 356137868),K=p['K'],form='true' if A else 'false',der='fun b => decide (b.l < 3 * g.ns)' if A else 'fun _ => false',oX=o(p['kx'],p['f'],v in('x','z')),oY=o(p['ky'],p['h'],v in('y','z')))
            INFO[c+str(l)+v]=(c,l)
# CPU seconds with the library smp7 (29 December, 25 of 32 threads busy, so +-30 %; native/gen/cost-table.md): fine strings of ONE part at the distance r for the number of angles of the first entry;
# strings of the bound for one role (B); a product (T: microseconds per job, per pair); transforms of a string cell (TR: microseconds per job and angle)
C={'F':(1024,{.003:7.8,.0144:6,.2:1.3,.31:.95,.5:.34,.815:.19,1.355:.27,2.1:.6,3.5:.34,5.76:.39,9.4:.28,12.25:.42,15.75:.46,20.25:.52,26:.7,33.75:.78,43.25:1.,55.75:1.35}),
   (32,2):(1024,{.001:11.9,.004:10.1,.012:5.4,.03:5.2,.06:4.6,.13:3.4,.19:2.7,.25:2.05,.31:1.7,.46:1.,.635:.8,.815:.75,1.4:.96,1.94:1.4,2.165:1.6,2.84:.78,4:1.8,4.5:1.2,5.1:2.,5.76:1.6,6.5:1.3,8.3:1.6,9.4:1.5,12.4:1.2,18:1.36,26.25:1.8,38.25:2.5,55.75:3.3}),
   (64,6):(512,{.001:19,.002:12,.004:8.8,.012:8,.02:7.7,.045:6,.1:4.6,.16:3.8,.28:3}),(128,12):(256,{.00003:360,.0002:120,.001:60,.002:51,.004:32,.007:25,.012:25})}
B={(16,1):.35,(32,1):1.1,(32,2):2.1,(32,4):3.9,(64,6):12.6,(128,12):38,(64,3):6.6,(64,12):20,(16,2):1.1,(8,1):.2}          # 1024 angles
SC={256:.27,512:.52,1024:1,2048:1.8,4096:3.6}
for g,h,x in (((32,1),(32,2),.63),((16,2),(32,2),.63),((32,4),(32,2),1.5),((64,3),(64,6),.65),((64,12),(128,12),.9)): C[g]=(C[h][0],{r:x*t for r,t in C[h][1].items()})          # (32,1): measured for r > .3
T={256:(21,1500),512:(29,2500),1024:(57,5300),2048:(118,17000),4096:(240,28000)}; TR={'F':(2.1,2.6),'A':(1.35,1.7)}
def sec(r,k,na,nu,ns,mo,K,tol):          # seconds of one string cell: its strings; the strings of the bound and the transforms
    n0,c=C['F' if mo=='F' else (nu,ns)]; x=sorted(c); t=float(np.exp(np.interp(np.log(max(r,1e-5)),np.log(x),np.log([c[a] for a in x]))))*SC[na]/SC[n0]
    if K==2: t*=.55
    return np.array([k*t,B[nu,ns]*SC[na]*(.52 if K==2 else 1)+jobs(nu,ns,mo)*na*TR[mo][0]*1e-6])
def jobs(nu,ns,mo): s=nst(nu,ns,mo); return s+(s-nst(nu,ns,'F') if mo=='A' else 0)
def choose(r,s,lev,c,e):          # name, widths of the sides (mkpair.ends); a strip (e = -1) belongs to the same files as the cells of its set
    k=cls(r,s); l=min(max(lev,0),len(LAD[k])-1)
    if k=='BA' and HOT[0][0]<=r<HOT[0][1] and s<.06 and e>=0: l=max(l,2)          # thin triangles (2, 2, s): Phi is tight there, level 1 loses .3 to .6 more
    p=par(k,l); f,h=p['f'],p['h']; q=k in('BA','BB','CA','CB'); x,y=q and hot(r),q and e>=0 and hot(s)
    if k=='A0': return k+str(l),'a0~a','a0~a'
    return k+str(l)+('z' if x and y else 'x' if x else 'y' if y else ''),str(f)+'t'*x,str(h)+'t'*y+('~1' if k=='CA' else '~a' if x else '~5' if k in('BA','AA') else '')
def hours(name,X,Y,q):          # thread hours of a file: X, Y = lists of (distance, number of cells); strings and q products once
    p=par(*INFO[name]); na,nu,ns,mo=p['n'],p['nu'],p['ns'],p['mo']; t=T[na]; v=name[-1]; w=lambda L,k,m:sum(n*(sec(r,k,na,nu,ns,mo,p['K'],p['tol'])*[m,1]).sum() for r,n in L); m=lambda k,f,t:2*hotk(k,f)/k if t else 1
    return (w(X,p['kx'],m(p['kx'],p['f'],v in 'xz'))+w(Y,p['ky'],m(p['ky'],p['h'],v in 'yz'))+q*1e-6*(jobs(nu,ns,mo)*t[0]+t[1]))/3600
def width_(name): p=par(*INFO[name]); return jobs(p['nu'],p['ns'],p['mo'])*p['n']          # jobs x angles
CHG,CHN=float(os.environ.get('CHG',4)),int(os.environ.get('CHN',256))          # GB, string cells of a chunk at most
def cellgb(name,side): return width_(name)*16*(7 if side=='y' else 9)/2**30
def chunk(name,side): return int(min(CHN,max(8,CHG/cellgb(name,side))))          # string cells of a chunk of the side that goes by (transforms, 16 bytes)
def kept(name,side): return width_(name)*(11.3 if side=='y' else 9)/2**30          # GB of one string cell on the side that is kept: packed strings (StoW; 6 MB for 533 jobs, 1024 angles, s side)
def use(name,side): return TR[par(*INFO[name])['mo']][side=='y']*1e-6*width_(name)/chunk(name,side)/3600          # hours per product for the transforms of the kept cells (once per cell and chunk)
