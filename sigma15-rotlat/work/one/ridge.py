from t10 import *
from fit import *
z=np.load('/tmp/one/w48-orbits.npz'); P=Sp(64,111,48.); a=z['S']/float(z['U']); m=np.arange(P.M)[:,None]; n=np.arange(P.K)[None]; co=np.where(P.sel,a[P.id]*P.mult(m,n),0)
def Pv(x,y): return np.cos(np.pi*x*np.arange(P.M))@co@np.cos(np.pi*y*np.arange(P.K))
for y in np.linspace(.1176,.1187,12): x=.5; o=np.zeros(14); L.cell6_(d(x),d(y),d(2**-15),d(2**-16),Pt(W),d(.0005),3,12,0,1,Pt(o)); print('%.5f P %.4f F %.4f bound %.4f'%(y,Pv(x,y),brute(x,y,400000)[0],o[0]),o[4:9],o[9:].round(3))
