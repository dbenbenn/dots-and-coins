"""eps.py npz..: sup of the mean bound at the nodes against data/allow.json; eps = allowed - sup - .1 (J cells, or E if the name contains /e)"""
import sys,json; import margin; from margin import *
A=json.load(open(H+'/../data/allow.json'))
def allowed(z,k):
    v=[c[2] for c in A[k] if c[0]-1e-9<=z<=c[1]+1e-9]; return min(v) if v else None
for f in sys.argv[1:]:
    S=SerC(f); si=int('/e' in f); k='E' if si else 'J'
    for i in range(len(S.c)):
        z=S.z0+i*S.dz; j=sup(S.c[i],S.q,z,si,100); al=allowed(z,k)
        print('%s %s z %.4f sup %.3f allowed %s eps %s'%(f.split('/')[-1],k,z,j[0],al,None if al is None else round(al-j[0]-.1,3)),flush=True)
