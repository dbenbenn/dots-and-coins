"""onesum_gen.py ORBITS.npz [SERIES.txt] [OUT.lean]: Lean data (OneSumDat.lean) of the polynomials of part B and the file one-series.txt, from the orbit coefficients of refit2.py"""
import numpy as np,sys,os
src=sys.argv[1]; ser=sys.argv[2] if len(sys.argv)>2 else '/tmp/oneb/one-series.txt'; out=sys.argv[3] if len(sys.argv)>3 else os.path.expanduser('~/claude/prove2me_workspace/Solutions/Sigma15R/OneSumDat.lean')
d=np.load(src); mn=d['mn'].tolist(); num=[int(round(x)) for x in d['num'].tolist()]; assert int(d['U'])==2**20
def enc(v):
    v+=56**7//2; assert 0<=v<56**7; s=''
    for _ in range(7): s+=chr(36+v%56); v//=56
    return s
R={}
for nm in 'SB':
    a=[int(x) for x in d[nm].tolist()]; c0=None; O=[]; sh={}
    for (M,N),c,u in zip(mn,a,num):
        if M==N==0: assert u==1; c0=c; continue
        assert (M+N)%2==0 and u%3==0; m,k=(M+N)//2,(M-N)//2; assert 0<=k<=m and k<256 and 2*m+k<192,(m,k)
        n=4*(m*m+m*k+k*k); assert n==3*M*M+N*N; O.append((n,m,k,c*(u//3))); sh[n]=sh.get(n,0)+c*u*4096
    O.sort(); R[nm]=(c0,O,sorted(sh.items()))
assert [n for n,_ in R['S'][2]]==[n for n,_ in R['B'][2]]
with open(ser,'w') as f:
    for nm in 'SB':
        c0,_,l=R[nm]; print(nm,c0*4096,len(l),file=f); [print(n,c,file=f) for n,c in l]
# '"' and '\' : code 34 is below 36; 92 = 36+56 is above the last digit
with open(out,'w') as f:
    f.write('import Solutions.Sigma15R.OneSumC\n/-! # One far partner: the polynomials and their series (written by `one/onesum_gen.py`) -/\nset_option autoImplicit false\nset_option maxRecDepth 100000\nnamespace SigmaFifteen.FarR.OneB.Sm\n')
    for nm in 'SB':
        c0,O,l=R[nm]
        f.write('def P%s : Pol := ⟨%d, decO "%s"⟩\n'%(nm,c0,''.join(enc(256*m+k)+enc(c) for _,m,k,c in O)))
        f.write('/-- the constant of the series, unit `2^-32` -/\ndef c0%s : Int := %d\n/-- the terms `(N, c)` of the series, unit `2^-32` -/\ndef l%s : List (Nat × Int) := decL "%s"\n'%(nm,c0*4096,nm,''.join(enc(n)+enc(c) for n,c in l)))
    f.write('end SigmaFifteen.FarR.OneB.Sm\n')
for nm in 'SB': print(nm,'c0',R[nm][0]*4096,'orbits',len(R[nm][1]),'shells',len(R[nm][2]))
