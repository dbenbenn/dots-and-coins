"""mk.py VARIANT OUTNAME : prototype program Sy (no proof) = SxP* with changed allowances"""
import re,sys; W='/home/claude/claude/prove2me_workspace/Solutions/Sigma15/'; v=int(sys.argv[1]); nm=sys.argv[2]
def take(f,a,b=None):
    s=open(W+f).read(); i=s.index(a); j=s.index(b,i) if b else s.rindex('end SigmaFifteen'); return s[i:j]
end=take('SxPGeo.lean','/-- allowance of a linear end at the table angle plus','/-- `2 q` at scale'); reg=take('SxPReg.lean','/-- an end from floating point data; its allowance','/-- record: kind 0 no arc'); r1=take('SxPReg.lean','/-- the record of a disk; allowances above','/-! ### One region -/')
rc=take('SxPCell.lean','/-- records of a region -/','/-- digits `1/2`'); rg=take('SxPCell.lean','/-- a region of the box `bd`'); st=take('SxPStr.lean','/-- the region of a piece, with its weight; `M`','/-- `f`: the pieces for `N`'); s2=take('SxPStr.lean','/-- **The strings of a bin**','/-- the keys of these strings -/'); s3=take('SxPStr.lean','/-- **All strings of a cell of distances**'); fs=take('SxPRun.lean','/-- strings on `N` tiles','def srcF')
if v&1:
    end='''/-- 2 |l + r e| at scale 2^28, from the numbers at the table angle: |l|^2 + r^2 + 2 r (l . e) -/
@[inline] def kT (C : Ce) (D : Dk) (c s : I B28) (t : Nat) : Nat :=
  let r := C.R.a.x.toFloat / 268435456.0
  let x := D.X.x.toFloat / 268435456.0 + r * (c.x.toFloat / 268435456.0); let y := D.J.x.toFloat / 268435456.0 + r * (s.x.toFloat / 268435456.0)
  2 * (((x * x + y * y).sqrt * 268435456.0).toUInt64.toNat + C.C.rho + (C.C.rp * t) >>> 28 + 1000)
'''+end.replace('(sg : Bool) (t : L4 BT) : Nat','(kk : Nat) (sg : Bool) (t : L4 BT) : Nat').replace('errN B.b C.C n s g','errA B.b C.C s + up (B.b.eY * (min 1879048192 kk + B.b.eY))')
    assert 'min 1879048192' in end; end=end.replace('(n : Nat) (T','(_n : Nat) (T'); reg=reg.replace('endK B C D.n T UU VV sg th','endK B C D.n T UU VV (kT C D c sn (thT th)) sg th'); assert 'kT C D' in reg
open(nm+'.lean','w').write('import Solutions.Sigma15.SxPRun\nset_option autoImplicit false\nnamespace SigmaFifteen.%s\nopen Sx I\nopen SigmaFifteen.Num (cdiv adist law seg segB Tan Rts rts rtsOK tw0 tw1 tch)\nopen Pr (tab gi Fs)\n'%nm+'\n'.join((end,reg,r1,rc,rg,st,s2,s3,fs)).replace('errA B.b','Sx.errA B.b')+f'end SigmaFifteen.{nm}\n')
