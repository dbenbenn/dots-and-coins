"""onesum_runs.py: writes the run modules OneSumR0..R8.lean and OneSum.lean (they do not depend on the numbers of the data)"""
import os
W=os.path.expanduser('~/claude/prove2me_workspace/Solutions/Sigma15R/'); C=[256,1700,2380,2900,3340,3740,4096]
hd='set_option autoImplicit false\nnamespace SigmaFifteen.FarR.OneB.Sm\n'; en='end SigmaFifteen.FarR.OneB.Sm\n'
def w(n,imp,doc,body): open(W+n+'.lean','w').write(''.join('import Solutions.Sigma15R.%s\n'%i for i in imp)+'/-! # One far partner: %s -/\n'%doc+hd+body+en)
nd=' = true := by native_decide\n'
w('OneSumR0',['OneSumI','OneSumDat'],'runs: cosines, data',
  'theorem cos_all : (List.range 65537).all tabCh'+nd+'theorem cosOK : CosOK := fun j hj => List.all_eq_true.1 cos_all j (List.mem_range.2 hj)\n'
  +''.join('theorem ok%s : P%s.os.all Orb.ok'%(a,a)+nd+'theorem c%s_eq : c0%s = P%s.c0 * 4096 := by native_decide\ntheorem l%s_eq : grp (serL P%s.os) = l%s := by native_decide\n'%((a,)*6) for a in 'SB'))
w('OneSumR1',['OneSumDat'],'runs: cones, `nb`',''.join('theorem rg%s%d : ring k%s P%s D%s %d'%(a,i,"S" if a=='S' else "B'",a,a,i)+nd for a in 'SB' for i in range(4))
  +'theorem slB0 : slabs cB PB DB 2 1 128 896'+nd+'theorem slB1 : slabs cB PB DB 4 8 64 960'+nd)
w('OneSumR2',['OneSumDat'],'runs: `s3`, `x₁ ≤ 1/16`','theorem slS0 : slabs cS PS DS 1 1 256 1792'+nd)
for i,(a,b) in enumerate(zip(C,C[1:])): w('OneSumR%d'%(3+i),['OneSumDat'],'runs: `s3`, part %d of `x₁ ≥ 1/16`'%(i+1),'theorem slS%d : slabs cS PS DS 4 2 %d %d'%(i+1,a,b-a)+nd)
def cov(a,parts,cv,cc,D):
    s='/-- **the polynomial is above `F%s` on the triangle** -/\ntheorem %s_le (hb : BoxOK F%s (%s) %s) (hc : ConeOK F%s (%s) %s) (x : PQ) (h1 : 0 ≤ x.2) (h2 : 3 * x.2 ≤ x.1) (h3 : x.1 ≤ 1) (h0 : 0 < x.1) : F%s x ≤ Polr P%s x := by\n'%(a,a,a,D,cv,a,D,cc,a,a)
    s+='  have hb : BoxOK F%s (D%s : ℕ) c%s := by rw [d%s]; exact hb\n  have hc : ConeOK F%s (D%s : ℕ) k%s := by rw [d%s]; exact hc\n  have ht : tri x := ⟨h1, h2, h3⟩\n  have hD : 0 < D%s := by unfold D%s; norm_num\n'%(a,a,a,a,a,a,"S" if a=='S' else "B'",a,a,a)
    lo=None
    for i in range(4): s+='  rcases le_total (65536 * x.1) %d with g%d | g%d\n  · exact ring_sound cosOK ok%s hD hc (i := %d) (by norm_num) rg%s%d ht h0 (by push_cast; linarith) (by push_cast; linarith)\n'%(128*(i+1),i,i,a,i,a,i)
    for j,(h,q,a0,n,t) in enumerate(parts):
        last=j==len(parts)-1
        if not last: s+='  rcases le_total (65536 * x.1) %d with e%d | e%d\n  · '%(2*h*q*(a0+n),j,j)
        else: s+='  '
        s+='exact slabs_sound cosOK ok%s hD hb (h := %d) (s := %d) (a0 := %d) (n := %d) (by norm_num) (by norm_num) (by norm_num) %s ht h0 (by push_cast; linarith) (by push_cast; linarith)\n'%(a,h,q,a0,n,t)
    return s
S=[(1,1,256,1792,'slS0')]+[(4,2,a,b-a,'slS%d'%(i+1)) for i,(a,b) in enumerate(zip(C,C[1:]))]; B=[(2,1,128,896,'slB0'),(4,8,64,960,'slB1')]
body='''open SigmaFourteen SigmaFifteen
theorem dS : ((DS : ℕ) : ℝ) = 156 * 2 ^ 54 := by unfold DS; norm_num
theorem dB : ((DB : ℕ) : ℝ) = 12 * 2 ^ 58 := by unfold DB; norm_num
'''+cov('S',S,'cvS','ccS','156 * 2 ^ 54')+cov('B',B,'cvB','ccB','12 * 2 ^ 58')+'''
/-- **the series above `s3`** -/
theorem s3_le_ser (hs : PartH.Sym FS) (ha : ∀ r, 0 < r → HasAvg (fun α => FS (circ r α)) (s3 r)) (hb : BoxOK FS (156 * 2 ^ 54) cvS) (hc : ConeOK FS (156 * 2 ^ 54) ccS) :
    ∀ r, 0 < r → s3 r ≤ ser1 (c0S / 2 ^ (24 + 8)) (Bes.toR 8 lS) r := fun r hr => le_ser hs (S_le hb hc) cS_eq lS_eq hr (ha r hr)
/-- **the series above `nb`** -/
theorem nb_le_ser (hs : PartH.Sym FB) (ha : ∀ r, 0 < r → HasAvg (fun α => FB (circ r α)) (nb r)) (hb : BoxOK FB (12 * 2 ^ 58) cvB) (hc : ConeOK FB (12 * 2 ^ 58) ccB) :
    ∀ r, 0 < r → nb r ≤ ser1 (c0B / 2 ^ (24 + 8)) (Bes.toR 8 lB) r := fun r hr => le_ser hs (B_le hb hc) cB_eq lB_eq hr (ha r hr)
/-- the two series have the same shells -/
theorem shells_eq : lS.map Prod.fst = lB.map Prod.fst := by native_decide
'''
w('OneSum',['OneSumP']+['OneSumR%d'%i for i in range(9)],'the series above `s3` and `nb`',body)
open(W+'OneSum.lean','a').write('#print axioms SigmaFifteen.FarR.OneB.Sm.s3_le_ser\n#print axioms SigmaFifteen.FarR.OneB.Sm.nb_le_ser\n')
