R=lambda s:re.compile(s,re.S)
G6='''theorem TU_eq'''
job('SxGeo6','NumGeo6',['SxDef'],subs=[(R(r"(noncomputable section\nnamespace [^\n]*\nopen [^\n]*\n).*?(theorem TU_eq.*?)/-- the deviation in units -/.*(?=end SigmaFifteen.NF)"),r"\1open MeasureTheory SigmaFourteen Pol Arcs\n\2"),('6908435303424','6908435300352'),('1 / 2 ^ 32','1 / 2 ^ 30')],title='the unit')
job('SxGeoT','NumGeoT',['SxGeo6'],subs=[(R(r"\n/-- both coordinates of the center `l - η` in the turned frame -/.*(?=end SigmaFifteen.NF)"),"\n"),('2 ^ 19','2 ^ 18'),('1 / 2 ^ 32','1 / 2 ^ 30'),('shr_ge t 19','shr_ge t 18')],title='a regular end at one point')
job('SxGeoS','NumGeoS',['SxGeoT'],subs=[(R(r"\ntheorem outside_sound'.*(?=end SigmaFifteen.NF)"),"\n"),(R(r"theorem ctxS.*?(?=/-- \*\*A reg)"),""),('(H η x y hη).endK_pt ht hsg hk hp','Ctx.endK_pt (H η x y hη) ht hsg hk hp')],title='a regular end')
job('SxTan1','NumTan1',['SxDef'],subs=[('4 / 10 ^ 10','14 / 10 ^ 10'),('1 + 2 / 10 ^ 10','1 + 7 / 10 ^ 10'),('1 - 2 / 10 ^ 10','1 - 7 / 10 ^ 10'),('≤ 2 / 10 ^ 10','≤ 7 / 10 ^ 10'),('(2 / 10 ^ 10','(7 / 10 ^ 10'),('512 * cm','2048 * cm'),('+ 28 :=','+ 97 :='),('≤ 28','≤ 97')])
job('SxTan2','NumTan2',['SxTan1'],subs=[("cm <<' 9","cm <<' 11"),('1 + 2 / 10 ^ 10','1 + 7 / 10 ^ 10')])
job('SxTan3','NumTan3',['SxTan2','SxGeo6'],subs=[("/' (5 <<' 80) +' 80)","/' (5 <<' 80) +' 160)"),('1 + 2 / 10 ^ 10','1 + 7 / 10 ^ 10'),('6908435303424','6908435300352')])
job('SxTan4','NumTan4',['SxTan3'],subs=[('+ 28)','+ 97)'),('+ f4 + 80 := by','+ f4 + 160 := by')])
job('SxTan','NumTan',['SxTan4'],subs=[('exact H.tan_pt','exact Ctx.tan_pt H')])
G3=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'good3.txt')).read()
job('SxGood3','NumGood3',['SxDef'],subs=[(R(r"theorem turns_add.*?(?=/--[^\n]*\n(?:[^\n]*\n)?def Acc.loop )"),""),
 (R(r"/-- the string of a sign -/.*?(?=/-- the first deposit, with)"),""),(R(r"/-- as `tails_dec`.*?(?=/-- \*\*Deposits of a function of tails\*\* `T p`: for the tiles up to `i0` it is `t \+ δ` plus full tiles \(`run`\), it vanishes after `i0 \+ m`, and in between it is near `g - h`.\nThe error)"),""),
 (R(r"  have hn : 0 < F.n := by have := hF.n64; omega\n  have hTp.*?obtain ⟨hD, h1, δ, hδ, h0, hκ⟩ := hT p hp\n"),lambda m:G3),
 ('A.RS, A.Rp, A.Rm, A.Cp, A.Cm⟩','A.RS, A.R, A.C⟩'),('      simp only [digZ]\n      push_cast','      push_cast')])
job('SxGood5','NumGood5',['SxGood3'])
job('SxGood6','NumGood6',['SxGood5'])
job('SxUnit2','NumUnit2',['SxGood6'])
job('SxUnit3','NumUnit3',['SxUnit2'],subs=[('obtain ⟨u0, u1, v0, v1, dl, rs, r, E, d, g, g\'⟩ := h.mono (Nat.le_add_right N (F.n + 2))\n    refine ⟨u0, u1, v0, v1, dl, rs, r, E, d, g, fun p hp => ?_⟩','obtain ⟨g, g\'⟩ := h.mono (Nat.le_add_right N (F.n + 2))\n    refine ⟨g, fun p hp => ?_⟩')])
job('SxUnit6','NumUnit6',['SxUnit2'],subs=[(R(r"/-- the roots of a record -/.*(?=end SigmaFifteen.NF)"),"")])
job('SxUnit7','NumUnit7',['SxUnit6'])

LRT=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'lr.txt')).read()
RG=lambda k:(R(k+r".*?(?=\n\n|\n/--|\ntheorem|\ndef|\nsection|\nend|\n/-!)"),"")
job('SxRg1','NumRg1',['SxGeo6'])
job('SxRg2','NumRg2',['SxRg1','SxGood6','SxGeoS'],drops=['Pts','Yof','pts','StepOK','DD'])
job('SxRg6','NumRg6',['SxRg2','SxUnit7','SxUnit3'],drops=['CC','PairOK','ct','eE','eS'])
job('SxRg7','NumRg7',['SxRg6'],drops=['pairF','pair_eq','pairF_out','pair_step','pairT_eq','chk','pstep_eq','pstep_out','pstep_step','nb'])
job('SxRg10','NumRg10',['SxRg7'],drops=['ct_fl','flags','nb_inj'],subs=[('∀ j < K, ','∀ j ∈ J, '),('∀ j\' < K, ','∀ j\' ∈ J, '),('{K : ℕ} {D ib','{J : Finset ℕ} {D ib'),('m < 3 * K ∧ ∃ j < K','m / 3 ∈ J ∧ ∃ j ∈ J'),('ib m < K','ib m ∈ J'),('∃ j < K','∃ j ∈ J'),('range K','J'),
  ('exact hm j (mem_range.1 hj) j\' (mem_range.1 hj\')','exact hm j hj j\' hj\''),('(dir (m','(Num.Rg.dir (m'),('(dir d)','(Num.Rg.dir d)'),('m / 3 < K','m / 3 ∈ J'),(' := fun m h => by have := ((hPK m).1 h).1; omega',' := fun m h => ((hPK m).1 h).1'),('mem_range.1 hj','hj'),('mem_range.2 ',''),('      rw [mem_range] at hj hj\'\n',''),('⟨by omega, j\', hj\', by rw [a1, a2]; exact e\'⟩','⟨by rw [a1]; exact hj, j\', hj\', by rw [a1, a2]; exact e\'⟩')])
job('SxRh1','NumRh1',['SxRg7'],drops=['dsing_step','dcru2_step','rf_mark','rf_mark0','Mk','dreg2_step'],subs=[('omit [IsProbabilityMeasure μ] in\n','')])
job('SxRh2','NumRh2',['SxRh1','SxTan'],drops=['dtan_step','dstep2_step'])
job('SxRh3','NumRh3',['SxRh2','SxRg10'],drops=['pair2F','pair2_eq','pair2F_out','ble_false','pair2_step'],subs=[('theorem LR.start',LRT+'theorem LR.start')])
