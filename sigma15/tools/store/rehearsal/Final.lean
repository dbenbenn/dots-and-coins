import Fine
import Tri0
import Tri1
import Tri2
import Tri3
import Tri4
import Tri5
import Solutions.Sigma15.Ex.K0
set_option maxHeartbeats 0
set_option autoImplicit false
namespace SigmaFifteen.Sto.Cert
open Data
/-- the cells of the largest side whose check fails or was not made -/
def m : List (ℕ × ℕ) := [(101, 102), (102, 103), (103, 104), (104, 105), (105, 106), (106, 107), (107, 108), (108, 109), (109, 110), (116, 117), (174, 175), (175, 176), (176, 177), (177, 178), (178, 179), (179, 180), (194, 195), (195, 196), (198, 199), (199, 200), (200, 201), (201, 202), (202, 203), (203, 204), (204, 205), (205, 206), (206, 207), (207, 208), (252, 253), (253, 254), (254, 255), (255, 256), (257, 258), (258, 259), (321, 322), (322, 323), (323, 324), (324, 325), (325, 326), (326, 327), (328, 329), (329, 330), (330, 331), (351, 352), (352, 353), (353, 354), (374, 375), (375, 376), (400, 401), (401, 402), (402, 403), (441, 442), (443, 444), (445, 446), (447, 448), (448, 449), (449, 450), (455, 456), (456, 457), (457, 458), (462, 463), (463, 464), (470, 471), (473, 474), (474, 475), (475, 476), (477, 478), (478, 479), (482, 483), (485, 486), (487, 488), (489, 490), (490, 491), (491, 492), (498, 499), (500, 501), (502, 503), (504, 505), (517, 518), (518, 519), (523, 524), (524, 525), (525, 526), (526, 527), (538, 539), (539, 540), (540, 541), (541, 542), (542, 543), (545, 546), (546, 547), (547, 548), (554, 555), (559, 560)]
theorem cov : coverB (l0 ++ l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ m) cert.1.X.size = true := by native_decide
/-- **sigma ≥ 15 from the files; what is not proved yet is a hypothesis** -/
theorem fifteen_if (one : ∀ r ∈ cert.2, r.run.OK 12 One.b15 One.q15)
    (pair : ∀ c c', c' ≤ c → c + 1 < raw.Y.size → Cell 12 One.b15 One.q15 raw.tab c c')
    (strip : ∀ c, c + 1 < raw.Y.size → Strip 12 One.b15 One.q15 raw.tab c) (corner : Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true)
    (missing : ∀ r ∈ m, (dat raw.tab cert.1).run 13 r.1 r.2 = true ∧ (dat raw.tab cert.1).runT 13 r.1 r.2 = true) : 15 ≤ BundoNakai.sigma := by
  have H : ∀ r ∈ l0 ++ l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ m, (dat raw.tab cert.1).run 13 r.1 r.2 = true ∧ (dat raw.tab cert.1).runT 13 r.1 r.2 = true := fun r hr => by
    simp only [List.mem_append] at hr
    rcases hr with ((((((hr | hr) | hr) | hr) | hr) | hr) | hr)
    · exact t0 r hr
    · exact t1 r hr
    · exact t2 r hr
    · exact t3 r hr
    · exact t4 r hr
    · exact t5 r hr
    · exact missing r hr

  refine fifteen_of_store (R := raw) (I := cert.1) (l := cert.2) rfl rfl fine ?_ ?_ One.q15_valid ?_ one pair strip corner cov cov (fun r hr => (H r hr).1) (fun r hr => (H r hr).2)
  · norm_num [One.b15]
  · intro a b h; unfold One.b15; gcongr
  · have := Num.const15; norm_num at this ⊢; exact this
end SigmaFifteen.Sto.Cert
#print axioms SigmaFifteen.Sto.Cert.fifteen_if
