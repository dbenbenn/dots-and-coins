import Fine
import Tri0
import Tri1
import Tri2
import Tri3
import Tri4
import Tri5
import Tri6
import Tri7
import Solutions.Sigma15.Ex.K0
set_option maxHeartbeats 0
set_option autoImplicit false
namespace SigmaFifteen.Sto.Cert
open Data
/-- the cells of the largest side whose check fails or was not made -/
def m : List (ℕ × ℕ) := []
theorem cov : coverB (l0 ++ l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 ++ l7 ++ m) cert.X.size = true := by native_decide
/-- **sigma ≥ 15 from the files; what is not proved yet is a hypothesis** -/
theorem fifteen_if (one : ∀ r ∈ runs1, r.run.OK 12 One.b15 One.q15)
    (pair : ∀ c c', c' ≤ c → c + 1 < raw.Y.size → Cell 12 One.b15 One.q15 raw.tab c c')
    (strip : ∀ c, c + 1 < raw.Y.size → Strip 12 One.b15 One.q15 raw.tab c) (corner : Part 12 One.b15 One.q15 raw.tab 0 0 0 0 true true) : 15 ≤ BundoNakai.sigma := by
  have H : ∀ r ∈ l0 ++ l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 ++ l7 ++ m, (dat raw.tab cert).run 10 r.1 r.2 = true ∧ (dat raw.tab cert).runT 10 r.1 r.2 = true := fun r hr => by
    simp only [List.mem_append] at hr
    rcases hr with ((((((((hr | hr) | hr) | hr) | hr) | hr) | hr) | hr) | hr)
    · exact t0 r hr
    · exact t1 r hr
    · exact t2 r hr
    · exact t3 r hr
    · exact t4 r hr
    · exact t5 r hr
    · exact t6 r hr
    · exact t7 r hr
    · simp [m] at hr

  refine fifteen_of_store (R := raw) (I := cert) (l := runs1) rfl rfl fine ?_ ?_ One.q15_valid ?_ one pair strip corner cov cov (fun r hr => (H r hr).1) (fun r hr => (H r hr).2)
  · norm_num [One.b15]
  · intro a b h; unfold One.b15; gcongr
  · have := Num.const15; norm_num at this ⊢; exact this
end SigmaFifteen.Sto.Cert
#print axioms SigmaFifteen.Sto.Cert.fifteen_if
