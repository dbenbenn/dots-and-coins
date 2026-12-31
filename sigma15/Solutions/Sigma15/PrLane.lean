/-!
# Lanes of a packed table in time n log n (used through `@[csimp]`; no Mathlib)
-/
set_option autoImplicit false
namespace SigmaFifteen.Pr
/-- lane `k` of a packed table -/
def lnk (t k : Nat) : Nat := t >>> (64 * k) % 2 ^ 64
/-- all lanes by halving, appended to `a` -/
def spl : Nat → Nat → Nat → Array Nat → Array Nat
  | 0, n, t, a => (List.range n).foldl (fun a k => a.push (lnk t k)) a
  | f + 1, n, t, a => if n ≤ 4 then (List.range n).foldl (fun a k => a.push (lnk t k)) a else
    let h := n / 2; let m := 64 * h; spl f (n - h) (t >>> m) (spl f h (t &&& ((1 <<< m) - 1)) a)
theorem fold_push {f : Nat → Nat} : ∀ (l : List Nat) (a : Array Nat), (l.foldl (fun a k => a.push (f k)) a).toList = a.toList ++ l.map f
  | [], a => by simp
  | x :: l, a => by simp [fold_push l]
theorem lnk_low {t h k : Nat} (hk : k < h) : lnk (t &&& ((1 <<< (64 * h)) - 1)) k = lnk t k := by
  unfold lnk
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hi : i < 64
  · have : 64 * k + i < 64 * h := by omega
    simp [hi, this]
  · simp [hi]
theorem spl_eq : ∀ (f n t : Nat) (a : Array Nat), (spl f n t a).toList = a.toList ++ (List.range n).map (lnk t)
  | 0, n, t, a => fold_push _ _
  | f + 1, n, t, a => by
    unfold spl
    split
    · exact fold_push _ _
    · dsimp only
      rw [spl_eq f, spl_eq f, List.append_assoc]
      congr 1
      have e : n = n / 2 + (n - n / 2) := by omega
      conv => rhs; rw [e, List.range_add]
      rw [List.map_append, List.map_map]
      congr 1
      · exact List.map_congr_left fun k hk => lnk_low (List.mem_range.1 hk)
      · refine List.map_congr_left fun k _ => ?_
        simp only [lnk, Function.comp, ← Nat.shiftRight_add, Nat.mul_add]
theorem spl_get {n t k : Nat} (h : k < n) : (spl 64 n t (Array.emptyWithCapacity n)).getD k 0 = lnk t k := by
  have e := spl_eq 64 n t (Array.emptyWithCapacity n)
  rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, e]
  simp [h]
end SigmaFifteen.Pr
