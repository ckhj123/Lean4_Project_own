import LeanProject.AddSumLemma
import LeanProject.SmoothableCycles

/-! This file summerize the 3 part of the proof of THeorem C:
For each matrix in Family C,Y,Z, X₄ , X₅, C_I:

1: The sum of each row is 0
2: The matrix is skew-symm
3: Lemma 3.2 - they have cycle of smoothable edges
  -/

open BigOperators

namespace SkewMatrixGraph

theorem cMatrixI_skewSymmetric {n k : ℕ} (h : ValidC n k)
    (hd : 0 < Nat.gcd n k) (I : Fin (Nat.gcd n k) → Bool) :
    IsSkewSymmetric (cMatrixI n k hd I) := by
  have hk : 1 ≤ k := h.1
  have hn : 3 ≤ n := h.2.1
  have hsep : 2 * k < n := h.2.2
  have : NeZero n := ⟨by omega⟩
  apply Matrix.ext
  intro i j
  change cMatrixI n k hd I j i = -cMatrixI n k hd I i j
  rw [cMatrixI_apply_sub hd I j i, cMatrixI_apply_sub hd I i j]
  let t : Fin n := j - i
  have hij : i - j = -t := by dsimp [t]; abel
  rw [hij]
  by_cases ht0 : t = 0
  · rw [ht0]
    simp [cFirstRow] ; omega
  · have htval0 : t.val ≠ 0 := fun hz => ht0 (Fin.ext hz)
    have htlt : t.val < n := t.isLt
    have hneg : (-t).val = n - t.val := by simpa [ht0] using Fin.val_neg t
    have hneg0 : n - t.val ≠ 0 := by omega
    let d := Nat.gcd n k
    have hadd : i + t = j := by dsimp [t]; abel
    have hjmod : j.val % d = (i.val + t.val) % d := by
      have hval : j.val = (i.val + t.val) % n := by
        rw [← hadd, Fin.val_add]
      rw [hval]
      exact Nat.mod_mod_of_dvd (i.val + t.val) (Nat.gcd_dvd_left n k)
    have hrad_eq_of_dvd (htd : d ∣ t.val) :
        cRowRadius hd I j = cRowRadius hd I i := by
      have htmod : t.val % d = 0 := Nat.mod_eq_zero_of_dvd htd
      have himod : j.val % d = i.val % d := by
        rw [hjmod, Nat.add_mod, htmod, add_zero,
          Nat.mod_eq_of_lt (Nat.mod_lt _ hd)]
      have hfin : (⟨j.val % d, Nat.mod_lt _ hd⟩ : Fin d) =
          ⟨i.val % d, Nat.mod_lt _ hd⟩ := Fin.ext himod
      dsimp [cRowRadius, d] at hfin ⊢
      rw [hfin]
    have hrad_k (htk : t.val = k) : cRowRadius hd I j = cRowRadius hd I i := by
      apply hrad_eq_of_dvd
      rw [htk]
      exact Nat.gcd_dvd_right n k
    have hrad_nk (htnk : t.val = n - k) : cRowRadius hd I j = cRowRadius hd I i := by
      apply hrad_eq_of_dvd
      rw [htnk]
      rcases Nat.gcd_dvd_left n k with ⟨qn, hqn⟩
      rcases Nat.gcd_dvd_right n k with ⟨qk, hqk⟩
      refine ⟨qn - qk, ?_⟩
      rw [Nat.mul_sub_left_distrib, ← hqn, ← hqk]
    have hri : k - 1 ≤ cRowRadius hd I i ∧ cRowRadius hd I i ≤ k := by
      unfold cRowRadius
      cases I ⟨i.val % d, Nat.mod_lt _ hd⟩ <;> simp
    have hrj : k - 1 ≤ cRowRadius hd I j ∧ cRowRadius hd I j ≤ k := by
      unfold cRowRadius
      cases I ⟨j.val % d, Nat.mod_lt _ hd⟩ <;> simp
    generalize cRowRadius hd I i = ri at hri hrad_k hrad_nk ⊢
    generalize cRowRadius hd I j = rj at hrj hrad_k hrad_nk ⊢
    have hle1 : t.val ≤ ri ↔ t.val ≤ rj := by
      by_cases htk : t.val = k
      · rw [hrad_k htk]
      · omega
    have hle2 : n - ri ≤ t.val ↔ n - rj ≤ t.val := by
      by_cases htnk : t.val = n - k
      · rw [hrad_nk htnk]
      · omega
    unfold cFirstRow
    rw [hneg, ite_eq_right hneg0, ite_eq_right htval0]
    by_cases h1 : t.val ≤ ri
    · have h1a : ¬ (n - t.val ≤ rj) := by omega
      have h1b : n - rj ≤ n - t.val := by have := hle1.mp h1; omega
      rw [ite_eq_right h1a, ite_eq_left h1b, ite_eq_left h1]
    · by_cases h2 : n - ri ≤ t.val
      · have h2a : n - t.val ≤ rj := by have := hle2.mp h2; omega
        rw [ite_eq_left h2a, ite_eq_right h1, ite_eq_left h2]
        norm_num
      · have h3a : ¬ (n - t.val ≤ rj) := by have := mt hle2.mpr h2; omega
        have h3b : ¬ (n - rj ≤ n - t.val) := by have := mt hle1.mpr h1; omega
        rw [ite_eq_right h3a, ite_eq_right h3b, ite_eq_right h1, ite_eq_right h2]
        norm_num

def HasFullSmoothableCycle {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ σ : Fin n ≃ Fin n, ∀ i : Fin n, IsSmoothableEdge B (σ i) (σ (finRotate n i))

def IsProjectivelyEquivalent {m n : ℕ}
    (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ ∃ e : Fin n ≃ Fin m,
    ∀ i j : Fin n, B i j = c * A (e i) (e j)

theorem IsProjectivelyEquivalent.refl {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) :
    IsProjectivelyEquivalent B B :=
  ⟨1, one_ne_zero, Equiv.refl _, fun _ _ => by simp⟩

theorem IsProjectivelyEquivalent.skewSymmetric {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) ℂ} {B : Matrix (Fin n) (Fin n) ℂ}
    (hpe : IsProjectivelyEquivalent A B) (hA : IsSkewSymmetric A) :
    IsSkewSymmetric B := by
  rcases hpe with ⟨c, _, e, hB⟩
  apply Matrix.ext
  intro i j
  change B j i = -B i j
  rw [hB j i, hB i j, skew_entry hA (e i) (e j)]
  ring

theorem IsProjectivelyEquivalent.allRowSum {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) ℂ} {B : Matrix (Fin n) (Fin n) ℂ}
    (hpe : IsProjectivelyEquivalent A B) (hA : AllRowSum_C A) :
    AllRowSum_C B := by
  rcases hpe with ⟨c, _, e, hB⟩
  intro i
  unfold rowSumC
  simp_rw [hB i]
  rw [← Finset.mul_sum, Equiv.sum_comp e (A (e i))]
  have hrow : ∑ j : Fin m, A (e i) j = 0 := hA (e i)
  rw [hrow, mul_zero]

theorem IsProjectivelyEquivalent.smoothableEdge_symm {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) ℂ} {B : Matrix (Fin n) (Fin n) ℂ}
    {c : ℂ} (hc : c ≠ 0) (e : Fin n ≃ Fin m)
    (hB : ∀ i j : Fin n, B i j = c * A (e i) (e j))
    {u v : Fin m} (huv : IsSmoothableEdge A u v) :
    IsSmoothableEdge B (e.symm u) (e.symm v) := by
  rcases huv with ⟨hne, hnz, hcol⟩
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    exact hne (by simpa using congrArg e heq)
  · rw [hB, e.apply_symm_apply, e.apply_symm_apply]
    exact mul_ne_zero hc hnz
  · intro k hki hkj
    have hku : e k ≠ u := fun heq => hki (by rw [← heq, e.symm_apply_apply])
    have hkv : e k ≠ v := fun heq => hkj (by rw [← heq, e.symm_apply_apply])
    obtain ⟨w, hw⟩ := hcol (e k) hku hkv
    refine ⟨w, ?_⟩
    rw [hB, hB, hB, e.apply_symm_apply, e.apply_symm_apply]
    linear_combination c * hw

theorem IsProjectivelyEquivalent.hasFullSmoothableCycle {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) ℂ} {B : Matrix (Fin n) (Fin n) ℂ}
    (hpe : IsProjectivelyEquivalent A B)
    (hcycle : HasStandardSmoothableCycle A) :
    HasFullSmoothableCycle B := by
  rcases hpe with ⟨c, hc, e, hB⟩
  have hmn : n = m := by simpa using Fintype.card_congr e
  subst hmn
  exact ⟨e.symm, fun i => IsProjectivelyEquivalent.smoothableEdge_symm hc e hB (hcycle i)⟩

inductive IsTheoremCMember : {n : ℕ} → Matrix (Fin n) (Fin n) ℂ → Prop
  | cFamily {n k : ℕ} (h : ValidC n k) (hd : 0 < Nat.gcd n k)
      (I : Fin (Nat.gcd n k) → Bool)
      (hI : ¬ (k = 1 ∧ ∀ a, I a = true)) :
      IsTheoremCMember (cMatrixI n k hd I)
  | x4 : IsTheoremCMember x4Matrix
  | x5 : IsTheoremCMember x5Matrix
  | yFamily (k : ℕ) (hk : 0 < k) : IsTheoremCMember (yMatrix k)
  | zFamily (k : ℕ) (hk : 0 < k) : IsTheoremCMember (zMatrix k)

theorem IsTheoremCMember.canonical_properties {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : IsTheoremCMember M) :
    IsSkewSymmetric M ∧ AllRowSum_C M ∧ HasStandardSmoothableCycle M := by
  cases hM with
  | cFamily h hd I hI =>
      exact ⟨cMatrixI_skewSymmetric h hd I,
        cMatrixI_all_row_sums_zero _ _ h.2.2 hd I,
        (cMatrixI_has_standard_smoothable_cycle_iff hd I h).mpr hI⟩
  | x4 =>
      exact ⟨x4Matrix_skewSymmetric, x4Matrix_all_row_sums_zero,
        x4Matrix_adjacent_smoothable⟩
  | x5 =>
      exact ⟨x5Matrix_skewSymmetric, x5Matrix_all_row_sums_zero,
        x5Matrix_adjacent_smoothable⟩
  | yFamily k hk =>
      exact ⟨yMatrix_skewSymmetric k, yMatrix_all_row_sums_zero k hk,
        yMatrix_adjacent_smoothable k hk⟩
  | zFamily k hk =>
      exact ⟨zMatrix_skewSymmetric k (by omega), zMatrix_all_row_sums_zero k hk,
        zMatrix_adjacent_smoothable k hk⟩

def IsProjectivelyEquivalentToTheoremC {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ (m : ℕ) (M : Matrix (Fin m) (Fin m) ℂ),
    IsTheoremCMember M ∧ IsProjectivelyEquivalent M B

theorem theoremC_sufficiency {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ)
    (hB : IsProjectivelyEquivalentToTheoremC B) :
    IsSkewSymmetric B ∧ AllRowSum_C B ∧ HasFullSmoothableCycle B := by
  rcases hB with ⟨m, M, hM, hpe⟩
  obtain ⟨hskew, hrow, hcycle⟩ := hM.canonical_properties
  exact ⟨hpe.skewSymmetric hskew,
    hpe.allRowSum hrow,
    hpe.hasFullSmoothableCycle hcycle⟩

end SkewMatrixGraph
