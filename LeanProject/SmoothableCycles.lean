import LeanProject.SmoothabilityProperties

/-!
# Smoothable cycles: Lemmas 3.2 (Thm. C section 3 (part 3)) and 3.3

The variable-radius C family completes the standard-cycle checks from Lemma 3.2
once the degenerate zero matrix is excluded. Lemma 3.3 constrains the angle
coefficients of any skew-symmetric matrix with zero row sums and a smoothable cycle.
-/

namespace SkewMatrixGraph

/-- The cycle in the displayed vertex order consists of smoothable edges. -/
def HasStandardSmoothableCycle {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ i : Fin n, IsSmoothableEdge B i (finRotate n i)

section CFamily

variable {n k : ℕ} (hd : 0 < Nat.gcd n k) (I : Fin (Nat.gcd n k) → Bool)

/-- The seed radius of row i in the C family with sequence I. -/
def cRowRadius (i : Fin n) : ℕ :=
  k - (I ⟨i.val % Nat.gcd n k, Nat.mod_lt _ hd⟩).toNat

/-- Read a C entry at the cyclic difference of its column and row indices. -/
theorem cMatrixI_apply_sub [NeZero n] (i j : Fin n) :
    cMatrixI n k hd I i j = cFirstRow n (cRowRadius hd I i) (j - i) := by
  have hcast : Fin.ofNat n i.val = i := by
    ext
    simp [Fin.ofNat, Nat.mod_eq_of_lt i.isLt]
  simpa [cMatrixI, cRowRadius, hcast] using
    cyclicRightShift_apply_sub (cFirstRow n (cRowRadius hd I i)) i.val j

private theorem cRowRadius_bounds (i : Fin n) :
    k - 1 ≤ cRowRadius hd I i ∧ cRowRadius hd I i ≤ k := by
  unfold cRowRadius
  cases I ⟨i.val % Nat.gcd n k, Nat.mod_lt _ hd⟩ <;> simp

/-- The two radii differ by at most one. A step in the cyclic index
therefore cannot increase the row entry, even when the radius changes. -/
private theorem cFirstRow_variable_drop [NeZero n] {a b : ℕ}
    (hsep : 2 * k < n) (ha : k - 1 ≤ a ∧ a ≤ k) (hb : k - 1 ≤ b ∧ b ≤ k)
    (t : Fin n) (ht : 2 ≤ t.val) :
    ∃ m : ℕ, cFirstRow n a (t - 1) - cFirstRow n b t = (m : ℂ) := by
  have ht0 : t ≠ 0 := by
    intro h
    simp [h] at ht
  have hp := Fin.val_sub_one_of_ne_zero ht0
  simp only [cFirstRow, hp]
  split_ifs <;>
    first
    | (omega)
    | (refine ⟨0, ?_⟩; norm_num; done)
    | (refine ⟨1, ?_⟩; norm_num; done)
    | (refine ⟨2, ?_⟩; norm_num)

/-- The variable-radius C case of Lemma 3.2, with positive radius in every row. -/
theorem cMatrixI_adjacent_smoothable (h : ValidC n k)
    (hI : ∀ a, 0 < k - (I a).toNat) (i : Fin n) :
    IsSmoothableEdge (cMatrixI n k hd I) i (finRotate n i) := by
  have hn := h.2.1
  have hsep := h.2.2
  have : NeZero n := ⟨by omega⟩
  have h1 : (1 : Fin n).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have h10 : (1 : Fin n) ≠ 0 := by
    intro hz
    have hv := congrArg Fin.val hz
    rw [h1] at hv
    exact Nat.one_ne_zero hv
  have hradius (r : Fin n) : 0 < cRowRadius hd I r := hI _
  have hedge : cMatrixI n k hd I i (i + 1) = 1 := by
    rw [cMatrixI_apply_sub, add_sub_cancel_left]
    have hi : 1 ≤ cRowRadius hd I i := hradius i
    simp only [cFirstRow, h1, ite_eq_right (by decide : (1 : ℕ) ≠ 0), ite_eq_left hi]
  rw [finRotate_apply]
  refine ⟨?_, by simp [hedge], ?_⟩
  · intro he
    exact h10 (by simpa using (congrArg (fun j => j - i) he).symm)
  · intro r hri hris
    let t := r - i
    have ht0 : t ≠ 0 := sub_ne_zero.mpr hri
    have ht1 : t ≠ 1 := by
      intro he
      apply hris
      calc
        r = t + i := by simp [t]
        _ = i + 1 := by rw [he, add_comm]
    have ht0val : t.val ≠ 0 := fun hz => ht0 (Fin.ext hz)
    have ht1val : t.val ≠ 1 := fun ho => ht1 (Fin.ext (ho.trans h1.symm))
    have ht : 2 ≤ t.val := by omega
    have htleft : r - (i + 1) = t - 1 := by dsimp [t]; abel
    have htright : i - r = -t := by simp [t]
    have hb := cRowRadius_bounds hd I r
    have hbValid : ValidC n (cRowRadius hd I r) :=
      ⟨hradius r, hn, by omega⟩
    obtain ⟨m, hm⟩ :=
      cFirstRow_variable_drop hsep (cRowRadius_bounds hd I (i + 1)) hb t ht
    refine ⟨m, ?_⟩
    rw [hedge, mul_one, cMatrixI_apply_sub, cMatrixI_apply_sub,
      htleft, htright, cFirstRow_neg hbValid]
    simpa [sub_eq_add_neg] using hm

/-- The exceptional C parameter has radius zero in every row. -/
theorem cMatrixI_eq_zero_of_all_true
    (hk : k = 1) (hI : ∀ a, I a = true) :
    cMatrixI n k hd I = 0 := by
  ext i j
  unfold cMatrixI cyclicRightShift
  simp only [hI, Bool.toNat_true, hk, Nat.sub_self, Matrix.zero_apply]
  have hj := (((finRotate n).symm^[i.val]) j).isLt
  simp [cFirstRow, show ¬ n ≤ (((finRotate n).symm^[i.val]) j).val by omega]

/-- Under the paper's numerical bounds, only the radius-zero parameter
has no standard smoothable cycle. When k = 1, the sequence has one bit. -/
theorem cMatrixI_has_standard_smoothable_cycle_iff (h : ValidC n k) :
    HasStandardSmoothableCycle (cMatrixI n k hd I) ↔ ¬ (k = 1 ∧ ∀ a, I a = true) := by
  constructor
  · rintro hcycle ⟨hk, hI⟩
    rw [cMatrixI_eq_zero_of_all_true hd I hk hI] at hcycle
    let i : Fin n := ⟨0, by have := h.2.1; omega⟩
    exact (hcycle i).2.1 (Matrix.zero_apply _ _)
  · intro hgood i
    apply cMatrixI_adjacent_smoothable hd I h _ i
    intro a
    have hk := h.1
    cases ha : I a with
    | false => simpa
    | true =>
      simp only [Bool.toNat_true]
      by_contra! hbad
      have hk1 : k = 1 := by omega
      apply hgood
      refine ⟨hk1, fun b => ?_⟩
      have hab : b = a := by
        apply Fin.ext
        have hb : b.val < 1 := by simpa [hk1] using b.isLt
        have ha' : a.val < 1 := by simpa [hk1] using a.isLt
        omega
      simpa [hab] using ha

end CFamily











/- STart proving Lemma 3.3-/

section AngleWeights

variable {n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ}

/-- Skew symmetry with the indices ordered as in the row difference. -/
theorem skew_entry (hB : IsSkewSymmetric B) (i j : Fin n) :
    B j i = -B i j :=
  congrFun (congrFun hB i) j

/-- Zero row sums imply zero column sums for a skew-symmetric matrix. -/
private theorem column_sum_zero (hB : IsSkewSymmetric B)
    (hrow : ∀ i, ∑ j, B i j = 0) (i : Fin n) : ∑ j, B j i = 0 := by
  simp_rw [skew_entry hB i]
  rw [Finset.sum_neg_distrib, hrow i, neg_zero]

/-- The angle coefficients about any smoothable edge are natural numbers
whose sum over the other vertices is two. -/
theorem smoothableEdge_angle_weights {i j : Fin n}
    (hB : IsSkewSymmetric B) (hrow : ∀ i, ∑ j, B i j = 0)
    (hij : IsSmoothableEdge B i j) :
    ∃ w : Fin n → ℕ,
      (∀ t, t ≠ i → t ≠ j → B t i - B t j = (w t : ℂ) * B i j) ∧
      (∀ t, t ≠ i → t ≠ j → w t = 0 ∨ w t = 1 ∨ w t = 2) ∧
      ∑ t ∈ (Finset.univ.erase i).erase j, w t = 2 := by
  classical
  let S : Finset (Fin n) := (Finset.univ.erase i).erase j
  have hmem (t : Fin n) : t ∈ S ↔ t ≠ i ∧ t ≠ j := by
    simp [S, and_comm]
  have hwExists (t : Fin n) :
      ∃ m : ℕ, t ∈ S → B t i - B t j = (m : ℂ) * B i j := by
    by_cases ht : t ∈ S
    · obtain ⟨m, hm⟩ := hij.2.2 t ((hmem t).mp ht).1 ((hmem t).mp ht).2
      refine ⟨m, fun _ => ?_⟩
      rw [← hm, skew_entry hB j t]
      ring
    · exact ⟨0, fun ht' => (ht ht').elim⟩
  choose w hw using hwExists
  have hcol (u : Fin n) : ∑ t ∈ S, B t u = -B i u - B j u := by
    have hj : j ∈ Finset.univ.erase i := by simp [Ne.symm hij.1]
    dsimp [S]
    rw [Finset.sum_erase_eq_sub hj, Finset.sum_erase_eq_sub (Finset.mem_univ i),
      column_sum_zero hB hrow, zero_sub]
  have hdiag (u : Fin n) : B u u = 0 := by
    have hh := skew_entry hB u u
    linear_combination hh / 2
  have hweighted : ((∑ t ∈ S, w t : ℕ) : ℂ) * B i j = 2 * B i j := by
    calc
      ((∑ t ∈ S, w t : ℕ) : ℂ) * B i j = ∑ t ∈ S, (w t : ℂ) * B i j := by
        rw [Nat.cast_sum, Finset.sum_mul]
      _ = ∑ t ∈ S, (B t i - B t j) := by
        exact Finset.sum_congr rfl (fun t ht => (hw t ht).symm)
      _ = 2 * B i j := by
        rw [Finset.sum_sub_distrib, hcol, hcol, hdiag i, hdiag j, skew_entry hB i j]
        ring
  have hsum : ∑ t ∈ S, w t = 2 := by
    have hcast := mul_right_cancel₀ hij.2.1 hweighted
    exact_mod_cast hcast
  refine ⟨w, fun t hi hj => hw t ((hmem t).mpr ⟨hi, hj⟩), ?_, hsum⟩
  intro t hi hj
  have hle : w t ≤ ∑ u ∈ S, w u :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) ((hmem t).mpr ⟨hi, hj⟩)
  omega

/-- Lemma 3.3: each cycle edge has angle coefficients 0, 1, or 2.
Their total multiplicity is exactly 2. -/
theorem lemma3_3 (hB : IsSkewSymmetric B) (hrow : ∀ i, ∑ j, B i j = 0)
    (hcycle : HasStandardSmoothableCycle B) (i : Fin n) :
    let j := finRotate n i
    ∃ w : Fin n → ℕ,
      (∀ t, t ≠ i → t ≠ j → B t i - B t j = (w t : ℂ) * B i j) ∧
      (∀ t, t ≠ i → t ≠ j → w t = 0 ∨ w t = 1 ∨ w t = 2) ∧
      ∑ t ∈ (Finset.univ.erase i).erase j, w t = 2 :=
  smoothableEdge_angle_weights hB hrow (hcycle i)

end AngleWeights

end SkewMatrixGraph
