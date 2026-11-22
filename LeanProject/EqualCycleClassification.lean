import LeanProject.SmoothableCycles
import LeanProject.AddSumLemma

/-!
# Classification when the cycle entries are equal (Lemma 3.4)

Normalize the common cycle entry to 1, recover the positive and negative
blocks in each row, then show that the row radii are k or k - 1 and repeat
with period gcd(n,k). The resulting normal form is the production cMatrixI.
-/

namespace SkewMatrixGraph

open Matrix
open scoped BigOperators

/-- Simultaneous permutation of the indices followed by nonzero rescaling. -/
def ProjectivelyEquivalent {n : ℕ} (B B' : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin n)) (c : ℂ), c ≠ 0 ∧ B' = fun i j => c * B (σ i) (σ j)

private theorem standardCycle_succ {n : ℕ} [NeZero n]
    {B : Matrix (Fin n) (Fin n) ℂ} (hcycle : HasStandardSmoothableCycle B)
    (i : Fin n) : IsSmoothableEdge B i (i + 1) := by
  simpa only [finRotate_apply] using hcycle i

private theorem isSkew_diagonal {n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ}
    (hB : IsSkewSymmetric B) (i : Fin n) : B i i = 0 := by
  have h := skew_entry hB i i
  linear_combination h / 2

private theorem lemma3_3_angle_coefficient {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℂ} {i j t : Fin n}
    (hB : IsSkewSymmetric B) (hrow : AllRowSum_C B)
    (hij : IsSmoothableEdge B i j) (hi : t ≠ i) (hj : t ≠ j) :
    ∃ m : ℕ, (m = 0 ∨ m = 1 ∨ m = 2) ∧
      B t i - B t j = (m : ℂ) * B i j := by
  obtain ⟨w, hw, hbounds, _⟩ := smoothableEdge_angle_weights hB hrow hij
  exact ⟨w t, hbounds t hi hj, hw t hi hj⟩

/-- The integer form of the signed row, before casting its entries to ℂ. -/
private def signedBlockEntry (n h d : ℕ) : ℤ :=
  if d = 0 then 0
  else if d ≤ h then 1
  else if n - h ≤ d then -1
  else 0

private theorem cFirstRow_eq_signedBlock (n h : ℕ) (d : Fin n) :
    cFirstRow n h d = (signedBlockEntry n h d.val : ℂ) := by
  simp only [cFirstRow, signedBlockEntry]
  split_ifs <;> norm_num

private def cSequenceIndex {n k : ℕ} (hd : 0 < n.gcd k) (i : Fin n) : Fin (n.gcd k) :=
  ⟨i.val % n.gcd k, Nat.mod_lt _ hd⟩

section CyclicConstancy

variable {n : ℕ} [NeZero n]

/-- A function on a nonempty finite cycle which is unchanged at every successor
is constant. -/
theorem fin_constant_of_eq_add_one {α : Type*} (f : Fin n → α)
    (h : ∀ i, f i = f (i + 1)) : ∀ i, f i = f 0 := by
  intro i
  have hstep : ∀ m (hm : m < n), f ⟨m, hm⟩ = f 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        intro hm
        have hm_lt : m < n := by omega
        have hsucc : (⟨m, hm_lt⟩ : Fin n) + 1 = ⟨m + 1, hm⟩ := by
          have hone : (1 : Fin n).val = 1 := by
            rw [Fin.val_one', Nat.mod_eq_of_lt]
            omega
          have hadd_lt : (⟨m, hm_lt⟩ : Fin n).val + (1 : Fin n).val < n := by
            rw [hone]
            exact hm
          apply Fin.ext
          rw [Fin.val_add_eq_of_add_lt hadd_lt]
          simp only [hone]
        rw [← hsucc, ← h ⟨m, hm_lt⟩]
        exact ih hm_lt
  exact hstep i.val i.isLt

end CyclicConstancy

section EqualEdgeNormalization

variable {n : ℕ} [NeZero n]
variable {B : Matrix (Fin n) (Fin n) ℂ}

/-- The hypothesis of Case 1 / Lemma 3.4: consecutive standard-cycle
biresidues agree. -/
def HasEqualStandardCycleEntries (B : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ i, B i (i + 1) = B (i + 1) ((i + 1) + 1)

theorem standardCycleEntry_eq_zero_entry
    (heq : HasEqualStandardCycleEntries B) :
    ∀ i, B i (i + 1) = B 0 (0 + 1) := by
  let f : Fin n → ℂ := fun i => B i (i + 1)
  apply fin_constant_of_eq_add_one f
  intro i
  exact heq i

/-- Normalize a matrix by the inverse of its first standard-cycle entry. -/
noncomputable def normalizeStandardCycle (B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun i j => (B 0 (0 + 1))⁻¹ * B i j

theorem normalizeStandardCycle_edge
    (hcycle : HasStandardSmoothableCycle B)
    (heq : HasEqualStandardCycleEntries B) (i : Fin n) :
    normalizeStandardCycle B i (i + 1) = 1 := by
  rw [normalizeStandardCycle, standardCycleEntry_eq_zero_entry heq i]
  exact inv_mul_cancel₀ (standardCycle_succ hcycle 0).2.1

theorem normalizeStandardCycle_isSkew (hB : IsSkewSymmetric B) :
    IsSkewSymmetric (normalizeStandardCycle B) := by
  apply Matrix.ext
  intro i j
  change (B 0 (0 + 1))⁻¹ * B j i = -((B 0 (0 + 1))⁻¹ * B i j)
  rw [skew_entry hB i j, mul_neg]

theorem normalizeStandardCycle_zeroRowSums (hrow : AllRowSum_C B) :
    AllRowSum_C (normalizeStandardCycle B) := by
  intro i
  change ∑ j, (B 0 (0 + 1))⁻¹ * B i j = 0
  have hi : ∑ j, B i j = 0 := hrow i
  rw [← Finset.mul_sum, hi, mul_zero]

theorem normalizeStandardCycle_hasStandardCycle
    (hcycle : HasStandardSmoothableCycle B) :
    HasStandardSmoothableCycle (normalizeStandardCycle B) := by
  intro i
  obtain ⟨hne, hentry, hangle⟩ := hcycle i
  have hscale : (B 0 (0 + 1))⁻¹ ≠ 0 :=
    inv_ne_zero (standardCycle_succ hcycle 0).2.1
  refine ⟨hne, mul_ne_zero hscale hentry, ?_⟩
  intro t hti htj
  obtain ⟨m, hm⟩ := hangle t hti htj
  refine ⟨m, ?_⟩
  dsimp only [normalizeStandardCycle]
  linear_combination (B 0 (0 + 1))⁻¹ * hm

theorem normalizeStandardCycle_projectivelyEquivalent
    (hcycle : HasStandardSmoothableCycle B) :
    ProjectivelyEquivalent B (normalizeStandardCycle B) :=
  ⟨Equiv.refl _, (B 0 (0 + 1))⁻¹,
    inv_ne_zero (standardCycle_succ hcycle 0).2.1, rfl⟩

end EqualEdgeNormalization

section NatDropWalk

variable {K : Type*} [Field K] [CharZero K]

/-- Algebraic replacement for the paper's order argument.  A finite walk in a
characteristic-zero field which starts at `1`, ends at `-1`, and whose drops
are natural numbers can only visit `1`, `0`, and `-1`. -/
theorem nat_drop_walk_values (L : ℕ) (a : ℕ → K)
    (hstart : a 0 = 1) (hend : a L = -1)
    (hstep : ∀ t, t < L → ∃ m : ℕ, a t - a (t + 1) = (m : K)) :
    ∀ t, t ≤ L → a t = 1 ∨ a t = 0 ∨ a t = -1 := by
  have hforward : ∀ t, t ≤ L → ∃ q : ℕ, a t = 1 - (q : K) := by
    intro t ht
    induction t with
    | zero => exact ⟨0, by simpa using hstart⟩
    | succ t ih =>
        have htL : t < L := by omega
        rcases ih (by omega) with ⟨q, hq⟩
        rcases hstep t htL with ⟨m, hm⟩
        refine ⟨q + m, ?_⟩
        rw [Nat.cast_add]
        linear_combination hq - hm
  have hbackward_aux : ∀ g t, t ≤ L → t + g = L →
      ∃ r : ℕ, a t = -1 + (r : K) := by
    intro g
    induction g with
    | zero =>
        intro t ht htg
        have ht_eq : t = L := by omega
        exact ⟨0, by simpa [ht_eq] using hend⟩
    | succ g ih =>
        intro t ht htg
        have htL : t < L := by omega
        have ht1 : t + 1 ≤ L := by omega
        have ht1g : t + 1 + g = L := by omega
        rcases ih (t + 1) ht1 ht1g with ⟨r, hr⟩
        rcases hstep t htL with ⟨m, hm⟩
        refine ⟨r + m, ?_⟩
        rw [Nat.cast_add]
        linear_combination hr + hm
  have hbackward : ∀ t, t ≤ L → ∃ r : ℕ, a t = -1 + (r : K) := by
    intro t ht
    exact hbackward_aux (L - t) t ht (Nat.add_sub_of_le ht)
  intro t ht
  rcases hforward t ht with ⟨q, hq⟩
  rcases hbackward t ht with ⟨r, hr⟩
  have hcast : ((q + r : ℕ) : K) = 2 := by
    rw [Nat.cast_add]
    linear_combination hq - hr
  have hnat : q + r = 2 := by exact_mod_cast hcast
  rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with rfl | rfl | rfl
  · left
    simpa using hq
  · right; left
    simpa using hq
  · right; right
    linear_combination hq

theorem nat_drop_walk_segment (L : ℕ) (a : ℕ → K)
    (hstep : ∀ t, t < L → ∃ m : ℕ, a t - a (t + 1) = (m : K))
    {s t : ℕ} (hst : s ≤ t) (htL : t ≤ L) :
    ∃ q : ℕ, a s - a t = (q : K) := by
  induction t generalizing s with
  | zero =>
      have hs : s = 0 := by omega
      exact ⟨0, by simp [hs]⟩
  | succ t ih =>
      by_cases hs : s = t + 1
      · exact ⟨0, by simp [hs]⟩
      · have hst' : s ≤ t := by omega
        have htlt : t < L := by omega
        rcases ih hst' (by omega) with ⟨q, hq⟩
        rcases hstep t htlt with ⟨m, hm⟩
        refine ⟨q + m, ?_⟩
        rw [Nat.cast_add]
        linear_combination hq + hm

theorem nat_drop_walk_one_downward (L : ℕ) (a : ℕ → K)
    (hvalues : ∀ t, t ≤ L → a t = 1 ∨ a t = 0 ∨ a t = -1)
    (hstep : ∀ t, t < L → ∃ m : ℕ, a t - a (t + 1) = (m : K))
    {s t : ℕ} (hst : s ≤ t) (htL : t ≤ L) (ht : a t = 1) :
    a s = 1 := by
  rcases nat_drop_walk_segment L a hstep hst htL with ⟨q, hq⟩
  rcases hvalues s (hst.trans htL) with hs | hs | hs
  · exact hs
  · rw [hs, ht] at hq
    have : (-(1 : K)) = (q : K) := by simpa using hq
    have hcast : (-(1 : ℤ)) = q := by exact_mod_cast this
    omega
  · rw [hs, ht] at hq
    have : (-(2 : K)) = (q : K) := by
      convert hq using 1 <;> norm_num
    have hcast : (-(2 : ℤ)) = q := by exact_mod_cast this
    omega

theorem nat_drop_walk_neg_one_upward (L : ℕ) (a : ℕ → K)
    (hvalues : ∀ t, t ≤ L → a t = 1 ∨ a t = 0 ∨ a t = -1)
    (hstep : ∀ t, t < L → ∃ m : ℕ, a t - a (t + 1) = (m : K))
    {s t : ℕ} (hst : s ≤ t) (htL : t ≤ L) (hs : a s = -1) :
    a t = -1 := by
  rcases nat_drop_walk_segment L a hstep hst htL with ⟨q, hq⟩
  rcases hvalues t htL with ht | ht | ht
  · rw [hs, ht] at hq
    have : (-(2 : K)) = (q : K) := by
      convert hq using 1 <;> norm_num
    have hcast : (-(2 : ℤ)) = q := by exact_mod_cast this
    omega
  · rw [hs, ht] at hq
    have : (-(1 : K)) = (q : K) := by simpa using hq
    have hcast : (-(1 : ℤ)) = q := by exact_mod_cast this
    omega
  · exact ht

/-- A natural-drop walk with zero total sum is a block of `1`s, followed by
zeros, followed by the same number of `-1`s. -/
theorem nat_drop_walk_block (L : ℕ) (a : ℕ → K)
    (hvalues : ∀ t, t ≤ L → a t = 1 ∨ a t = 0 ∨ a t = -1)
    (hstep : ∀ t, t < L → ∃ m : ℕ, a t - a (t + 1) = (m : K))
    (hstart : a 0 = 1) (hend : a L = -1)
    (hsum : ∑ t ∈ Finset.range (L + 1), a t = 0) :
    ∃ h : ℕ, 1 ≤ h ∧ 2 * h ≤ L + 1 ∧
      ∀ t, t ≤ L →
        a t = if t < h then 1 else if L + 1 - h ≤ t then -1 else 0 := by
  classical
  let P : Finset ℕ := (Finset.range (L + 1)).filter (fun t => a t = 1)
  let N : Finset ℕ := (Finset.range (L + 1)).filter (fun t => a t = -1)
  have hsum_count : (P.card : K) - (N.card : K) = 0 := by
    calc
      (P.card : K) - (N.card : K) =
          ∑ t ∈ Finset.range (L + 1),
            ((if a t = 1 then 1 else 0) - (if a t = -1 then 1 else 0) : K) := by
              simp [P, N, Finset.sum_sub_distrib]
      _ = ∑ t ∈ Finset.range (L + 1), a t := by
            apply Finset.sum_congr rfl
            intro t ht
            have htL : t ≤ L := by simp at ht; omega
            rcases hvalues t htL with h | h | h <;> simp [h] <;> norm_num
      _ = 0 := hsum
  have hcard : P.card = N.card := by
    have hcast : (P.card : K) = (N.card : K) := by linear_combination hsum_count
    exact_mod_cast hcast
  have hP_le : P.card ≤ L + 1 := by
    simpa [P] using Finset.card_le_card (Finset.filter_subset (fun t => a t = 1)
      (Finset.range (L + 1)))
  have hN_le : N.card ≤ L + 1 := by
    simpa [N] using Finset.card_le_card (Finset.filter_subset (fun t => a t = -1)
      (Finset.range (L + 1)))
  have hone_iff : ∀ t, t ≤ L → (a t = 1 ↔ t < P.card) := by
    intro t htL
    constructor
    · intro ht
      have hsub : Finset.range (t + 1) ⊆ P := by
        intro s hs
        have hst : s ≤ t := by simp at hs; omega
        have hsone := nat_drop_walk_one_downward L a hvalues hstep hst htL ht
        simp [P, hsone, hst.trans htL]
      have hcardle := Finset.card_le_card hsub
      simp only [Finset.card_range] at hcardle
      omega
    · intro htcard
      by_contra ht
      have hsub : P ⊆ Finset.range t := by
        intro s hs
        have hsdata := Finset.mem_filter.mp hs
        have hsL : s ≤ L := by
          have := Finset.mem_range.mp hsdata.1
          omega
        have hst : s < t := by
          by_contra hnot
          have hts : t ≤ s := by omega
          exact ht (nat_drop_walk_one_downward L a hvalues hstep hts hsL hsdata.2)
        exact Finset.mem_range.mpr hst
      have hcardle := Finset.card_le_card hsub
      simp only [Finset.card_range] at hcardle
      omega
  have hneg_iff : ∀ t, t ≤ L → (a t = -1 ↔ L + 1 - N.card ≤ t) := by
    intro t htL
    constructor
    · intro ht
      have hsub : Finset.Ico t (L + 1) ⊆ N := by
        intro s hs
        have hsdata := Finset.mem_Ico.mp hs
        have hsL : s ≤ L := by omega
        have hsneg := nat_drop_walk_neg_one_upward L a hvalues hstep hsdata.1 hsL ht
        simp [N, hsneg, hsL]
      have hcardle := Finset.card_le_card hsub
      simp only [Nat.card_Ico] at hcardle
      omega
    · intro hthreshold
      by_contra ht
      have hsub : N ⊆ Finset.Ico (t + 1) (L + 1) := by
        intro s hs
        have hsdata := Finset.mem_filter.mp hs
        have hsL : s ≤ L := by
          have := Finset.mem_range.mp hsdata.1
          omega
        have hts : ¬s ≤ t := by
          intro hst
          exact ht (nat_drop_walk_neg_one_upward L a hvalues hstep hst htL hsdata.2)
        simp
        omega
      have hcardle := Finset.card_le_card hsub
      simp only [Nat.card_Ico] at hcardle
      omega
  have hP_pos : 1 ≤ P.card := by
    have := (hone_iff 0 (by omega)).mp hstart
    omega
  have htwice : 2 * P.card ≤ L + 1 := by
    by_contra hnot
    let t := P.card - 1
    have htL : t ≤ L := by dsimp [t]; omega
    have htP : t < P.card := by dsimp [t]; omega
    have htN : L + 1 - N.card ≤ t := by rw [← hcard]; dsimp [t]; omega
    have hone := (hone_iff t htL).2 htP
    have hneg := (hneg_iff t htL).2 htN
    rw [hone] at hneg
    norm_num at hneg
  refine ⟨P.card, hP_pos, htwice, ?_⟩
  intro t htL
  split_ifs with htP htN
  · exact (hone_iff t htL).2 htP
  · exact (hneg_iff t htL).2 (by simpa [hcard] using htN)
  · rcases hvalues t htL with hone | hzero | hneg
    · exact (htP ((hone_iff t htL).1 hone)).elim
    · exact hzero
    · exact (htN (by simpa [hcard] using (hneg_iff t htL).1 hneg)).elim

end NatDropWalk

section NormalizedRowWalk

variable {n : ℕ} [NeZero n]
variable {A : Matrix (Fin n) (Fin n) ℂ}

/-- The residue class of a natural offset in the cyclic index type. -/
def cyclicNat (d : ℕ) : Fin n :=
  ⟨d % n, Nat.mod_lt _ (NeZero.pos n)⟩

theorem fin_natCast_val_of_lt (d : ℕ) (hd : d < n) :
    (cyclicNat (n := n) d).val = d := by
  exact Nat.mod_eq_of_lt hd

theorem fin_natCast_succ (d : ℕ) (hd : d + 1 < n) :
    cyclicNat (n := n) d + 1 = cyclicNat (n := n) (d + 1) := by
  apply Fin.ext
  have hd' : d < n := by omega
  have hdval := fin_natCast_val_of_lt (n := n) d hd'
  have hone : ((1 : Fin n) : ℕ) = 1 := by
    exact fin_natCast_val_of_lt (n := n) 1 (by omega)
  have hadd_lt : (cyclicNat (n := n) d).val + ((1 : Fin n) : ℕ) < n := by
    rw [hdval, hone]
    exact hd
  rw [Fin.val_add_eq_of_add_lt hadd_lt]
  rw [hdval, hone, fin_natCast_val_of_lt (n := n) (d + 1) hd]

theorem fin_add_natCast_ne_self (i : Fin n) (d : ℕ)
    (hdpos : 0 < d) (hd : d < n) :
    i ≠ i + cyclicNat (n := n) d := by
  intro h
  have hzero : (0 : Fin n) = cyclicNat (n := n) d := by
    apply add_left_cancel (a := i)
    simpa using h
  have hv := congrArg Fin.val hzero
  rw [Fin.val_zero, fin_natCast_val_of_lt (n := n) d hd] at hv
  omega

private theorem sum_cyclicNat_succ (hn : 2 ≤ n) (f : Fin n → ℂ) :
    ∑ t ∈ Finset.range (n - 1), f (cyclicNat (n := n) (t + 1)) =
      ∑ d ∈ (Finset.univ.erase (0 : Fin n)), f d := by
  classical
  apply Finset.sum_bij (fun t _ => cyclicNat (n := n) (t + 1))
  · intro t ht
    have htt : t + 1 < n := by simp at ht; omega
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    intro hz
    have hv := congrArg Fin.val hz
    rw [Fin.val_zero, fin_natCast_val_of_lt (n := n) (t + 1) htt] at hv
    omega
  · intro a ha b hb hab
    have ha' : a + 1 < n := by simp at ha; omega
    have hb' : b + 1 < n := by simp at hb; omega
    have hv := congrArg Fin.val hab
    rw [fin_natCast_val_of_lt (n := n) (a + 1) ha',
      fin_natCast_val_of_lt (n := n) (b + 1) hb'] at hv
    omega
  · intro d hd
    have hd0 : d ≠ 0 := (Finset.mem_erase.mp hd).1
    have hdpos : 0 < d.val := Fin.pos_iff_ne_zero.mpr hd0
    let t := d.val - 1
    have ht : t ∈ Finset.range (n - 1) := by
      simp only [Finset.mem_range]
      dsimp [t]
      omega
    refine ⟨t, ht, ?_⟩
    apply Fin.ext
    rw [fin_natCast_val_of_lt (n := n) (t + 1) (by dsimp [t]; omega)]
    dsimp [t]
    omega
  · intro t ht
    rfl

/-- An internal step of a normalized Case 1 row has coefficient `0`, `1`, or
`2`.  This is the cyclic row-walk form of Lemma 3.3. -/
theorem normalized_row_step
    (hn : 3 ≤ n) (hA : IsSkewSymmetric A) (hrow : AllRowSum_C A)
    (hcycle : HasStandardSmoothableCycle A)
    (hedge : ∀ l, A l (l + 1) = 1)
    (i : Fin n) (d : ℕ) (hdlo : 1 ≤ d) (hdhi : d + 1 < n) :
    ∃ m : ℕ, (m = 0 ∨ m = 1 ∨ m = 2) ∧
      A i (i + cyclicNat (n := n) d) -
        A i (i + cyclicNat (n := n) (d + 1)) = (m : ℂ) := by
  let l : Fin n := i + cyclicNat (n := n) d
  have hd : d < n := by omega
  have hil : i ≠ l := fin_add_natCast_ne_self i d (by omega) hd
  have hils : i ≠ l + 1 := by
    rw [show l + 1 = i + cyclicNat (n := n) (d + 1) by
      dsimp [l]
      rw [add_assoc, fin_natCast_succ d hdhi]]
    exact fin_add_natCast_ne_self i (d + 1) (by omega) hdhi
  rcases lemma3_3_angle_coefficient hA hrow (standardCycle_succ hcycle l) hil hils with
    ⟨m, hm, hdiff⟩
  refine ⟨m, hm, ?_⟩
  have hsucc : l + 1 = i + cyclicNat (n := n) (d + 1) := by
    dsimp [l]
    rw [add_assoc, fin_natCast_succ d hdhi]
  calc
    A i (i + cyclicNat (n := n) d) -
        A i (i + cyclicNat (n := n) (d + 1)) =
        A i l - A i (l + 1) := by rw [show i + cyclicNat (n := n) d = l by rfl, hsucc]
    _ = (m : ℂ) := by rw [hdiff, hedge l, mul_one]

/-- The two endpoints of every normalized Case 1 cyclic row are `1` and
`-1`. -/
theorem normalized_row_endpoints
    (hn : 3 ≤ n) (hA : IsSkewSymmetric A) (hedge : ∀ l, A l (l + 1) = 1)
    (i : Fin n) :
    A i (i + 1) = 1 ∧ A i (i - 1) = -1 := by
  refine ⟨hedge i, ?_⟩
  have him1 : i - 1 + 1 = i := by simp
  calc
    A i (i - 1) = -A (i - 1) i := by rw [skew_entry hA (i - 1) i]
    _ = -A (i - 1) (i - 1 + 1) := by rw [him1]
    _ = -1 := by rw [hedge (i - 1)]

/-- Every off-diagonal entry of a normalized Case 1 row is `1`, `0`, or
`-1`, exactly as asserted in the first paragraph of the paper's proof of
Lemma 3.4. -/
theorem normalized_row_values
    (hn : 3 ≤ n) (hA : IsSkewSymmetric A) (hrow : AllRowSum_C A)
    (hcycle : HasStandardSmoothableCycle A)
    (hedge : ∀ l, A l (l + 1) = 1)
    (i : Fin n) (d : ℕ) (hdlo : 1 ≤ d) (hdhi : d < n) :
    A i (i + cyclicNat (n := n) d) = 1 ∨
      A i (i + cyclicNat (n := n) d) = 0 ∨
      A i (i + cyclicNat (n := n) d) = -1 := by
  let L := n - 2
  let a : ℕ → ℂ := fun t => A i (i + cyclicNat (n := n) (t + 1))
  have hcyclic_one : cyclicNat (n := n) 1 = (1 : Fin n) := by
    apply Fin.ext
    rw [fin_natCast_val_of_lt (n := n) 1 (by omega)]
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hlastval : ((-1 : Fin n) : ℕ) = n - 1 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    simp
  have hcyclic_last : cyclicNat (n := n) (n - 1) = (-1 : Fin n) := by
    apply Fin.ext
    rw [fin_natCast_val_of_lt (n := n) (n - 1) (by omega), hlastval]
  have hstart : a 0 = 1 := by
    dsimp [a]
    rw [hcyclic_one, hedge i]
  have hend : a L = -1 := by
    have hL : L + 1 = n - 1 := by dsimp [L]; omega
    dsimp [a]
    rw [hL, hcyclic_last, ← sub_eq_add_neg]
    exact (normalized_row_endpoints hn hA hedge i).2
  have hstep : ∀ t, t < L → ∃ m : ℕ, a t - a (t + 1) = (m : ℂ) := by
    intro t ht
    have hdstep : t + 1 + 1 < n := by dsimp [L] at ht; omega
    rcases normalized_row_step hn hA hrow hcycle hedge i (t + 1) (by omega) hdstep with
      ⟨m, _, hm⟩
    refine ⟨m, ?_⟩
    simpa only [a, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hm
  have hwalk := nat_drop_walk_values L a hstart hend hstep
  have hindex : d - 1 ≤ L := by dsimp [L]; omega
  have hdback : d - 1 + 1 = d := by omega
  simpa only [a, hdback] using hwalk (d - 1) hindex

theorem normalized_row_offdiag_sum
    (hn : 3 ≤ n) (hA : IsSkewSymmetric A) (hrow : AllRowSum_C A) (i : Fin n) :
    ∑ t ∈ Finset.range (n - 1),
      A i (i + cyclicNat (n := n) (t + 1)) = 0 := by
  classical
  have hall : ∑ d : Fin n, A i (i + d) = 0 := by
    exact (Equiv.sum_comp (Equiv.addLeft i) (fun j => A i j)).trans (hrow i)
  have herase : ∑ d ∈ (Finset.univ.erase (0 : Fin n)), A i (i + d) = 0 := by
    have hsplit := Finset.sum_erase_eq_sub
      (s := (Finset.univ : Finset (Fin n))) (f := fun d => A i (i + d))
      (Finset.mem_univ (0 : Fin n))
    rw [hsplit, hall]
    simp [isSkew_diagonal hA i]
  rw [sum_cyclicNat_succ (by omega) (fun d => A i (i + d))]
  exact herase

/-- Literal signed-block form of every row in normalized Case 1. -/
theorem normalized_row_signedBlock
    (hn : 3 ≤ n) (hA : IsSkewSymmetric A) (hrow : AllRowSum_C A)
    (hcycle : HasStandardSmoothableCycle A)
    (hedge : ∀ l, A l (l + 1) = 1) (i : Fin n) :
    ∃ h : ℕ, 1 ≤ h ∧ 2 * h < n ∧
      ∀ d : ℕ, d < n →
        A i (i + cyclicNat (n := n) d) =
          ((signedBlockEntry n h d : ℤ) : ℂ) := by
  let L := n - 2
  let a : ℕ → ℂ := fun t => A i (i + cyclicNat (n := n) (t + 1))
  have hvalues : ∀ t, t ≤ L → a t = 1 ∨ a t = 0 ∨ a t = -1 := by
    intro t ht
    apply normalized_row_values hn hA hrow hcycle hedge i (t + 1) (by omega)
    dsimp [L] at ht
    omega
  have hstep : ∀ t, t < L → ∃ m : ℕ, a t - a (t + 1) = (m : ℂ) := by
    intro t ht
    have hdstep : t + 1 + 1 < n := by dsimp [L] at ht; omega
    rcases normalized_row_step hn hA hrow hcycle hedge i (t + 1) (by omega) hdstep with
      ⟨m, _, hm⟩
    refine ⟨m, ?_⟩
    simpa only [a, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hm
  have hstart' : a 0 = 1 := by
    dsimp [a]
    have hcyclic_one : cyclicNat (n := n) 1 = (1 : Fin n) := by
      apply Fin.ext
      rw [fin_natCast_val_of_lt (n := n) 1 (by omega)]
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    rw [hcyclic_one, hedge i]
  have hend : a L = -1 := by
    have hlastval : ((-1 : Fin n) : ℕ) = n - 1 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
      simp
    have hcyclic_last : cyclicNat (n := n) (n - 1) = (-1 : Fin n) := by
      apply Fin.ext
      rw [fin_natCast_val_of_lt (n := n) (n - 1) (by omega), hlastval]
    have hL : L + 1 = n - 1 := by dsimp [L]; omega
    dsimp [a]
    rw [hL, hcyclic_last, ← sub_eq_add_neg]
    exact (normalized_row_endpoints hn hA hedge i).2
  have hsum : ∑ t ∈ Finset.range (L + 1), a t = 0 := by
    have hL : L + 1 = n - 1 := by dsimp [L]; omega
    simpa only [a, hL] using normalized_row_offdiag_sum hn hA hrow i
  rcases nat_drop_walk_block L a hvalues hstep hstart' hend hsum with
    ⟨h, hhpos, hbound, hblock⟩
  refine ⟨h, hhpos, by dsimp [L] at hbound; omega, ?_⟩
  intro d hd
  by_cases hd0 : d = 0
  · subst d
    simp [signedBlockEntry, isSkew_diagonal hA i, cyclicNat]
  · have hdlo : 1 ≤ d := by omega
    have htL : d - 1 ≤ L := by dsimp [L]; omega
    have hdback : d - 1 + 1 = d := by omega
    have hb := hblock (d - 1) htL
    simp only [a, hdback] at hb
    rw [signedBlockEntry, ite_eq_right hd0]
    by_cases hone : d ≤ h
    · rw [ite_eq_left hone]
      rw [ite_eq_left (by omega)] at hb
      exact_mod_cast hb
    · rw [ite_eq_right hone]
      by_cases hneg : n - h ≤ d
      · rw [ite_eq_left hneg]
        rw [ite_eq_right (by omega), ite_eq_left (by dsimp [L]; omega)] at hb
        exact_mod_cast hb
      · rw [ite_eq_right hneg]
        rw [ite_eq_right (by omega), ite_eq_right (by dsimp [L]; omega)] at hb
        exact_mod_cast hb

/-- A single radius profile simultaneously representing all normalized rows. -/
theorem normalized_signedBlock_rows
    (hn : 3 ≤ n) (hA : IsSkewSymmetric A) (hrow : AllRowSum_C A)
    (hcycle : HasStandardSmoothableCycle A)
    (hedge : ∀ l, A l (l + 1) = 1) :
    ∃ h : Fin n → ℕ, ∀ i,
      1 ≤ h i ∧ 2 * h i < n ∧
        ∀ d : ℕ, d < n →
          A i (i + cyclicNat (n := n) d) =
            ((signedBlockEntry n (h i) d : ℤ) : ℂ) := by
  classical
  choose h hh using fun i => normalized_row_signedBlock hn hA hrow hcycle hedge i
  exact ⟨h, hh⟩

/-- Across a normalized standard edge, the next row minus the current row is
a natural coefficient at every third vertex. -/
theorem normalized_adjacent_row_difference
    (hn : 3 ≤ n) (hA : IsSkewSymmetric A) (hrow : AllRowSum_C A)
    (hcycle : HasStandardSmoothableCycle A)
    (hedge : ∀ l, A l (l + 1) = 1)
    (i k : Fin n) (hki : k ≠ i) (hkis : k ≠ i + 1) :
    ∃ m : ℕ, (m = 0 ∨ m = 1 ∨ m = 2) ∧
      A (i + 1) k - A i k = (m : ℂ) := by
  rcases lemma3_3_angle_coefficient hA hrow (standardCycle_succ hcycle i) hki hkis with
    ⟨m, hm, hdiff⟩
  refine ⟨m, hm, ?_⟩
  calc
    A (i + 1) k - A i k = A k i - A k (i + 1) := by
      rw [skew_entry hA k (i + 1), skew_entry hA k i]
      ring
    _ = (m : ℂ) := by rw [hdiff, hedge i, mul_one]

private theorem cyclicNat_complement (r : ℕ) (hrpos : 0 < r) (hrn : r < n) :
    cyclicNat (n := n) (n - r) = -cyclicNat (n := n) r := by
  apply add_left_cancel (a := cyclicNat (n := n) r)
  rw [add_neg_cancel, add_comm]
  apply Fin.ext
  have hrval := fin_natCast_val_of_lt (n := n) r hrn
  have hnr : n - r < n := by omega
  have hcompval := fin_natCast_val_of_lt (n := n) (n - r) hnr
  rw [Fin.val_add_eq_ite, hrval, hcompval]
  simp only [Fin.val_zero]
  split <;> omega

/-- Claim 2 in the proof of Lemma 3.4: a row radius propagates both forward
and backward by its own cyclic offset. -/
theorem signedBlock_radius_propagation
    (hA : IsSkewSymmetric A) (h : Fin n → ℕ)
    (hh : ∀ i, 1 ≤ h i ∧ 2 * h i < n ∧
      ∀ d : ℕ, d < n →
        A i (i + cyclicNat (n := n) d) =
          ((signedBlockEntry n (h i) d : ℤ) : ℂ)) (i : Fin n) :
    h i ≤ h (i + cyclicNat (n := n) (h i)) ∧
      h i ≤ h (i - cyclicNat (n := n) (h i)) := by
  let r := h i
  change r ≤ h (i + cyclicNat (n := n) r) ∧
    r ≤ h (i - cyclicNat (n := n) r)
  have hrpos : 0 < r := by have := (hh i).1; dsimp [r]; omega
  have htwor : 2 * r < n := by simpa only [r] using (hh i).2.1
  have hrn : r < n := by omega
  have hcompn : n - r < n := by omega
  have hfront : A i (i + cyclicNat (n := n) r) = 1 := by
    rw [hh i |>.2.2 r hrn]
    change ((signedBlockEntry n r r : ℤ) : ℂ) = 1
    simp [signedBlockEntry, hrpos.ne']
  constructor
  · let j := i + cyclicNat (n := n) r
    have hji : A j i = -1 := by
      dsimp [j]
      rw [skew_entry hA i (i + cyclicNat (n := n) r), hfront]
    have hbackidx : j + cyclicNat (n := n) (n - r) = i := by
      dsimp [j]
      rw [cyclicNat_complement r hrpos hrn, add_assoc, add_neg_cancel, add_zero]
    have hjentry := hh j |>.2.2 (n - r) hcompn
    rw [hbackidx] at hjentry
    change r ≤ h j
    by_contra hnot
    have hjlt : h j < r := by omega
    have hjn : h j < n := by have := (hh j).2.1; omega
    have hd0 : n - r ≠ 0 := by omega
    have hdle : ¬n - r ≤ h j := by omega
    have hneg : ¬n - h j ≤ n - r := by omega
    simp [signedBlockEntry, hd0, hdle, hneg] at hjentry
    rw [hjentry] at hji
    norm_num at hji
  · let j := i - cyclicNat (n := n) r
    have hbackidx : i + cyclicNat (n := n) (n - r) = j := by
      dsimp [j]
      rw [cyclicNat_complement r hrpos hrn, sub_eq_add_neg]
    have hij : A i j = -1 := by
      rw [← hbackidx, hh i |>.2.2 (n - r) hcompn]
      change ((signedBlockEntry n r (n - r) : ℤ) : ℂ) = -1
      have hd0 : n - r ≠ 0 := by omega
      have hdle : ¬n - r ≤ r := by omega
      have hneg : n - r ≤ n - r := le_rfl
      simp [signedBlockEntry, hd0, hdle, hneg]
    have hji : A j i = 1 := by
      rw [skew_entry hA i j, hij]
      norm_num
    have hfrontidx : j + cyclicNat (n := n) r = i := by
      dsimp [j]
      exact sub_add_cancel i (cyclicNat (n := n) r)
    have hjentry := hh j |>.2.2 r hrn
    rw [hfrontidx] at hjentry
    change r ≤ h j
    by_contra hnot
    have hjlt : h j < r := by omega
    have hjn : h j < n := by have := (hh j).2.1; omega
    have hdle : ¬r ≤ h j := by omega
    have hneg : ¬n - h j ≤ r := by omega
    simp [signedBlockEntry, hrpos.ne', hdle, hneg] at hjentry
    rw [hjentry] at hji
    norm_num at hji

/-- Claim 1 in the proof of Lemma 3.4: consecutive row radii differ by at
most one. -/
theorem signedBlock_radius_adjacent
    (hn : 3 ≤ n) (hA : IsSkewSymmetric A) (hrow : AllRowSum_C A)
    (hcycle : HasStandardSmoothableCycle A)
    (hedge : ∀ l, A l (l + 1) = 1)
    (h : Fin n → ℕ)
    (hh : ∀ i, 1 ≤ h i ∧ 2 * h i < n ∧
      ∀ d : ℕ, d < n →
        A i (i + cyclicNat (n := n) d) =
          ((signedBlockEntry n (h i) d : ℤ) : ℂ)) (i : Fin n) :
    h i ≤ h (i + 1) + 1 ∧ h (i + 1) ≤ h i + 1 := by
  let r := h i
  let s := h (i + 1)
  change r ≤ s + 1 ∧ s ≤ r + 1
  have hrpos : 0 < r := by have := (hh i).1; dsimp [r]; omega
  have hspos : 0 < s := by have := (hh (i + 1)).1; dsimp [s]; omega
  have htwor : 2 * r < n := by simpa only [r] using (hh i).2.1
  have htwos : 2 * s < n := by simpa only [s] using (hh (i + 1)).2.1
  have hrn : r < n := by omega
  have hsn : s < n := by omega
  constructor
  · by_contra hnot
    have hr2 : 2 ≤ r := by omega
    let k := i + cyclicNat (n := n) r
    have hki : k ≠ i := by
      exact Ne.symm (fin_add_natCast_ne_self i r hrpos hrn)
    have hkform : k = (i + 1) + cyclicNat (n := n) (r - 1) := by
      dsimp [k]
      have hsuc := fin_natCast_succ (n := n) (r - 1) (by omega)
      calc
        i + cyclicNat (n := n) r = i + cyclicNat (n := n) (r - 1 + 1) := by
          congr 2 <;> omega
        _ = i + (cyclicNat (n := n) (r - 1) + 1) := by rw [hsuc]
        _ = (i + 1) + cyclicNat (n := n) (r - 1) := by ac_rfl
    have hkis : k ≠ i + 1 := by
      rw [hkform]
      exact Ne.symm (fin_add_natCast_ne_self (i + 1) (r - 1) (by omega) (by omega))
    rcases normalized_adjacent_row_difference hn hA hrow hcycle hedge i k hki hkis with
      ⟨m, _, hm⟩
    have hcurrent : A i k = 1 := by
      dsimp [k]
      rw [hh i |>.2.2 r hrn]
      change ((signedBlockEntry n r r : ℤ) : ℂ) = 1
      simp [signedBlockEntry, hrpos.ne']
    have hnext : A (i + 1) k = 0 := by
      rw [hkform, hh (i + 1) |>.2.2 (r - 1) (by omega)]
      change ((signedBlockEntry n s (r - 1) : ℤ) : ℂ) = 0
      have hd0 : r - 1 ≠ 0 := by omega
      have hdle : ¬r - 1 ≤ s := by omega
      have hneg : ¬n - s ≤ r - 1 := by omega
      simp [signedBlockEntry, hd0, hdle, hneg]
    rw [hnext, hcurrent] at hm
    have hz : ((m + 1 : ℕ) : ℂ) = 0 := by
      rw [Nat.cast_add, Nat.cast_one]
      linear_combination -hm
    have hnat : m + 1 = 0 := by exact_mod_cast hz
    omega
  · by_contra hnot
    have hs2 : 2 ≤ s := by omega
    let d := n - s
    have hdpos : 0 < d := by dsimp [d]; omega
    have hdn : d < n := by dsimp [d]; omega
    have hd1n : d + 1 < n := by dsimp [d]; omega
    let k := (i + 1) + cyclicNat (n := n) d
    have hkis : k ≠ i + 1 := by
      exact Ne.symm (fin_add_natCast_ne_self (i + 1) d hdpos hdn)
    have hkform : k = i + cyclicNat (n := n) (d + 1) := by
      dsimp [k]
      calc
        (i + 1) + cyclicNat (n := n) d =
            i + (cyclicNat (n := n) d + 1) := by ac_rfl
        _ = i + cyclicNat (n := n) (d + 1) := by
          rw [fin_natCast_succ d hd1n]
    have hki : k ≠ i := by
      rw [hkform]
      exact Ne.symm (fin_add_natCast_ne_self i (d + 1) (by omega) hd1n)
    rcases normalized_adjacent_row_difference hn hA hrow hcycle hedge i k hki hkis with
      ⟨m, _, hm⟩
    have hnext : A (i + 1) k = -1 := by
      dsimp [k]
      rw [hh (i + 1) |>.2.2 d hdn]
      change ((signedBlockEntry n s d : ℤ) : ℂ) = -1
      have hd0 : d ≠ 0 := by omega
      have hdle : ¬d ≤ s := by dsimp [d]; omega
      have hneg : n - s ≤ d := by simp [d]
      simp [signedBlockEntry, hd0, hdle, hneg]
    have hcurrent : A i k = 0 := by
      rw [hkform, hh i |>.2.2 (d + 1) hd1n]
      change ((signedBlockEntry n r (d + 1) : ℤ) : ℂ) = 0
      have hd0 : d + 1 ≠ 0 := by omega
      have hdle : ¬d + 1 ≤ r := by dsimp [d]; omega
      have hneg : ¬n - r ≤ d + 1 := by dsimp [d]; omega
      simp [signedBlockEntry, hd0, hdle, hneg]
    rw [hnext, hcurrent] at hm
    have hz : ((m + 1 : ℕ) : ℂ) = 0 := by
      rw [Nat.cast_add, Nat.cast_one]
      linear_combination -hm
    have hnat : m + 1 = 0 := by exact_mod_cast hz
    omega

end NormalizedRowWalk

section IntegerRadiusProfiles

/-- The global combinatorial argument in Lemma 3.4, expressed on the periodic
integer lift of the cyclic radius profile. -/
theorem integer_radius_profile_classification
    (n k : ℕ) (H : ℤ → ℕ) (z₀ : ℤ)
    (hnpos : 0 < n) (hkpos : 0 < k)
    (hperiod : Function.Periodic H (n : ℤ))
    (hupper : ∀ z, H z ≤ k) (hmax : H z₀ = k)
    (hadj : ∀ z, H z ≤ H (z + 1) + 1)
    (hforward : ∀ z, H z ≤ H (z + (H z : ℤ)))
    (hbackward : ∀ z, H z ≤ H (z - (H z : ℤ))) :
    (∀ z, H z = k ∨ H z = k - 1) ∧
      Function.Periodic (fun z => H z = k) (n.gcd k : ℤ) := by
  let P : ℤ → Prop := fun z => H z = k
  have hpN : Function.Periodic P (n : ℤ) := by
    intro z
    apply propext
    rw [show P (z + n) = (H (z + n) = k) by rfl, hperiod z]
  have hpK : Function.Periodic P (k : ℤ) := by
    intro z
    apply propext
    constructor
    · intro hzk
      have hb := hbackward (z + k)
      have hzle : k ≤ H z := by
        rw [show H (z + k) = k from hzk] at hb
        simpa using hb
      exact le_antisymm (hupper z) hzle
    · intro hz
      have hf := hforward z
      rw [hz] at hf
      exact le_antisymm (hupper (z + k)) hf
  have hpD : Function.Periodic P (n.gcd k : ℤ) := by
    have hsum := (hpN.int_mul (Nat.gcdA n k)).add_period
      (hpK.int_mul (Nat.gcdB n k))
    rw [Nat.gcd_eq_gcd_ab] at ⊢
    simpa [mul_comm] using hsum
  have hkD : n.gcd k ∣ k := Nat.gcd_dvd_right n k
  let d := n.gcd k
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_left k hnpos
  have hclasses : ∀ q : ℕ, ∀ a : ℤ,
      k - 1 ≤ H (z₀ + (q : ℤ) + a * d) := by
    intro q
    induction q with
    | zero =>
        intro a
        have hp := (hpD.zsmul a) z₀
        have hp0 : P z₀ := hmax
        have : P (z₀ + a * d) := by
          have : P (z₀ + a * (n.gcd k : ℤ)) := by
            have hp' : P (z₀ + a * (n.gcd k : ℤ)) = P z₀ := by
              simpa [zsmul_eq_mul] using hp
            rw [hp']
            exact hp0
          simpa [d] using this
        have hval : H (z₀ + a * d) = k := this
        simpa using (show k - 1 ≤ H (z₀ + a * d) by omega)
    | succ q ih =>
        intro a
        let x : ℤ := z₀ + (q : ℤ) + a * d
        have hxlow : k - 1 ≤ H x := ih a
        have hxup : H x ≤ k := hupper x
        have hxcase : H x = k ∨ H x = k - 1 := by omega
        have htarget : z₀ + ((q + 1 : ℕ) : ℤ) + a * d = x + 1 := by
          dsimp [x]
          push_cast
          ring
        rw [htarget]
        rcases hxcase with hx | hx
        · have := hadj x
          rw [hx] at this
          omega
        · let b : ℤ := a + (k / d : ℕ)
          have hkfact : d * (k / d) = k := Nat.mul_div_cancel' hkD
          have hkfactZ : (d : ℤ) * ((k / d : ℕ) : ℤ) = (k : ℤ) := by
            exact_mod_cast hkfact
          have hkfactZ' : (d : ℤ) * ((k : ℤ) / (d : ℤ)) = (k : ℤ) := by
            rw [← Int.natCast_div]
            exact hkfactZ
          have hxkform : x + k = z₀ + (q : ℤ) + b * d := by
            calc
              x + k = z₀ + (q : ℤ) + a * d +
                  (d : ℤ) * ((k / d : ℕ) : ℤ) := by
                    dsimp [x]
                    rw [hkfactZ']
              _ = z₀ + (q : ℤ) + b * d := by
                    dsimp [b]
                    ring
          have hxklow : k - 1 ≤ H (x + k) := by
            rw [hxkform]
            exact ih b
          have hxkup : H (x + k) ≤ k := hupper (x + k)
          have hxkcase : H (x + k) = k ∨ H (x + k) = k - 1 := by omega
          have hxk : H (x + k) = k - 1 := by
            rcases hxkcase with hxkmax | hxkminus
            · have := (show P (x + k) from hxkmax)
              have hp := hpK x
              rw [hp] at this
              have hxne : H x ≠ k := by omega
              exact (hxne this).elim
            · exact hxkminus
          have hb := hbackward (x + k)
          rw [hxk] at hb
          have hindex : x + k - ((k - 1 : ℕ) : ℤ) = x + 1 := by
            push_cast
            omega
          rw [hindex] at hb
          omega
  refine ⟨?_, hpD⟩
  intro z
  let q : ℕ := (z - z₀).emod n |>.toNat
  let a : ℤ := (z - z₀).ediv n
  have hdecomp : z = z₀ + q + a * n := by
    have hzdiv := Int.emod_add_mul_ediv (z - z₀) n
    have hqnonneg : 0 ≤ (z - z₀).emod n := Int.emod_nonneg _ (by omega)
    have hqcast : ((q : ℕ) : ℤ) = (z - z₀).emod n := by
      dsimp [q]
      rw [Int.toNat_of_nonneg hqnonneg]
    calc
      z = z₀ + (z - z₀) := by ring
      _ = z₀ + ((z - z₀).emod n + n * (z - z₀).ediv n) := by
        congr 1
        exact hzdiv.symm
      _ = z₀ + q + a * n := by
        rw [← hqcast]
        dsimp [a]
        ring
  have hnD : d ∣ n := Nat.gcd_dvd_left n k
  obtain ⟨c, hc⟩ := hnD
  have hform : z = z₀ + q + (a * c) * d := by
    rw [hdecomp, hc]
    push_cast
    ring
  have hzlow : k - 1 ≤ H z := by
    rw [hform]
    exact hclasses q (a * c)
  have hzup := hupper z
  omega

end IntegerRadiusProfiles

section ClassifiedNormalizedRows

variable {n : ℕ} [NeZero n]
variable {A : Matrix (Fin n) (Fin n) ℂ}

/-- The residue class of an integer in the cyclic index type. -/
private def cyclicInt (z : ℤ) : Fin n :=
  (ZMod.finEquiv n).symm (Int.cast z)

private theorem cyclicInt_natCast (r : ℕ) :
    cyclicInt (n := n) r = cyclicNat (n := n) r := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl

private theorem cyclicInt_add_period (z : ℤ) :
    cyclicInt (n := n) (z + n) = cyclicInt (n := n) z := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
      apply Fin.ext
      simp [cyclicInt, ZMod.finEquiv]

private theorem intCast_add_nat (z : ℤ) (r : ℕ) :
    cyclicInt (n := n) (z + r) =
      cyclicInt (n := n) z + cyclicNat (n := n) r := by
  calc
    cyclicInt (n := n) (z + r) =
        cyclicInt (n := n) z + cyclicInt (n := n) r := by
          cases n with
          | zero => exact (NeZero.ne 0 rfl).elim
          | succ n => simp [cyclicInt, ZMod.finEquiv, Int.cast_add]
    _ = cyclicInt (n := n) z + cyclicNat (n := n) r := by
      rw [cyclicInt_natCast]

private theorem intCast_sub_nat (z : ℤ) (r : ℕ) :
    cyclicInt (n := n) (z - r) =
      cyclicInt (n := n) z - cyclicNat (n := n) r := by
  calc
    cyclicInt (n := n) (z - r) =
        cyclicInt (n := n) z - cyclicInt (n := n) r := by
          cases n with
          | zero => exact (NeZero.ne 0 rfl).elim
          | succ n => simp [cyclicInt, ZMod.finEquiv, Int.cast_sub]
    _ = cyclicInt (n := n) z - cyclicNat (n := n) r := by
      rw [cyclicInt_natCast]

private theorem cyclicInt_val (i : Fin n) : cyclicInt (n := n) i.val = i := by
  rw [cyclicInt_natCast]
  apply Fin.ext
  rw [fin_natCast_val_of_lt (n := n) i.val i.isLt]

/-- The complete radius data extracted from normalized Case 1 rows. -/
theorem normalized_radius_classification_data
    (hn : 3 ≤ n) (hA : IsSkewSymmetric A) (hrow : AllRowSum_C A)
    (hcycle : HasStandardSmoothableCycle A)
    (hedge : ∀ l, A l (l + 1) = 1) :
    ∃ (h : Fin n → ℕ) (k : ℕ),
      1 ≤ k ∧ 2 * k < n ∧
      (∀ i, 1 ≤ h i ∧ 2 * h i < n ∧
        ∀ d : ℕ, d < n →
          A i (i + cyclicNat (n := n) d) =
            ((signedBlockEntry n (h i) d : ℤ) : ℂ)) ∧
      (∀ i, h i = k ∨ h i = k - 1) ∧
      Function.Periodic (fun z : ℤ => h (cyclicInt (n := n) z) = k)
        (n.gcd k : ℤ) := by
  classical
  rcases normalized_signedBlock_rows hn hA hrow hcycle hedge with ⟨h, hh⟩
  let k := Finset.univ.sup h
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup (s := Finset.univ)
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin n)).Nonempty) h
  have hupper : ∀ i, h i ≤ k := by
    intro i
    exact Finset.le_sup (f := h) (Finset.mem_univ i)
  have hkpos : 0 < k := by
    have := (hh i₀).1
    have hk_eq : k = h i₀ := hi₀
    rw [hk_eq]
    omega
  have htwok : 2 * k < n := by
    have hk_eq : k = h i₀ := hi₀
    rw [hk_eq]
    exact (hh i₀).2.1
  let H : ℤ → ℕ := fun z => h (cyclicInt (n := n) z)
  have hHperiod : Function.Periodic H (n : ℤ) := by
    intro z
    dsimp [H]
    rw [cyclicInt_add_period]
  have hHadj : ∀ z, H z ≤ H (z + 1) + 1 := by
    intro z
    have ha := (signedBlock_radius_adjacent hn hA hrow hcycle hedge h hh
      (cyclicInt (n := n) z)).1
    dsimp [H]
    have hone : cyclicNat (n := n) 1 = (1 : Fin n) := by
      apply Fin.ext
      rw [fin_natCast_val_of_lt (n := n) 1 (by omega)]
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    have hz1 := intCast_add_nat (n := n) z 1
    rw [hone] at hz1
    norm_num at hz1
    rw [hz1]
    exact ha
  have hHforward : ∀ z, H z ≤ H (z + (H z : ℤ)) := by
    intro z
    have hp := (signedBlock_radius_propagation hA h hh (cyclicInt (n := n) z)).1
    dsimp [H] at hp ⊢
    rw [intCast_add_nat]
    exact hp
  have hHbackward : ∀ z, H z ≤ H (z - (H z : ℤ)) := by
    intro z
    have hp := (signedBlock_radius_propagation hA h hh (cyclicInt (n := n) z)).2
    dsimp [H] at hp ⊢
    rw [intCast_sub_nat]
    exact hp
  rcases integer_radius_profile_classification n k H i₀.val (by omega) hkpos hHperiod
      (fun z => hupper (cyclicInt (n := n) z))
      (by simpa [H, cyclicInt_val] using hi₀.symm) hHadj hHforward
      hHbackward with ⟨hvals, hper⟩
  refine ⟨h, k, by omega, htwok, hh, ?_, hper⟩
  intro i
  simpa [H, cyclicInt_val] using hvals i.val

/-- Normalized Case 1 is literally a corrected `C`-family matrix. -/
theorem normalized_equal_edges_eq_cMatrixI
    {C : Matrix (Fin n) (Fin n) ℂ}
    (hn : 3 ≤ n) (hC : IsSkewSymmetric C) (hrow : AllRowSum_C C)
    (hcycle : HasStandardSmoothableCycle C)
    (hedge : ∀ l, C l (l + 1) = 1) :
    ∃ (k : ℕ) (hd : 0 < n.gcd k) (I : Fin (n.gcd k) → Bool),
      ValidC n k ∧ (∀ a, 0 < k - (I a).toNat) ∧
        C = cMatrixI n k hd I := by
  classical
  rcases normalized_radius_classification_data hn hC hrow hcycle hedge with
    ⟨h, k, hk, hkn, hrows, hvals, hper⟩
  have hd : 0 < n.gcd k := Nat.gcd_pos_of_pos_right n (by omega)
  let I : Fin (n.gcd k) → Bool := fun a => decide (h (cyclicNat (n := n) a.val) ≠ k)
  let p : ℕ → Prop := fun t => h (cyclicNat (n := n) t) = k
  have hp : Function.Periodic p (n.gcd k) := by
    intro t
    apply propext
    have hz := hper t
    change h (cyclicNat (n := n) (t + n.gcd k)) = k ↔
      h (cyclicNat (n := n) t) = k
    rw [← cyclicInt_natCast (n := n) (t + n.gcd k),
      ← cyclicInt_natCast (n := n) t]
    norm_num
    exact eq_iff_iff.mp hz
  have hheight : ∀ i : Fin n,
      h i = k - (I (cSequenceIndex hd i)).toNat := by
    intro i
    have hcycval : cyclicNat (n := n) i.val = i := by
      apply Fin.ext
      rw [fin_natCast_val_of_lt (n := n) i.val i.isLt]
    have hmap := hp.map_mod_nat i.val
    have hiff : h (cyclicNat (n := n) (i.val % n.gcd k)) = k ↔ h i = k := by
      change p (i.val % n.gcd k) ↔ h i = k
      rw [hmap]
      simp only [p, hcycval]
    by_cases himax : h i = k
    · have hrep : h (cyclicNat (n := n) (i.val % n.gcd k)) = k := hiff.mpr himax
      simp [I, cSequenceIndex, hrep, himax]
    · have himinus : h i = k - 1 := (hvals i).resolve_left himax
      have hrep : h (cyclicNat (n := n) (i.val % n.gcd k)) ≠ k := by
        exact fun hmax => himax (hiff.mp hmax)
      simp [I, cSequenceIndex, hrep, himinus]
  have hpositive : ∀ a, 0 < k - (I a).toNat := by
    intro a
    let i : Fin n := cyclicNat (n := n) a.val
    have hi := (hrows i).1
    have hindex : cSequenceIndex hd i = a := by
      apply Fin.ext
      simp only [cSequenceIndex]
      have haval : i.val = a.val := by
        dsimp [i]
        rw [fin_natCast_val_of_lt (n := n) a.val]
        exact lt_of_lt_of_le a.isLt (Nat.gcd_le_left k (by omega))
      rw [haval, Nat.mod_eq_of_lt a.isLt]
    have := hheight i
    rw [hindex] at this
    omega
  refine ⟨k, hd, I, ⟨hk, hn, hkn⟩, hpositive, ?_⟩
  ext i j
  let d := (j - i).val
  have hdn : d < n := (j - i).isLt
  have hdist : cyclicNat (n := n) d = j - i := by
    apply Fin.ext
    rw [fin_natCast_val_of_lt (n := n) d hdn]
  have hreconstruct : i + cyclicNat (n := n) d = j := by
    rw [hdist]
    simp
  have hentry := (hrows i).2.2 d hdn
  rw [hreconstruct] at hentry
  rw [cMatrixI_apply_sub, cFirstRow_eq_signedBlock]
  change C i j = (signedBlockEntry n (k - (I (cSequenceIndex hd i)).toNat) d : ℂ)
  rw [← hheight i]
  exact hentry

/-- Lemma 3.4 of the paper, with the corrected `C`-family nondegeneracy made
explicit. -/
theorem lemma3_4
    {B : Matrix (Fin n) (Fin n) ℂ}
    (hn : 3 ≤ n) (hB : IsSkewSymmetric B) (hrow : AllRowSum_C B)
    (hcycle : HasStandardSmoothableCycle B)
    (heq : HasEqualStandardCycleEntries B) :
    ∃ (k : ℕ) (hd : 0 < n.gcd k) (I : Fin (n.gcd k) → Bool),
      ValidC n k ∧ (∀ a, 0 < k - (I a).toNat) ∧
        ProjectivelyEquivalent B (cMatrixI n k hd I) := by
  let A := normalizeStandardCycle B
  have hA : IsSkewSymmetric A := normalizeStandardCycle_isSkew hB
  have hArow : AllRowSum_C A := normalizeStandardCycle_zeroRowSums hrow
  have hAcycle : HasStandardSmoothableCycle A :=
    normalizeStandardCycle_hasStandardCycle hcycle
  have hAedge : ∀ i, A i (i + 1) = 1 :=
    normalizeStandardCycle_edge hcycle heq
  rcases normalized_equal_edges_eq_cMatrixI hn hA hArow hAcycle hAedge with
    ⟨k, hd, I, hvalid, hpositive, hEq⟩
  refine ⟨k, hd, I, hvalid, hpositive, ?_⟩
  rw [← hEq]
  exact normalizeStandardCycle_projectivelyEquivalent hcycle

end ClassifiedNormalizedRows

end SkewMatrixGraph
