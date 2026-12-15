module

public import Mathlib

open scoped BigOperators

namespace MaximalLogarithmicDivisorDispersion

private theorem sum_real_constant {α : Type*} (s : Finset α) (r : ℝ) :
    (∑ _p ∈ s, r) = (s.card : ℝ) * r := by
  simp [nsmul_eq_mul]

theorem replacement_bound {α : Type*} [DecidableEq α]
    (P pool : Finset α) (b cost reward : α → ℝ)
    {L h c loss : ℝ} (hc : 0 < c) (hch : c ≤ h)
    (hb : ∀ p ∈ P, c ≤ b p)
    (hbudget : (∑ p ∈ P, b p) ≤ L)
    (hpool : 2 * (L / c) ≤ (pool.card : ℝ))
    (hcost : ∀ q ∈ pool, cost q ≤ h)
    (hreplace : ∀ S : Finset α, S ⊆ P → ∀ Q : Finset α, Q ⊆ pool \ P →
      (∑ q ∈ Q, cost q) ≤ (∑ p ∈ S, b p) →
      (Q.card : ℝ) * c ≤ loss + (∑ p ∈ S, reward p)) :
    (∑ p ∈ P, max 0 (b p - (h / c) * reward p)) ≤ h * (1 + loss / c) := by
  classical
  have hh : 0 < h := lt_of_lt_of_le hc hch
  have hb_nonneg : ∀ p ∈ P, 0 ≤ b p := fun p hp => hc.le.trans (hb p hp)
  have hPmul : (P.card : ℝ) * c ≤ L := by
    calc
      (P.card : ℝ) * c = (∑ p ∈ P, c) := (sum_real_constant P c).symm
      _ ≤ (∑ p ∈ P, b p) := Finset.sum_le_sum fun p hp => hb p hp
      _ ≤ L := hbudget
  have hPcard : (P.card : ℝ) ≤ L / c := (le_div_iff₀ hc).2 hPmul
  have hcover : pool ⊆ (pool \ P) ∪ P := by
    intro q hq
    by_cases hqP : q ∈ P
    · exact Finset.mem_union.mpr (Or.inr hqP)
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hq, hqP⟩))
  have hcard_cover : pool.card ≤ (pool \ P).card + P.card :=
    (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have hcard_cover_real : (pool.card : ℝ) ≤ ((pool \ P).card : ℝ) + (P.card : ℝ) := by
    exact_mod_cast hcard_cover
  have hfree : L / c ≤ ((pool \ P).card : ℝ) := by
    linarith only [hpool, hcard_cover_real, hPcard]
  let S := P.filter (fun p => 0 < b p - (h / c) * reward p)
  let A : ℝ := ∑ p ∈ S, b p
  have hS : S ⊆ P := Finset.filter_subset _ _
  have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun p hp => hb_nonneg p (hS hp)
  have hA_bound : A ≤ L := by
    calc
      A ≤ (∑ p ∈ P, b p) :=
        Finset.sum_le_sum_of_subset_of_nonneg hS fun p hp _ => hb_nonneg p hp
      _ ≤ L := hbudget
  let k : ℕ := ⌊A / h⌋₊
  have hk_nonneg : 0 ≤ (k : ℝ) := by positivity
  have hk_le : (k : ℝ) ≤ A / h := Nat.floor_le (div_nonneg hA_nonneg hh.le)
  have hk_lt : A / h < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk_mul : (k : ℝ) * h ≤ A := (le_div_iff₀ hh).1 hk_le
  have hk_c : (k : ℝ) * c ≤ L :=
    (mul_le_mul_of_nonneg_left hch hk_nonneg).trans (hk_mul.trans hA_bound)
  have hk_free_real : (k : ℝ) ≤ ((pool \ P).card : ℝ) :=
    ((le_div_iff₀ hc).2 hk_c).trans hfree
  have hk_free : k ≤ (pool \ P).card := by exact_mod_cast hk_free_real
  obtain ⟨Q, hQ, hQcard⟩ := Finset.exists_subset_card_eq hk_free
  have hQbudget : (∑ q ∈ Q, cost q) ≤ A := by
    calc
      (∑ q ∈ Q, cost q) ≤ (∑ q ∈ Q, h) :=
        Finset.sum_le_sum fun q hq => hcost q (Finset.mem_sdiff.mp (hQ hq)).1
      _ = (k : ℝ) * h := by rw [sum_real_constant, hQcard]
      _ ≤ A := hk_mul
  have hkc : (k : ℝ) * c ≤ loss + (∑ p ∈ S, reward p) := by
    simpa only [hQcard] using hreplace S hS Q hQ hQbudget
  have hstep : (k : ℝ) * h ≤ (h / c) * (loss + (∑ p ∈ S, reward p)) := by
    calc
      (k : ℝ) * h = (h / c) * ((k : ℝ) * c) := by
        field_simp [ne_of_gt hc]
      _ ≤ _ := mul_le_mul_of_nonneg_left hkc (div_nonneg hh.le hc.le)
  have hA_strict : A < ((k : ℝ) + 1) * h := (div_lt_iff₀ hh).1 hk_lt
  have hfiltered :
      (∑ p ∈ P, max 0 (b p - (h / c) * reward p)) =
        (∑ p ∈ S, (b p - (h / c) * reward p)) := by
    unfold S
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    by_cases hpos : 0 < b p - (h / c) * reward p
    · simp [hpos, max_eq_right (le_of_lt hpos)]
    · simp [hpos, max_eq_left (le_of_not_gt hpos)]
  rw [hfiltered, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change A - (h / c) * (∑ p ∈ S, reward p) ≤ h * (1 + loss / c)
  calc
    A - (h / c) * (∑ p ∈ S, reward p) ≤
        ((k : ℝ) + 1) * h - (h / c) * (∑ p ∈ S, reward p) :=
      sub_le_sub_right hA_strict.le _
    _ = h + ((k : ℝ) * h - (h / c) * (∑ p ∈ S, reward p)) := by ring
    _ ≤ h + ((h / c) * (loss + (∑ p ∈ S, reward p)) -
        (h / c) * (∑ p ∈ S, reward p)) :=
      add_le_add (le_refl h) (sub_le_sub_right hstep _)
    _ = h * (1 + loss / c) := by ring

private theorem log_finset_prod {α : Type*} (S : Finset α) (f : α → ℝ)
    (hf : ∀ p ∈ S, 0 < f p) :
    Real.log (∏ p ∈ S, f p) = (∑ p ∈ S, Real.log (f p)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
      have hp_pos : 0 < f p := hf p (by simp)
      have hS_pos : ∀ q ∈ S, 0 < f q := fun q hq => hf q (by simp [hq])
      have hprod_pos : 0 < (∏ q ∈ S, f q) := Finset.prod_pos hS_pos
      rw [Finset.prod_insert hp, Finset.sum_insert hp,
        Real.log_mul (ne_of_gt hp_pos) (ne_of_gt hprod_pos), ih hS_pos]

theorem replacement_bound_of_products {α : Type*} [DecidableEq α]
    (P pool : Finset α) (a : α → ℕ) (b cost : α → ℝ)
    {L h U T : ℝ} (hU : 0 < U) (hT : 0 < T)
    (hch : Real.log 2 ≤ h) (hb : ∀ p ∈ P, Real.log 2 ≤ b p)
    (hbudget : (∑ p ∈ P, b p) ≤ L)
    (hpool : 2 * (L / Real.log 2) ≤ (pool.card : ℝ))
    (hcost : ∀ q ∈ pool, cost q ≤ h)
    (hreplace : ∀ S : Finset α, S ⊆ P → ∀ Q : Finset α, Q ⊆ pool \ P →
      (∑ q ∈ Q, cost q) ≤ (∑ p ∈ S, b p) →
      U * (2 : ℝ) ^ Q.card ≤ T * (∏ p ∈ S, ((a p : ℝ) + 1))) :
    (∑ p ∈ P, max 0 (b p - (h / Real.log 2) * Real.log ((a p : ℝ) + 1))) ≤
      h * (1 + Real.log (T / U) / Real.log 2) := by
  have hc : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  refine replacement_bound P pool b cost (fun p => Real.log ((a p : ℝ) + 1))
    hc hch hb hbudget hpool hcost ?_
  intro S hS Q hQ hQbudget
  have hfac : ∀ p ∈ S, 0 < (a p : ℝ) + 1 := by
    intro p hp
    positivity
  have hprod : 0 < (∏ p ∈ S, ((a p : ℝ) + 1)) := Finset.prod_pos hfac
  have hpow : 0 < (2 : ℝ) ^ Q.card := pow_pos (by norm_num) _
  have hlog : Real.log (U * (2 : ℝ) ^ Q.card) ≤
      Real.log (T * (∏ p ∈ S, ((a p : ℝ) + 1))) :=
    Real.log_le_log (mul_pos hU hpow) (hreplace S hS Q hQ hQbudget)
  rw [Real.log_mul (ne_of_gt hU) (ne_of_gt hpow),
    Real.log_mul (ne_of_gt hT) (ne_of_gt hprod),
    Real.log_pow, log_finset_prod S _ hfac] at hlog
  rw [Real.log_div (ne_of_gt hT) (ne_of_gt hU)]
  linarith only [hlog]

theorem divisor_replacement_bound
    (x : ℝ) (n : ℕ) (P pool : Finset ℕ) (a : ℕ → ℕ) {h : ℝ}
    (hn : 1 ≤ n) (hnx : (n : ℝ) ≤ x) (hch : Real.log 2 ≤ h)
    (hb : ∀ p ∈ P, Real.log 2 ≤ (a p : ℝ) * Real.log (p : ℝ))
    (hbudget : (∑ p ∈ P, (a p : ℝ) * Real.log (p : ℝ)) ≤ Real.log x)
    (hpool : 2 * (Real.log x / Real.log 2) ≤ (pool.card : ℝ))
    (hcost : ∀ q ∈ pool, Real.log (q : ℝ) ≤ h)
    (hreplace : ∀ S : Finset ℕ, S ⊆ P → ∀ Q : Finset ℕ, Q ⊆ pool \ P →
      (∑ q ∈ Q, Real.log (q : ℝ)) ≤ (∑ p ∈ S, (a p : ℝ) * Real.log (p : ℝ)) →
      ∃ m : ℕ, (1 ≤ m ∧ (m : ℝ) ≤ x) ∧
        ((Nat.divisors n).card : ℝ) * (2 : ℝ) ^ Q.card ≤
          ((Nat.divisors m).card : ℝ) * (∏ p ∈ S, ((a p : ℝ) + 1))) :
    (∑ p ∈ P, max 0 ((a p : ℝ) * Real.log (p : ℝ) -
      (h / Real.log 2) * Real.log ((a p : ℝ) + 1))) ≤
      h * (1 + Real.log (sSup (Set.image (fun m : ℕ => ((Nat.divisors m).card : ℝ))
        {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ x}) / ((Nat.divisors n).card : ℝ)) / Real.log 2) := by
  let U : ℝ := ((Nat.divisors n).card : ℝ)
  let A : Set ℝ := Set.image (fun m : ℕ => ((Nat.divisors m).card : ℝ))
    {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ x}
  let T : ℝ := sSup A
  have hbound : BddAbove A := by
    obtain ⟨N, hN⟩ := exists_nat_gt x
    have hfinite : Set.Finite {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ x} := by
      refine (Finset.range N).finite_toSet.subset ?_
      intro m hm
      have hm_le : (m : ℝ) ≤ x := hm.2
      have hm_lt : (m : ℝ) < (N : ℝ) := lt_of_le_of_lt hm_le hN
      change m ∈ Finset.range N
      apply Finset.mem_range.mpr
      exact_mod_cast hm_lt
    exact (hfinite.image (fun m : ℕ => ((Nat.divisors m).card : ℝ))).bddAbove
  have hU : 0 < U := by
    have hn_ne : n ≠ 0 := by omega
    have hone : 1 ∈ Nat.divisors n := Nat.mem_divisors.mpr ⟨one_dvd n, hn_ne⟩
    have hcard : 0 < (Nat.divisors n).card := Finset.card_pos.mpr ⟨1, hone⟩
    change (0 : ℝ) < ((Nat.divisors n).card : ℝ)
    exact_mod_cast hcard
  have hmax (m : ℕ) (hm : 1 ≤ m ∧ (m : ℝ) ≤ x) :
      ((Nat.divisors m).card : ℝ) ≤ T := by
    exact le_csSup hbound ⟨m, hm, rfl⟩
  have hT : 0 < T := lt_of_lt_of_le hU (hmax n ⟨hn, hnx⟩)
  change (∑ p ∈ P, max 0 ((a p : ℝ) * Real.log (p : ℝ) -
    (h / Real.log 2) * Real.log ((a p : ℝ) + 1))) ≤
    h * (1 + Real.log (T / U) / Real.log 2)
  refine replacement_bound_of_products P pool a
    (fun p => (a p : ℝ) * Real.log (p : ℝ)) (fun q => Real.log (q : ℝ))
    hU hT hch hb hbudget hpool hcost ?_
  intro S hS Q hQ hQbudget
  obtain ⟨m, hm, hmul⟩ := hreplace S hS Q hQ hQbudget
  have hprod : 0 ≤ (∏ p ∈ S, ((a p : ℝ) + 1)) := by
    apply Finset.prod_nonneg
    intro p hp
    positivity
  exact hmul.trans (mul_le_mul_of_nonneg_right (hmax m hm) hprod)

private theorem exponent_square_le_three_pow {a : ℕ} (ha : 2 ≤ a) :
    ((a : ℝ) + 1) ^ 2 ≤ (3 : ℝ) ^ a := by
  have hdecomp : ∃ k : ℕ, a = k + 2 := ⟨a - 2, by omega⟩
  clear ha
  obtain ⟨k, rfl⟩ := hdecomp
  induction k with
  | zero => norm_num
  | succ k ih =>
      have hk : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by
        exact_mod_cast (show 2 ≤ k + 2 by omega)
      change ((((k + 2).succ : ℕ) : ℝ) + 1) ^ 2 ≤ (3 : ℝ) ^ (k + 2).succ
      rw [Nat.cast_succ, pow_succ]
      calc
        (((k + 2 : ℕ) : ℝ) + 1 + 1) ^ 2 ≤
            3 * (((k + 2 : ℕ) : ℝ) + 1) ^ 2 := by
          nlinarith only [hk, sq_nonneg ((k + 2 : ℕ) : ℝ)]
        _ ≤ 3 * (3 : ℝ) ^ (k + 2) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = _ := mul_comm _ _

private theorem log_exponent_bound {a : ℕ} (ha : 2 ≤ a) :
    Real.log ((a : ℝ) + 1) ≤ (Real.log 3 / 2) * (a : ℝ) := by
  have hpos : 0 < ((a : ℝ) + 1) ^ 2 := by positivity
  have hlog := Real.log_le_log hpos (exponent_square_le_three_pow ha)
  rw [Real.log_pow, Real.log_pow] at hlog
  norm_num at hlog
  calc
    Real.log ((a : ℝ) + 1) ≤ ((a : ℝ) * Real.log 3) / 2 := by
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
      rw [mul_comm (Real.log ((a : ℝ) + 1)) (2 : ℝ)]
      exact hlog
    _ = (Real.log 3 / 2) * (a : ℝ) := by ring

theorem factor_weight_bounds (P : Finset ℕ) (a : ℕ → ℕ)
    {h L z ℓ B δ : ℝ} (hh : 0 ≤ h) (hz : 0 < z) (hℓ : 0 ≤ ℓ)
    (hδ : 0 < δ) (hδ_le : δ ≤ 1)
    (hp_two : ∀ p ∈ P, 2 ≤ p) (ha_one : ∀ p ∈ P, 1 ≤ a p)
    (hbudget : (∑ p ∈ P, (a p : ℝ) * Real.log (p : ℝ)) ≤ L)
    (hcap : 1 + L / Real.log 2 ≤ Real.exp (2 * ℓ))
    (hgap : (h / Real.log 2) * (Real.log 3 / 2) ≤ (1 - δ) * Real.log z)
    (hexcess : (∑ p ∈ P, max 0 ((a p : ℝ) * Real.log (p : ℝ) -
      (h / Real.log 2) * Real.log ((a p : ℝ) + 1))) ≤ B) :
    let b := fun p : ℕ => (a p : ℝ) * Real.log (p : ℝ)
    let M := B + (h / Real.log 2) * (2 * ℓ)
    (∑ p ∈ P.filter (fun (p : ℕ) => (p : ℝ) < z), b p) ≤ z * M ∧
      (∑ p ∈ P, b p ^ 2) ≤ h * L + z * M ^ 2 + M * B / δ := by
  classical
  let c : ℝ := Real.log 2
  let b : ℕ → ℝ := fun p => (a p : ℝ) * Real.log (p : ℝ)
  let e : ℕ → ℝ := fun p => max 0 (b p - (h / c) * Real.log ((a p : ℝ) + 1))
  let M : ℝ := B + (h / c) * (2 * ℓ)
  let small : Finset ℕ := P.filter (fun (p : ℕ) => (p : ℝ) < z)
  change (∑ p ∈ small, b p) ≤ z * M ∧
    (∑ p ∈ P, b p ^ 2) ≤ h * L + z * M ^ 2 + M * B / δ
  change (∑ p ∈ P, b p) ≤ L at hbudget
  change (∑ p ∈ P, e p) ≤ B at hexcess
  have hc : 0 < c := Real.log_pos (by norm_num)
  have hscale : 0 ≤ h / c := div_nonneg hh hc.le
  have he_zero (p : ℕ) : 0 ≤ e p := le_max_left _ _
  have hB : 0 ≤ B := (Finset.sum_nonneg fun p _ => he_zero p).trans hexcess
  have hM : 0 ≤ M := add_nonneg hB (mul_nonneg hscale (mul_nonneg (by norm_num) hℓ))
  have hb_zero (p : ℕ) (hp : p ∈ P) : 0 ≤ b p := by
    have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hp_two p hp)
    exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith only [hp_real]))
  have hbM (p : ℕ) (hp : p ∈ P) : b p ≤ M := by
    have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hp_two p hp)
    have hlog : c ≤ Real.log (p : ℝ) := Real.log_le_log (by norm_num) hp_real
    have hmass : b p ≤ L := by
      calc
        b p ≤ (∑ q ∈ P, b q) := Finset.single_le_sum (fun q hq => hb_zero q hq) hp
        _ ≤ L := hbudget
    have hal : (a p : ℝ) ≤ L / c := (le_div_iff₀ hc).2
      ((mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (a p : ℝ))).trans hmass)
    have harg : (a p : ℝ) + 1 ≤ Real.exp (2 * ℓ) := by
      calc
        _ ≤ L / c + 1 := add_le_add hal (le_refl _)
        _ = 1 + L / c := add_comm _ _
        _ ≤ _ := hcap
    have hre : Real.log ((a p : ℝ) + 1) ≤ 2 * ℓ := by
      calc
        _ ≤ Real.log (Real.exp (2 * ℓ)) := Real.log_le_log (by positivity) harg
        _ = _ := Real.log_exp _
    have heB : e p ≤ B := by
      calc
        e p ≤ (∑ q ∈ P, e q) := Finset.single_le_sum (fun q _ => he_zero q) hp
        _ ≤ B := hexcess
    calc
      b p = (b p - (h / c) * Real.log ((a p : ℝ) + 1)) +
          (h / c) * Real.log ((a p : ℝ) + 1) := by ring
      _ ≤ e p + (h / c) * (2 * ℓ) :=
        add_le_add (le_max_right _ _) (mul_le_mul_of_nonneg_left hre hscale)
      _ ≤ M := add_le_add heB (le_refl _)
  have hsmallP : small ⊆ P := Finset.filter_subset _ _
  have hsmall_card : (small.card : ℝ) ≤ z := by
    have hsubset : small ⊆ (Finset.range ⌊z⌋₊).image Nat.succ := by
      intro p hp
      have hpz : (p : ℝ) < z := (Finset.mem_filter.mp hp).2
      have hp_two' := hp_two p (hsmallP hp)
      cases p with
      | zero => omega
      | succ k =>
          have hk : k < ⌊z⌋₊ := by
            by_contra! hfloor
            have hk_real : ((⌊z⌋₊ : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hfloor
            have hfloor_lt : z < ((⌊z⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one z
            have hkz : (k : ℝ) + 1 < z := by simpa only [Nat.cast_succ] using hpz
            linarith only [hk_real, hfloor_lt, hkz]
          exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩
    have hcard : small.card ≤ ⌊z⌋₊ := by
      calc
        _ ≤ ((Finset.range ⌊z⌋₊).image Nat.succ).card := Finset.card_le_card hsubset
        _ ≤ (Finset.range ⌊z⌋₊).card := Finset.card_image_le
        _ = _ := by simp
    have hcast : (small.card : ℝ) ≤ ((⌊z⌋₊ : ℕ) : ℝ) := by exact_mod_cast hcard
    exact hcast.trans (Nat.floor_le hz.le)
  have hsmall_sum : (∑ p ∈ small, b p) ≤ z * M := by
    calc
      _ ≤ (∑ _p ∈ small, M) := Finset.sum_le_sum fun p hp => hbM p (hsmallP hp)
      _ = (small.card : ℝ) * M := sum_real_constant small M
      _ ≤ z * M := mul_le_mul_of_nonneg_right hsmall_card hM
  have hM_div : M ≤ M / δ := (le_div_iff₀ hδ).2 (calc
    M * δ ≤ M * 1 := mul_le_mul_of_nonneg_left hδ_le hM
    _ = M := mul_one _)
  have hM_div_zero : 0 ≤ M / δ := div_nonneg hM hδ.le
  have hlarge (p : ℕ) (hp : p ∈ P) (hpz : z ≤ (p : ℝ)) :
      b p ^ 2 ≤ h * b p + (M / δ) * e p := by
    have hbp := hb_zero p hp
    by_cases h_one : a p = 1
    · have hre : (h / c) * Real.log ((a p : ℝ) + 1) = h := by
        have harg : (a p : ℝ) + 1 = 2 := by norm_num [h_one]
        rw [harg]
        exact div_mul_cancel₀ h (ne_of_gt hc)
      have hsub : b p - h ≤ e p := by
        change b p - h ≤ max 0 (b p - (h / c) * Real.log ((a p : ℝ) + 1))
        rw [hre]
        exact le_max_right _ _
      calc
        b p ^ 2 = h * b p + b p * (b p - h) := by ring
        _ ≤ h * b p + b p * e p :=
          add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hsub hbp)
        _ ≤ _ := add_le_add (le_refl _)
          (mul_le_mul_of_nonneg_right ((hbM p hp).trans hM_div) (he_zero p))
    · have ha : 2 ≤ a p := by
        have := ha_one p hp
        omega
      have ha_real : 0 ≤ (a p : ℝ) := by positivity
      have hlog := Real.log_le_log hz hpz
      have hre : (h / c) * Real.log ((a p : ℝ) + 1) ≤ (1 - δ) * b p := by
        calc
          _ ≤ (h / c) * ((Real.log 3 / 2) * (a p : ℝ)) :=
            mul_le_mul_of_nonneg_left (log_exponent_bound ha) hscale
          _ = ((h / c) * (Real.log 3 / 2)) * (a p : ℝ) := by ring
          _ ≤ ((1 - δ) * Real.log z) * (a p : ℝ) :=
            mul_le_mul_of_nonneg_right hgap ha_real
          _ = (1 - δ) * ((a p : ℝ) * Real.log z) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hlog ha_real) (sub_nonneg.mpr hδ_le)
      have he_lower : δ * b p ≤ e p := by
        calc
          δ * b p = b p - (1 - δ) * b p := by ring
          _ ≤ b p - (h / c) * Real.log ((a p : ℝ) + 1) := sub_le_sub_left hre _
          _ ≤ e p := le_max_right _ _
      have hb_div : b p ≤ e p / δ := (le_div_iff₀ hδ).2 (by
        simpa only [mul_comm (b p) δ] using he_lower)
      calc
        b p ^ 2 = b p * b p := pow_two _
        _ ≤ M * b p := mul_le_mul_of_nonneg_right (hbM p hp) hbp
        _ ≤ M * (e p / δ) := mul_le_mul_of_nonneg_left hb_div hM
        _ = (M / δ) * e p := by ring
        _ ≤ _ := by
          simpa only [zero_add] using
            add_le_add (mul_nonneg hh hbp) (le_refl ((M / δ) * e p))
  have hpoint (p : ℕ) (hp : p ∈ P) :
      b p ^ 2 ≤ (if (p : ℝ) < z then M ^ 2 else 0) + (h * b p + (M / δ) * e p) := by
    by_cases hpz : (p : ℝ) < z
    · rw [ite_eq_left hpz]
      have hsq : b p ^ 2 ≤ M ^ 2 := by
        rw [pow_two, pow_two]
        exact mul_le_mul (hbM p hp) (hbM p hp) (hb_zero p hp) hM
      have hterm : 0 ≤ h * b p + (M / δ) * e p :=
        add_nonneg (mul_nonneg hh (hb_zero p hp)) (mul_nonneg hM_div_zero (he_zero p))
      simpa only [add_zero] using add_le_add hsq hterm
    · rw [ite_eq_right hpz, zero_add]
      exact hlarge p hp (le_of_not_gt hpz)
  have hindicator : (∑ p ∈ P, if (p : ℝ) < z then M ^ 2 else 0) =
      (small.card : ℝ) * M ^ 2 := by
    rw [← Finset.sum_filter]
    exact sum_real_constant small (M ^ 2)
  refine ⟨hsmall_sum, ?_⟩
  calc
    (∑ p ∈ P, b p ^ 2) ≤
        (∑ p ∈ P, ((if (p : ℝ) < z then M ^ 2 else 0) + (h * b p + (M / δ) * e p))) :=
      Finset.sum_le_sum hpoint
    _ = (small.card : ℝ) * M ^ 2 +
        (h * (∑ p ∈ P, b p) + (M / δ) * (∑ p ∈ P, e p)) := by
      simp only [Finset.sum_add_distrib, hindicator, ← Finset.mul_sum]
    _ ≤ z * M ^ 2 + (h * L + (M / δ) * B) :=
      add_le_add (mul_le_mul_of_nonneg_right hsmall_card (sq_nonneg M))
        (add_le_add (mul_le_mul_of_nonneg_left hbudget hh)
          (mul_le_mul_of_nonneg_left hexcess hM_div_zero))
    _ = h * L + z * M ^ 2 + M * B / δ := by ring

open Filter
open scoped Topology

set_option maxHeartbeats 1000000 in
theorem tendsto_of_logarithmic_divisor_bounds
    (F T : ℝ → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hbounds : ∀ᶠ x : ℝ in atTop,
      let L := Real.log x
      let t := Real.log L
      let h := t + 2 * Real.log t
      let g := t - 4 * Real.log t
      let z := L / t ^ 4
      let B := h * (1 + t / Real.log 2)
      let M := B + (h / Real.log 2) * (2 * t)
      0 < T x ∧
        T x / 4 * (g * (L - Real.log 2 - z * M)) ≤ F x ∧
        F x ≤ T x / 4 * (h * L + z * M ^ 2 + M * B / δ)) :
    Tendsto (fun x : ℝ => F x / (T x * Real.log x * Real.log (Real.log x)))
      atTop (𝓝 (1 / 4 : ℝ)) := by
  let c : ℝ := Real.log 2
  let H : ℝ → ℝ := fun t => 1 + 2 * (Real.log t / t)
  let G : ℝ → ℝ := fun t => 1 - 4 * (Real.log t / t)
  let β : ℝ → ℝ := fun t => H t * (t⁻¹ + c⁻¹)
  let μ : ℝ → ℝ := fun t => H t * (t⁻¹ + 3 / c)
  let lower : ℝ → ℝ := fun t => G t / 4 * (1 - c * Real.exp (-t) - μ t * (t⁻¹) ^ 2)
  let upper : ℝ → ℝ := fun t => H t / 4 + μ t ^ 2 * t⁻¹ / 4 +
    (μ t * β t * (t ^ 3 * Real.exp (-t))) / (4 * δ)
  have hc : 0 < c := Real.log_pos (by norm_num)
  have h4 : (4 : ℝ) ≠ 0 := by norm_num
  have h4δ : (4 : ℝ) * δ ≠ 0 := mul_ne_zero h4 (ne_of_gt hδ)
  have hconst (r : ℝ) : Tendsto (fun _ : ℝ => r) atTop (𝓝 r) := tendsto_const_nhds
  have hinv : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := by
    exact tendsto_inv_atTop_zero
  have hdecay (k : ℕ) :
      Tendsto (fun t : ℝ => t ^ k * Real.exp (-t)) atTop (𝓝 0) := by
    exact Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
  have hlog : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
    have hcomp : Tendsto (fun t : ℝ => (Real.log t) ^ (1 : ℕ) * Real.exp (-Real.log t))
        atTop (𝓝 0) :=
      (hdecay 1).comp Real.tendsto_log_atTop
    refine Tendsto.congr' ?_ hcomp
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [pow_one, Real.exp_neg, Real.exp_log ht, div_eq_mul_inv]
  have hExp : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) := by
    simpa only [pow_zero, one_mul] using hdecay 0
  have hH : Tendsto H atTop (𝓝 (1 : ℝ)) := by
    simpa only [mul_zero, add_zero] using (hconst 1).add ((hconst 2).mul hlog)
  have hG : Tendsto G atTop (𝓝 (1 : ℝ)) := by
    simpa only [mul_zero, sub_zero] using (hconst 1).sub ((hconst 4).mul hlog)
  have hβ : Tendsto β atTop (𝓝 (c⁻¹)) := by
    simpa only [zero_add, one_mul] using hH.mul (hinv.add (hconst (c⁻¹)))
  have hμ : Tendsto μ atTop (𝓝 (3 / c)) := by
    simpa only [zero_add, one_mul] using hH.mul (hinv.add (hconst (3 / c)))
  have hlower : Tendsto lower atTop (𝓝 (1 / 4 : ℝ)) := by
    simpa [lower] using (hG.div (hconst 4) h4).mul
      (((hconst 1).sub ((hconst c).mul hExp)).sub (hμ.mul (hinv.pow 2)))
  have hupper : Tendsto upper atTop (𝓝 (1 / 4 : ℝ)) := by
    have hfirst : Tendsto (fun t : ℝ => H t / 4) atTop (𝓝 (1 / 4 : ℝ)) := by
      simpa only [div_eq_mul_inv, one_mul] using hH.mul (hconst ((4 : ℝ)⁻¹))
    have hsecond : Tendsto (fun t : ℝ => μ t ^ (2 : ℕ) * t⁻¹ / 4) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero, zero_mul] using
        (((hμ.pow 2).mul hinv).mul (hconst ((4 : ℝ)⁻¹)))
    have hthird : Tendsto (fun t : ℝ =>
        (μ t * β t * (t ^ (3 : ℕ) * Real.exp (-t))) / (4 * δ)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero, zero_mul] using
        (((hμ.mul hβ).mul (hdecay 3)).mul (hconst ((4 * δ)⁻¹)))
    simpa only [upper, add_zero] using ((hfirst.add hsecond).add hthird)
  have htend : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hLlarge : ∀ᶠ x : ℝ in atTop, 1 ≤ Real.log x :=
    (tendsto_atTop.1 Real.tendsto_log_atTop) 1
  have htlarge : ∀ᶠ x : ℝ in atTop, 1 ≤ Real.log (Real.log x) :=
    (tendsto_atTop.1 htend) 1
  have hcomparison : ∀ᶠ x : ℝ in atTop,
      lower (Real.log (Real.log x)) ≤ F x / (T x * Real.log x * Real.log (Real.log x)) ∧
      F x / (T x * Real.log x * Real.log (Real.log x)) ≤ upper (Real.log (Real.log x)) := by
    filter_upwards [hbounds, hLlarge, htlarge] with x hx hL ht
    let L : ℝ := Real.log x
    let t : ℝ := Real.log L
    let h : ℝ := t + 2 * Real.log t
    let g : ℝ := t - 4 * Real.log t
    let z : ℝ := L / t ^ 4
    let B : ℝ := h * (1 + t / c)
    let M : ℝ := B + (h / c) * (2 * t)
    change 0 < T x ∧ T x / 4 * (g * (L - c - z * M)) ≤ F x ∧
      F x ≤ T x / 4 * (h * L + z * M ^ 2 + M * B / δ) at hx
    obtain ⟨hTx, hxLower, hxUpper⟩ := hx
    have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
    have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have hLne := ne_of_gt hLpos
    have htne := ne_of_gt htpos
    have hcne := ne_of_gt hc
    have hTxne := ne_of_gt hTx
    have hδne := ne_of_gt hδ
    have hden : 0 ≤ T x * L * t := mul_nonneg (mul_nonneg hTx.le hLpos.le) htpos.le
    have hE : Real.exp (-t) = L⁻¹ := by
      rw [Real.exp_neg, show Real.exp t = L from Real.exp_log hLpos]
    have hh_eq : t * H t = h := by
      change t * (1 + 2 * (Real.log t / t)) = t + 2 * Real.log t
      field_simp [htne]
    have hg_eq : t * G t = g := by
      change t * (1 - 4 * (Real.log t / t)) = t - 4 * Real.log t
      field_simp [htne]
    have hB_eq : B = t ^ 2 * β t := by
      change h * (1 + t / c) = t ^ 2 * (H t * (t⁻¹ + c⁻¹))
      rw [← hh_eq]
      field_simp [htne, hcne]
    have hM_eq : M = t ^ 2 * μ t := by
      change B + (h / c) * (2 * t) = t ^ 2 * (H t * (t⁻¹ + 3 / c))
      rw [hB_eq, ← hh_eq]
      change t ^ 2 * (H t * (t⁻¹ + c⁻¹)) + ((t * H t) / c) * (2 * t) = _
      field_simp [htne, hcne]
      ring
    have hzM : z * M / L = μ t * (t⁻¹) ^ 2 := by
      rw [hM_eq]
      change (L / t ^ 4) * (t ^ 2 * μ t) / L = _
      field_simp [hLne, htne]
    have hzM_sq : z * M ^ 2 / (L * t) = μ t ^ 2 * t⁻¹ := by
      rw [hM_eq]
      change (L / t ^ 4) * (t ^ 2 * μ t) ^ 2 / (L * t) = _
      field_simp [hLne, htne]
    have hMB : (M * B / δ) / (L * t) / 4 =
        (μ t * β t * (t ^ 3 * Real.exp (-t))) / (4 * δ) := by
      rw [hM_eq, hB_eq, hE]
      field_simp [hLne, htne, hδne]
    have hLower_eq : (T x / 4 * (g * (L - c - z * M))) / (T x * L * t) = lower t := by
      change _ = G t / 4 * (1 - c * Real.exp (-t) - μ t * (t⁻¹) ^ 2)
      rw [hE, ← hzM, ← hg_eq]
      field_simp [hTxne, hLne, htne]
    have hUpper_eq : (T x / 4 * (h * L + z * M ^ 2 + M * B / δ)) /
        (T x * L * t) = upper t := by
      change _ = H t / 4 + μ t ^ 2 * t⁻¹ / 4 +
        (μ t * β t * (t ^ 3 * Real.exp (-t))) / (4 * δ)
      rw [← hzM_sq, ← hMB, ← hh_eq]
      field_simp [hTxne, hLne, htne, hδne]
    change lower t ≤ F x / (T x * L * t) ∧ F x / (T x * L * t) ≤ upper t
    exact ⟨hLower_eq ▸ div_le_div_of_nonneg_right hxLower hden,
      hUpper_eq ▸ div_le_div_of_nonneg_right hxUpper hden⟩
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hlowerε := (Metric.tendsto_nhds.1 (hlower.comp htend)) ε hε
  have hupperε := (Metric.tendsto_nhds.1 (hupper.comp htend)) ε hε
  filter_upwards [hlowerε, hupperε, hcomparison] with x hxl hxu hx
  rw [Real.dist_eq, abs_lt] at hxl hxu ⊢
  exact ⟨hxl.1.trans_le (sub_le_sub_right hx.1 _),
    (sub_le_sub_right hx.2 _).trans_lt hxu.2⟩

private abbrev thresholdIntegers (x : ℝ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ x}

private noncomputable def divisorCountReal (n : ℕ) : ℝ :=
  ((Nat.divisors n).card : ℝ)

private noncomputable def divisorDispersionReal (n : ℕ) : ℝ :=
  (Nat.divisors n).sum (fun d => (Real.log (d : ℝ) - Real.log (n : ℝ) / 2) ^ 2)

private noncomputable def thresholdSup (x : ℝ) (f : ℕ → ℝ) : ℝ :=
  sSup (f '' thresholdIntegers x)

private theorem thresholdIntegers_finite (x : ℝ) : (thresholdIntegers x).Finite := by
  obtain ⟨N, hN⟩ := exists_nat_gt x
  refine (Finset.range N).finite_toSet.subset ?_
  intro n hn
  have hnN : (n : ℝ) < (N : ℝ) := lt_of_le_of_lt hn.2 hN
  change n ∈ Finset.range N
  apply Finset.mem_range.mpr
  exact_mod_cast hnN

private theorem le_thresholdSup (x : ℝ) (f : ℕ → ℝ) {n : ℕ}
    (hn : n ∈ thresholdIntegers x) : f n ≤ thresholdSup x f :=
  le_csSup ((thresholdIntegers_finite x).image f).bddAbove ⟨n, hn, rfl⟩

private theorem thresholdSup_eq_max (x : ℝ) (hx : 1 ≤ x) (f : ℕ → ℝ) :
    ∃ m ∈ thresholdIntegers x, thresholdSup x f = f m := by
  classical
  let A : Set ℝ := f '' thresholdIntegers x
  have hfin : A.Finite := (thresholdIntegers_finite x).image f
  let S := hfin.toFinset
  have hmem (r : ℝ) : r ∈ S ↔ r ∈ A := by simp [S]
  have h1 : (1 : ℕ) ∈ thresholdIntegers x := ⟨le_rfl, by simpa only [Nat.cast_one] using hx⟩
  have hS : S.Nonempty := ⟨f 1, (hmem _).2 ⟨1, h1, rfl⟩⟩
  have hmA : S.max' hS ∈ A := (hmem _).1 (Finset.max'_mem S hS)
  have hmax : thresholdSup x f = S.max' hS := by
    exact le_antisymm
      (csSup_le ⟨_, hmA⟩ fun r hr => Finset.le_max' S r ((hmem r).2 hr))
      (le_csSup hfin.bddAbove hmA)
  obtain ⟨m, hm, he⟩ := hmA
  exact ⟨m, hm, hmax.trans he.symm⟩

private theorem divisorCountReal_pos {n : ℕ} (hn : 1 ≤ n) : 0 < divisorCountReal n := by
  have hn0 : n ≠ 0 := by omega
  have h1 : 1 ∈ Nat.divisors n := Nat.mem_divisors.mpr ⟨one_dvd n, hn0⟩
  have hcard : 0 < (Nat.divisors n).card := Finset.card_pos.mpr ⟨1, h1⟩
  unfold divisorCountReal
  exact_mod_cast hcard

private theorem divisorCountReal_lt_two_mul {n : ℕ} (hn : 0 < n) :
    divisorCountReal n < divisorCountReal (2 * n) := by
  have hn2 : 2 * n ≠ 0 := by omega
  have hnd : n ∣ 2 * n := ⟨2, by omega⟩
  have hsub : Nat.divisors n ⊆ Nat.divisors (2 * n) := by
    intro d hd
    exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hd).1.trans hnd, hn2⟩
  have hmem : 2 * n ∈ Nat.divisors (2 * n) := Nat.mem_divisors.mpr ⟨dvd_rfl, hn2⟩
  have hnot : 2 * n ∉ Nat.divisors n := by
    intro hd
    have hle := Nat.le_of_dvd hn (Nat.mem_divisors.mp hd).1
    omega
  have hstrict : Nat.divisors n < Nat.divisors (2 * n) := by
    refine lt_of_le_of_ne hsub ?_
    intro he
    exact hnot (he.symm ▸ hmem)
  have hcard := Finset.card_lt_card hstrict
  unfold divisorCountReal
  exact_mod_cast hcard

private theorem divisorDispersionReal_le (x : ℝ) {n : ℕ} (hn : n ∈ thresholdIntegers x) :
    divisorDispersionReal n ≤ divisorCountReal n * (Real.log x ^ 2 / 4) := by
  have hnpos : 0 < n := hn.1
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
  have hlogn := Real.log_nonneg hnR
  have hlognx := Real.log_le_log (lt_of_lt_of_le zero_lt_one hnR) hn.2
  unfold divisorDispersionReal divisorCountReal
  rw [← sum_real_constant (Nat.divisors n) (Real.log x ^ 2 / 4)]
  apply Finset.sum_le_sum
  intro d hd
  have hdvd := (Nat.mem_divisors.mp hd).1
  have hdpos : 0 < d := by
    by_contra! hdle
    have hd0 : d = 0 := by omega
    obtain ⟨k, hk⟩ := hdvd
    have hn0 : n = 0 := by simpa [hd0] using hk
    exact (ne_of_gt hnpos) hn0
  have hd1 : 1 ≤ d := hdpos
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hdn : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_dvd hnpos hdvd
  have hlogd := Real.log_nonneg hdR
  have hlogdn := Real.log_le_log (lt_of_lt_of_le zero_lt_one hdR) hdn
  have hdprod := mul_nonneg hlogd (sub_nonneg.mpr hlogdn)
  have hnprod := mul_nonneg (sub_nonneg.mpr hlognx)
    (add_nonneg (hlogn.trans hlognx) hlogn)
  nlinarith only [hdprod, hnprod]

set_option maxHeartbeats 1000000 in
theorem divisor_dispersion_bounds_of_replacements
    (x t h z δ : ℝ) (P : ℕ → Finset ℕ) (a : ℕ → ℕ → ℕ) (pool : Finset ℕ)
    (hx : 1 ≤ x) (hL : 1 ≤ Real.log x) (ht : Real.log (Real.log x) = t) (ht0 : 0 ≤ t)
    (hh : 1 ≤ h) (hch : Real.log 2 ≤ h) (hz : 0 < z) (hg : 0 ≤ Real.log z)
    (hδ : 0 < δ) (hδ_le : δ ≤ 1)
    (hcap : 1 + Real.log x / Real.log 2 ≤ Real.exp (2 * t))
    (hgap : (h / Real.log 2) * (Real.log 3 / 2) ≤ (1 - δ) * Real.log z)
    (hpool : 2 * (Real.log x / Real.log 2) ≤ (pool.card : ℝ))
    (hcost : ∀ q ∈ pool, Real.log (q : ℝ) ≤ h)
    (hp : ∀ n ∈ thresholdIntegers x, ∀ p ∈ P n, 2 ≤ p)
    (ha : ∀ n ∈ thresholdIntegers x, ∀ p ∈ P n, 1 ≤ a n p)
    (hlogs : ∀ n ∈ thresholdIntegers x,
      (∑ p ∈ P n, (a n p : ℝ) * Real.log (p : ℝ)) = Real.log (n : ℝ))
    (hvariance : ∀ n ∈ thresholdIntegers x,
      divisorDispersionReal n = divisorCountReal n / 12 *
        (∑ p ∈ P n, (a n p : ℝ) * ((a n p : ℝ) + 2) * Real.log (p : ℝ) ^ 2))
    (hreplace : ∀ n ∈ thresholdIntegers x, ∀ S : Finset ℕ, S ⊆ P n →
      ∀ Q : Finset ℕ, Q ⊆ pool \ P n →
        (∑ q ∈ Q, Real.log (q : ℝ)) ≤ (∑ p ∈ S, (a n p : ℝ) * Real.log (p : ℝ)) →
        ∃ m ∈ thresholdIntegers x, divisorCountReal n * (2 : ℝ) ^ Q.card ≤
          divisorCountReal m * (∏ p ∈ S, ((a n p : ℝ) + 1))) :
    let L := Real.log x
    let B := h * (1 + t / Real.log 2)
    let M := B + (h / Real.log 2) * (2 * t)
    let T := thresholdSup x divisorCountReal
    let F := thresholdSup x divisorDispersionReal
    0 < T ∧ T / 4 * (Real.log z * (L - Real.log 2 - z * M)) ≤ F ∧
      F ≤ T / 4 * (h * L + z * M ^ 2 + M * B / δ) := by
  classical
  let L := Real.log x
  let B := h * (1 + t / Real.log 2)
  let M := B + (h / Real.log 2) * (2 * t)
  let K := h * L + z * M ^ 2 + M * B / δ
  let T := thresholdSup x divisorCountReal
  let F := thresholdSup x divisorDispersionReal
  let b : ℕ → ℕ → ℝ := fun n p => (a n p : ℝ) * Real.log (p : ℝ)
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hh0 : 0 ≤ h := zero_le_one.trans hh
  have hc : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hB0 : 0 ≤ B := mul_nonneg hh0 (add_nonneg zero_le_one (div_nonneg ht0 hc.le))
  have hM0 : 0 ≤ M := add_nonneg hB0
    (mul_nonneg (div_nonneg hh0 hc.le) (mul_nonneg (by norm_num) ht0))
  have hLK : L ≤ K := by
    have hhL := mul_le_mul_of_nonneg_right hh hLpos.le
    have hzterm := mul_nonneg hz.le (sq_nonneg M)
    have hcross := div_nonneg (mul_nonneg hM0 hB0) hδ.le
    change L ≤ h * L + z * M ^ 2 + M * B / δ
    linarith only [hhL, hzterm, hcross]
  obtain ⟨m, hm, hmT⟩ : ∃ m ∈ thresholdIntegers x, T = divisorCountReal m :=
    thresholdSup_eq_max x hx divisorCountReal
  have hT : 0 < T := by
    rw [hmT]
    exact divisorCountReal_pos hm.1
  have hlogp (n : ℕ) (hn : n ∈ thresholdIntegers x) (p : ℕ) (hpp : p ∈ P n) :
      Real.log 2 ≤ Real.log (p : ℝ) := by
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp n hn p hpp
    exact Real.log_le_log (by norm_num) hpR
  have hlogb (n : ℕ) (hn : n ∈ thresholdIntegers x) (p : ℕ) (hpp : p ∈ P n) :
      Real.log (p : ℝ) ≤ b n p := by
    have haR : (1 : ℝ) ≤ (a n p : ℝ) := by exact_mod_cast ha n hn p hpp
    simpa only [one_mul, b] using
      mul_le_mul_of_nonneg_right haR (hc.le.trans (hlogp n hn p hpp))
  have hb0 (n : ℕ) (hn : n ∈ thresholdIntegers x) (p : ℕ) (hpp : p ∈ P n) :
      0 ≤ b n p := (hc.le.trans (hlogp n hn p hpp)).trans (hlogb n hn p hpp)
  have hvarianceBounds (n : ℕ) (hn : n ∈ thresholdIntegers x) :
      divisorCountReal n / 4 * (∑ p ∈ P n, b n p * Real.log (p : ℝ)) ≤
        divisorDispersionReal n ∧
      divisorDispersionReal n ≤ divisorCountReal n / 4 * (∑ p ∈ P n, b n p ^ 2) := by
    have hvar : divisorDispersionReal n = divisorCountReal n / 12 *
        (∑ p ∈ P n, b n p * (b n p + 2 * Real.log (p : ℝ))) := by
      rw [hvariance n hn]
      apply congrArg (fun r : ℝ => divisorCountReal n / 12 * r)
      apply Finset.sum_congr rfl
      intro p _
      dsimp only [b]
      ring
    have hpoint (p : ℕ) (hpp : p ∈ P n) :
        3 * (b n p * Real.log (p : ℝ)) ≤ b n p * (b n p + 2 * Real.log (p : ℝ)) ∧
        b n p * (b n p + 2 * Real.log (p : ℝ)) ≤ 3 * b n p ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left (hlogb n hn p hpp) (hb0 n hn p hpp)
      constructor <;> nlinarith only [hmul]
    have hleft : 3 * (∑ p ∈ P n, b n p * Real.log (p : ℝ)) ≤
        (∑ p ∈ P n, b n p * (b n p + 2 * Real.log (p : ℝ))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun p hpp => (hpoint p hpp).1
    have hright : (∑ p ∈ P n, b n p * (b n p + 2 * Real.log (p : ℝ))) ≤
        3 * (∑ p ∈ P n, b n p ^ 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun p hpp => (hpoint p hpp).2
    have hscale : 0 ≤ divisorCountReal n / 12 := by
      exact div_nonneg (divisorCountReal_pos hn.1).le (by norm_num)
    rw [hvar]
    constructor
    · calc
        _ = divisorCountReal n / 12 * (3 * (∑ p ∈ P n, b n p * Real.log (p : ℝ))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hleft hscale
    · calc
        _ ≤ divisorCountReal n / 12 * (3 * (∑ p ∈ P n, b n p ^ 2)) :=
          mul_le_mul_of_nonneg_left hright hscale
        _ = _ := by ring
  have hnear (n : ℕ) (hn : n ∈ thresholdIntegers x) (hclose : T / L ≤ divisorCountReal n) :
      (∑ p ∈ (P n).filter (fun p : ℕ => (p : ℝ) < z), b n p) ≤ z * M ∧
      (∑ p ∈ P n, b n p ^ 2) ≤ K := by
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
    have hbudget : (∑ p ∈ P n, b n p) ≤ L :=
      (hlogs n hn).trans_le (Real.log_le_log (lt_of_lt_of_le zero_lt_one hnR) hn.2)
    have hraw := divisor_replacement_bound x n (P n) pool (a n) hn.1 hn.2 hch
      (fun p hpp => (hlogp n hn p hpp).trans (hlogb n hn p hpp)) hbudget
      hpool hcost (hreplace n hn)
    change (∑ p ∈ P n, max 0 (b n p - (h / Real.log 2) * Real.log ((a n p : ℝ) + 1))) ≤
      h * (1 + Real.log (T / divisorCountReal n) / Real.log 2) at hraw
    have hquot : T / divisorCountReal n ≤ L := by
      apply (div_le_iff₀ (divisorCountReal_pos hn.1)).2
      simpa only [mul_comm L (divisorCountReal n)] using (div_le_iff₀ hLpos).1 hclose
    have hloss : Real.log (T / divisorCountReal n) ≤ t := by
      calc
        _ ≤ Real.log L := Real.log_le_log (div_pos hT (divisorCountReal_pos hn.1)) hquot
        _ = t := ht
    have he := hraw.trans (mul_le_mul_of_nonneg_left
      (add_le_add (le_refl (1 : ℝ)) (div_le_div_of_nonneg_right hloss hc.le)) hh0)
    exact factor_weight_bounds (P n) (a n) hh0 hz ht0 hδ hδ_le
      (hp n hn) (ha n hn) hbudget hcap hgap he
  have hupper (n : ℕ) (hn : n ∈ thresholdIntegers x) : divisorDispersionReal n ≤ T / 4 * K := by
    have hUn : divisorCountReal n ≤ T := le_thresholdSup x divisorCountReal hn
    by_cases hclose : T / L ≤ divisorCountReal n
    · calc
        _ ≤ divisorCountReal n / 4 * (∑ p ∈ P n, b n p ^ 2) := (hvarianceBounds n hn).2
        _ ≤ divisorCountReal n / 4 * K := mul_le_mul_of_nonneg_left (hnear n hn hclose).2
          (div_nonneg (divisorCountReal_pos hn.1).le (by norm_num))
        _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hUn (by norm_num))
          (hLpos.le.trans hLK)
    · calc
        _ ≤ divisorCountReal n * (L ^ 2 / 4) := divisorDispersionReal_le x hn
        _ ≤ (T / L) * (L ^ 2 / 4) :=
          mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge hclose)) (by positivity)
        _ = T / 4 * (L ^ 2 / L) := by ring
        _ = T / 4 * L := by
          have hcancel : L ^ 2 / L = L := (div_eq_iff (ne_of_gt hLpos)).2 (pow_two L)
          rw [hcancel]
        _ ≤ _ := mul_le_mul_of_nonneg_left hLK (div_nonneg hT.le (by norm_num))
  have hmpos : 0 < m := hm.1
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hmpos
  have h2m : x < 2 * (m : ℝ) := by
    by_contra! hle
    have hm2x : ((2 * m : ℕ) : ℝ) ≤ x := by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hle
    have hm2 : 2 * m ∈ thresholdIntegers x := ⟨by omega, hm2x⟩
    have hleT : divisorCountReal (2 * m) ≤ T := le_thresholdSup x divisorCountReal hm2
    rw [hmT] at hleT
    exact (not_lt_of_ge hleT) (divisorCountReal_lt_two_mul hmpos)
  have hmlog : L - Real.log 2 ≤ Real.log (m : ℝ) := by
    have hle := Real.log_le_log (lt_of_lt_of_le zero_lt_one hx) h2m.le
    rw [Real.log_mul (by norm_num) (ne_of_gt hmR)] at hle
    change Real.log x - Real.log 2 ≤ Real.log (m : ℝ)
    linarith only [hle]
  have hmnear : T / L ≤ divisorCountReal m := by
    rw [← hmT]
    apply (div_le_iff₀ hLpos).2
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hL hT.le
  let small : Finset ℕ := (P m).filter (fun p : ℕ => (p : ℝ) < z)
  let large : Finset ℕ := (P m).filter (fun p : ℕ => ¬ (p : ℝ) < z)
  have hsmall : (∑ p ∈ small, b m p) ≤ z * M := (hnear m hm hmnear).1
  have hsplit : (∑ p ∈ small, b m p) + (∑ p ∈ large, b m p) = Real.log (m : ℝ) := by
    rw [← hlogs m hm]
    change (∑ p ∈ small, b m p) + (∑ p ∈ large, b m p) = ∑ p ∈ P m, b m p
    dsimp only [small, large]
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hlt : (p : ℝ) < z <;> simp [hlt]
  have hmass : L - Real.log 2 - z * M ≤ ∑ p ∈ large, b m p := by
    linarith only [hmlog, hsplit, hsmall]
  have hlargeCost : Real.log z * (∑ p ∈ large, b m p) ≤
      (∑ p ∈ P m, b m p * Real.log (p : ℝ)) := by
    have hleLarge : (∑ p ∈ large, Real.log z * b m p) ≤
        (∑ p ∈ large, b m p * Real.log (p : ℝ)) := by
      apply Finset.sum_le_sum
      intro p hpl
      have hpp : p ∈ P m ∧ ¬ (p : ℝ) < z := Finset.mem_filter.mp hpl
      rw [mul_comm (Real.log z) (b m p)]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hz (le_of_not_gt hpp.2))
        (hb0 m hm p hpp.1)
    have hsubset : large ⊆ P m := Finset.filter_subset _ _
    have hleAll : (∑ p ∈ large, b m p * Real.log (p : ℝ)) ≤
        (∑ p ∈ P m, b m p * Real.log (p : ℝ)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsubset ?_
      intro p hpp _
      exact mul_nonneg (hb0 m hm p hpp) (hc.le.trans (hlogp m hm p hpp))
    rw [Finset.mul_sum]
    exact hleLarge.trans hleAll
  have hFlo : T / 4 * (Real.log z * (L - Real.log 2 - z * M)) ≤ F := by
    calc
      _ ≤ T / 4 * (∑ p ∈ P m, b m p * Real.log (p : ℝ)) := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hmass hg).trans hlargeCost) (div_nonneg hT.le (by norm_num))
      _ = divisorCountReal m / 4 * (∑ p ∈ P m, b m p * Real.log (p : ℝ)) := by rw [hmT]
      _ ≤ divisorDispersionReal m := (hvarianceBounds m hm).1
      _ ≤ F := le_thresholdSup x divisorDispersionReal hm
  have hFup : F ≤ T / 4 * K := by
    have hne : (divisorDispersionReal '' thresholdIntegers x).Nonempty :=
      ⟨divisorDispersionReal m, m, hm, rfl⟩
    apply csSup_le hne
    rintro _ ⟨n, hn, rfl⟩
    exact hupper n hn
  exact ⟨hT, hFlo, hFup⟩

set_option maxHeartbeats 1000000 in
private theorem eventual_divisor_parameters :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ x : ℝ in atTop,
      let L := Real.log x
      let t := Real.log L
      let h := t + 2 * Real.log t
      let g := t - 4 * Real.log t
      let z := L / t ^ 4
      let y := L * t ^ 2
      1 ≤ x ∧ 1 ≤ L ∧ 1 ≤ t ∧ 1 ≤ h ∧ Real.log 2 ≤ h ∧
        0 < z ∧ 0 ≤ Real.log z ∧ Real.log z = g ∧
        6 ≤ y ∧ Real.log y = h ∧
        1 + L / Real.log 2 ≤ Real.exp (2 * t) ∧
        (h / Real.log 2) * (Real.log 3 / 2) ≤ (1 - δ) * Real.log z ∧
        2 * (L / Real.log 2) * h ≤ Real.log 2 * y / 3 := by
  let c : ℝ := Real.log 2
  let θ : ℝ := (Real.log 3 / 2) / c
  let δ : ℝ := (1 - θ) / 2
  have hc : 0 < c := Real.log_pos (by norm_num)
  have hlog3 : 0 ≤ Real.log (3 : ℝ) := Real.log_nonneg (by norm_num)
  have hθ0 : 0 ≤ θ := div_nonneg (div_nonneg hlog3 (by norm_num)) hc.le
  have hθ1 : θ < 1 := by
    have hlt : Real.log (3 : ℝ) < Real.log (4 : ℝ) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow] at hlt
    have hlt' : Real.log (3 : ℝ) < 2 * c := by
      simpa only [c, Nat.cast_ofNat] using hlt
    change (Real.log (3 : ℝ) / 2) / c < 1
    apply (div_lt_iff₀ hc).2
    rw [one_mul]
    linarith only [hlt']
  have hδ : 0 < δ := div_pos (sub_pos.mpr hθ1) (by norm_num)
  have hδone : δ ≤ 1 := by
    change (1 - θ) / 2 ≤ 1
    linarith only [hθ0]
  refine ⟨δ, hδ, hδone, ?_⟩
  have htend : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hlogRatio : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
    have hcomp : Tendsto (fun t : ℝ => (Real.log t) ^ (1 : ℕ) * Real.exp (-Real.log t))
        atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp Real.tendsto_log_atTop
    refine Tendsto.congr' ?_ hcomp
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [pow_one, Real.exp_neg, Real.exp_log ht, div_eq_mul_inv]
  have hLlarge : ∀ᶠ x : ℝ in atTop, max 6 (1 + c⁻¹) ≤ Real.log x :=
    (tendsto_atTop.1 Real.tendsto_log_atTop) _
  have htlarge : ∀ᶠ x : ℝ in atTop, max 1 (max c (12 / c ^ 2)) ≤ Real.log (Real.log x) :=
    (tendsto_atTop.1 htend) _
  have hsmall : ∀ᶠ x : ℝ in atTop,
      dist (Real.log (Real.log (Real.log x)) / Real.log (Real.log x)) 0 < δ / 6 :=
    (Metric.tendsto_nhds.1 (hlogRatio.comp htend)) _ (div_pos hδ (by norm_num))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hLlarge, htlarge, hsmall] with x hx hLx htx hclose
  let L : ℝ := Real.log x
  let t : ℝ := Real.log L
  let h : ℝ := t + 2 * Real.log t
  let g : ℝ := t - 4 * Real.log t
  let z : ℝ := L / t ^ 4
  let y : ℝ := L * t ^ 2
  have hLpair : 6 ≤ L ∧ 1 + c⁻¹ ≤ L := by
    simpa only [max_le_iff] using hLx
  obtain ⟨hLsix, hLcap⟩ := hLpair
  have htPair : 1 ≤ t ∧ c ≤ t ∧ 12 / c ^ 2 ≤ t := by
    simpa only [max_le_iff] using htx
  obtain ⟨htone, htc, htsupply⟩ := htPair
  have hLone : 1 ≤ L := by linarith only [hLsix]
  have hLpos : 0 < L := zero_lt_one.trans_le hLone
  have htpos : 0 < t := zero_lt_one.trans_le htone
  have hlog0 : 0 ≤ Real.log t := Real.log_nonneg htone
  have hratio : Real.log t / t < δ / 6 := by
    change dist (Real.log t / t) 0 < δ / 6 at hclose
    rw [Real.dist_eq, sub_zero, abs_lt] at hclose
    exact hclose.2
  have hlogBudget : 6 * Real.log t ≤ δ * t := by
    have hmul := (div_le_iff₀ htpos).1 hratio.le
    calc
      6 * Real.log t ≤ 6 * ((δ / 6) * t) :=
        mul_le_mul_of_nonneg_left hmul (by norm_num)
      _ = δ * t := by ring
  have hδt : δ * t ≤ t := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hδone htpos.le
  have hth : t ≤ h := by
    change t ≤ t + 2 * Real.log t
    linarith only [hlog0]
  have hhUpper : h ≤ 2 * t := by
    change t + 2 * Real.log t ≤ 2 * t
    linarith only [hlog0, hδt, hlogBudget]
  have hz : 0 < z := div_pos hLpos (pow_pos htpos _)
  have hzlog : Real.log z = g := by
    change Real.log (L / t ^ 4) = t - 4 * Real.log t
    rw [Real.log_div (ne_of_gt hLpos) (pow_ne_zero _ (ne_of_gt htpos)), Real.log_pow]; norm_num [t]
  have hg : 0 ≤ Real.log z := by
    rw [hzlog]
    change 0 ≤ t - 4 * Real.log t
    linarith only [hlog0, hδt, hlogBudget]
  have htSquare : 1 ≤ t ^ 2 := by
    rw [pow_two]
    simpa only [one_mul] using mul_le_mul htone htone (zero_le_one : (0 : ℝ) ≤ 1) htpos.le
  have hy : 6 ≤ y := by
    calc
      (6 : ℝ) ≤ L := hLsix
      _ = L * 1 := (mul_one L).symm
      _ ≤ y := mul_le_mul_of_nonneg_left htSquare hLpos.le
  have hylog : Real.log y = h := by
    change Real.log (L * t ^ 2) = t + 2 * Real.log t
    rw [Real.log_mul (ne_of_gt hLpos) (pow_ne_zero _ (ne_of_gt htpos)), Real.log_pow]; norm_num [t]
  have hcap : 1 + L / c ≤ Real.exp (2 * t) := by
    calc
      1 + L / c ≤ L + L / c := add_le_add hLone (le_refl (L / c))
      _ = L * (1 + c⁻¹) := by rw [mul_add, mul_one, div_eq_mul_inv]
      _ ≤ L * L := mul_le_mul_of_nonneg_left hLcap hLpos.le
      _ = Real.exp (2 * t) := by
        rw [two_mul, Real.exp_add, show Real.exp t = L from Real.exp_log hLpos]
  have hgap : (h / c) * (Real.log 3 / 2) ≤ (1 - δ) * Real.log z := by
    have hθlog : θ * Real.log t ≤ Real.log t := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hθ1.le hlog0
    have hδlog : (1 - δ) * Real.log t ≤ Real.log t := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (sub_le_self (1 : ℝ) hδ.le) hlog0
    have hidentity : θ * t + δ * t = (1 - δ) * t := by
      dsimp only [δ]
      ring
    calc
      (h / c) * (Real.log 3 / 2) = θ * h := by dsimp only [θ]; ring
      _ = θ * t + 2 * (θ * Real.log t) := by dsimp only [h]; ring
      _ ≤ θ * t + 2 * Real.log t := by linarith only [hθlog]
      _ ≤ (1 - δ) * t - 4 * ((1 - δ) * Real.log t) := by
        nlinarith only [hδlog, hidentity, hlogBudget]
      _ = (1 - δ) * g := by dsimp only [g]; ring
      _ = (1 - δ) * Real.log z := by rw [hzlog]
  have hsupply : 2 * (L / c) * h ≤ c * y / 3 := by
    have hcSquare : 0 < c ^ 2 := pow_pos hc _
    have hlarge : 12 ≤ t * c ^ 2 := (div_le_iff₀ hcSquare).1 htsupply
    have hscale : 0 ≤ 2 * (L / c) := mul_nonneg (by norm_num) (div_nonneg hLpos.le hc.le)
    have hfactor : 0 ≤ L * t / (3 * c) :=
      div_nonneg (mul_nonneg hLpos.le htpos.le) (mul_nonneg (by norm_num) hc.le)
    calc
      2 * (L / c) * h ≤ 2 * (L / c) * (2 * t) := mul_le_mul_of_nonneg_left hhUpper hscale
      _ = 12 * (L * t / (3 * c)) := by field_simp [ne_of_gt hc]; ring
      _ ≤ (t * c ^ 2) * (L * t / (3 * c)) := mul_le_mul_of_nonneg_right hlarge hfactor
      _ = c * y / 3 := by dsimp only [y]; field_simp [ne_of_gt hc]
  exact ⟨hx, hLone, htone, htone.trans hth, htc.trans hth, hz, hg, hzlog, hy, hylog,
    hcap, hgap, hsupply⟩

end MaximalLogarithmicDivisorDispersion

namespace MaximalLogarithmicDivisorDispersion

theorem prime_pool (L h y : ℝ) (hy : 6 ≤ y) (hlog : Real.log y = h)
    (hs : 2 * (L / Real.log 2) * h ≤ Real.log 2 * y / 3) :
    2 * (L / Real.log 2) ≤ ((Nat.primesLE ⌊y⌋₊).card : ℝ) ∧
      ∀ q ∈ Nat.primesLE ⌊y⌋₊, Real.log (q : ℝ) ≤ h := by
  have hy_one : 1 < y := by linarith only [hy]
  have hy_nonneg : 0 ≤ y := by linarith only [hy]
  have hy_add_pos : 0 < y + 2 := by linarith only [hy]
  have hlog_pos : 0 < Real.log y := Real.log_pos hy_one
  have hlog_eight : Real.log 8 = 3 * Real.log 2 := by
    have hpow : (2 : ℝ) ^ (3 : ℕ) = 8 := by norm_num
    calc
      Real.log 8 = Real.log ((2 : ℝ) ^ (3 : ℕ)) :=
        congrArg Real.log hpow.symm
      _ = 3 * Real.log 2 := by simp only [Real.log_pow, Nat.cast_ofNat]
  have hlog_upper : Real.log (y + 2) ≤ 3 * Real.log 2 + (y - 6) / 8 := by
    have hbound := Real.log_le_sub_one_of_pos
      (div_pos hy_add_pos (by norm_num : (0 : ℝ) < 8))
    rw [Real.log_div (ne_of_gt hy_add_pos) (by norm_num : (8 : ℝ) ≠ 0),
      hlog_eight] at hbound
    linarith only [hbound]
  have hhalf : (1 / 2 : ℝ) < 0.6931471803 := by norm_num
  have hlog_two : (1 / 2 : ℝ) < Real.log 2 :=
    hhalf.trans Real.log_two_gt_d9
  have hslope : 0 ≤ 2 * Real.log 2 / 3 - 1 / 8 := by
    linarith only [hlog_two]
  have hproduct := mul_nonneg (sub_nonneg.mpr hy) hslope
  have hnum : Real.log 2 * y / 3 ≤
      (y - 1) * Real.log 2 - Real.log (y + 2) := by
    nlinarith only [hproduct, hlog_upper]
  have hpi :
      ((y - 1) * Real.log 2 - Real.log (y + 2)) / Real.log y ≤
        ((Nat.primesLE ⌊y⌋₊).card : ℝ) := by
    simpa only [Nat.primesLE_card_eq_primeCounting] using Chebyshev.pi_ge' hy_one
  refine ⟨?_, ?_⟩
  · calc
      2 * (L / Real.log 2) ≤
          ((y - 1) * Real.log 2 - Real.log (y + 2)) / Real.log y := by
        apply (le_div_iff₀ hlog_pos).2
        rw [hlog]
        exact hs.trans hnum
      _ ≤ ((Nat.primesLE ⌊y⌋₊).card : ℝ) := hpi
  · intro q hq
    have hq_mem : q ≤ ⌊y⌋₊ ∧ q.Prime := by
      simpa only [Nat.mem_primesLE] using hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := by
      exact_mod_cast hq_mem.2.pos
    have hq_floor : (q : ℝ) ≤ (⌊y⌋₊ : ℝ) := by
      exact_mod_cast hq_mem.1
    rw [← hlog]
    exact Real.log_le_log hq_pos (hq_floor.trans (Nat.floor_le hy_nonneg))

end MaximalLogarithmicDivisorDispersion

open scoped BigOperators

namespace MaximalLogarithmicDivisorDispersion

noncomputable def cmoment (n : ℕ) (u : ℝ) : ℝ :=
  ∑ d ∈ n.divisors, (Real.log (d : ℝ) - Real.log (n : ℝ) / 2 + u) ^ 2

noncomputable def dcount (n : ℕ) : ℝ :=
  (n.divisors.card : ℝ)

private theorem sum_range_cast_succ (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), (i : ℝ)) =
      (k : ℝ) * ((k : ℝ) + 1) / 2 := by
  induction k with
  | zero =>
    rw [Finset.sum_range_succ]
    norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

private theorem sum_range_cast_sq_succ (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), (i : ℝ) ^ 2) =
      (k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / 6 := by
  induction k with
  | zero =>
    rw [Finset.sum_range_succ]
    norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

theorem count_prime (p k : ℕ) (hp : p.Prime) :
    dcount (p ^ k) = (k : ℝ) + 1 := by
  simp only [dcount, Nat.divisors_prime_pow hp k, Finset.card_map,
    Finset.card_range, Nat.cast_add, Nat.cast_one]

theorem moment_prime (p k : ℕ) (hp : p.Prime) (u : ℝ) :
    cmoment (p ^ k) u =
      dcount (p ^ k) *
        (u ^ 2 + (k : ℝ) * ((k : ℝ) + 2) * Real.log (p : ℝ) ^ 2 / 12) := by
  rw [cmoment, Nat.sum_divisors_prime_pow hp, count_prime p k hp]
  simp only [Nat.cast_pow, Real.log_pow]
  let L : ℝ := Real.log (p : ℝ)
  let v : ℝ := u - (k : ℝ) * L / 2
  calc
    (∑ i ∈ Finset.range (k + 1),
        ((i : ℝ) * L - (k : ℝ) * L / 2 + u) ^ 2) =
      ∑ i ∈ Finset.range (k + 1),
        ((i : ℝ) ^ 2 * L ^ 2 + (i : ℝ) * (2 * L * v) + v ^ 2) := by
          apply Finset.sum_congr rfl
          intro i _
          dsimp only [v]
          ring
    _ = ((k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / 6) * L ^ 2 +
        ((k : ℝ) * ((k : ℝ) + 1) / 2) * (2 * L * v) +
        ((k : ℝ) + 1) * v ^ 2 := by
          simp only [Finset.sum_add_distrib, ← Finset.sum_mul, sum_range_cast_sq_succ,
            sum_range_cast_succ, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            Nat.cast_add, Nat.cast_one]
    _ = ((k : ℝ) + 1) *
        (u ^ 2 + (k : ℝ) * ((k : ℝ) + 2) * L ^ 2 / 12) := by
          dsimp only [v]
          ring

theorem moment_mul (m n : ℕ) (hc : m.Coprime n) (u : ℝ) :
    cmoment (m * n) u =
      ∑ a ∈ m.divisors, cmoment n (Real.log (a : ℝ) - Real.log (m : ℝ) / 2 + u) := by
  let s : Finset (ℕ × ℕ) := m.divisors.product n.divisors
  let f : ℕ × ℕ → ℕ := fun a => a.1 * a.2
  have hf : Set.InjOn f (↑s : Set (ℕ × ℕ)) := by
    intro a ha b hb hab
    change a ∈ m.divisors.product n.divisors at ha
    change b ∈ m.divisors.product n.divisors at hb
    change a.1 * a.2 = b.1 * b.2 at hab
    obtain ⟨ha₁, ha₂⟩ := Finset.mem_product.mp ha
    obtain ⟨hb₁, hb₂⟩ := Finset.mem_product.mp hb
    have hc₁ : a.1.Coprime b.2 :=
      (hc.of_dvd_left (Nat.dvd_of_mem_divisors ha₁)).of_dvd_right
        (Nat.dvd_of_mem_divisors hb₂)
    have hc₂ : b.1.Coprime a.2 :=
      (hc.of_dvd_left (Nat.dvd_of_mem_divisors hb₁)).of_dvd_right
        (Nat.dvd_of_mem_divisors ha₂)
    have hab_dvd : a.1 ∣ b.1 * b.2 := by
      rw [← hab]
      exact ⟨a.2, rfl⟩
    have hba_dvd : b.1 ∣ a.1 * a.2 := by
      rw [hab]
      exact ⟨b.2, rfl⟩
    have hfirst : a.1 = b.1 :=
      Nat.dvd_antisymm (hc₁.dvd_of_dvd_mul_right hab_dvd) (hc₂.dvd_of_dvd_mul_right hba_dvd)
    have hsecond : a.2 = b.2 :=
      (Nat.mul_right_inj (ne_of_gt (Nat.pos_of_mem_divisors ha₁))).mp
        (hab.trans (congrArg (fun c : ℕ => c * b.2) hfirst.symm))
    exact Prod.ext hfirst hsecond
  have hsubset : s.image f ⊆ (m * n).divisors := by
    intro d hd
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
    change a ∈ m.divisors.product n.divisors at ha
    obtain ⟨ha₁, ha₂⟩ := Finset.mem_product.mp ha
    have hm := Nat.mem_divisors.mp ha₁
    have hn := Nat.mem_divisors.mp ha₂
    change a.1 * a.2 ∈ (m * n).divisors
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul hm.1 hn.1, mul_ne_zero hm.2 hn.2⟩
  have hcard : (s.image f).card = (m * n).divisors.card := by
    calc
      (s.image f).card = s.card := Finset.card_image_of_injOn hf
      _ = m.divisors.card * n.divisors.card := Finset.card_product m.divisors n.divisors
      _ = (m * n).divisors.card := (hc.card_divisors_mul).symm
  have himage : s.image f = (m * n).divisors :=
    Finset.eq_of_subset_of_card_le hsubset (le_of_eq hcard.symm)
  simp only [cmoment]
  rw [← himage, Finset.sum_image hf]
  dsimp only [s, f]
  refine Eq.trans (Finset.sum_product m.divisors n.divisors (fun x : ℕ × ℕ =>
    (Real.log ((x.1 * x.2 : ℕ) : ℝ) - Real.log ((m * n : ℕ) : ℝ) / 2 + u) ^ 2)) ?_
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  have ha₀ : (a : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Nat.pos_of_mem_divisors ha))
  have hb₀ : (b : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Nat.pos_of_mem_divisors hb))
  have hm₀ : (m : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.mem_divisors.mp ha).2
  have hn₀ : (n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.mem_divisors.mp hb).2
  simp only [Nat.cast_mul]
  rw [Real.log_mul ha₀ hb₀, Real.log_mul hm₀ hn₀]
  ring

end MaximalLogarithmicDivisorDispersion

open scoped BigOperators

namespace MaximalLogarithmicDivisorDispersion

private theorem dcount_mul (m n : ℕ) (hc : m.Coprime n) :
    dcount (m * n) = dcount m * dcount n := by
  unfold dcount
  rw [hc.card_divisors_mul, Nat.cast_mul]

private theorem prime_pow_coprime_prod (s : Finset ℕ) (a : ℕ → ℕ)
    {p : ℕ} (hp : Nat.Prime p) (hps : p ∉ s)
    (hs : ∀ q ∈ s, Nat.Prime q) :
    (p ^ a p).Coprime (∏ q ∈ s, q ^ a q) := by
  apply Nat.Coprime.prod_right
  intro q hq
  have hpq : p ≠ q := fun h => hps (h.symm ▸ hq)
  have hc : p.Coprime q := (Nat.coprime_primes hp (hs q hq)).mpr hpq
  have hpow : (p ^ a p).Coprime q := Nat.Coprime.pow_left (a p) hc
  exact (Nat.Coprime.pow_left (a q) hpow.symm).symm

theorem moment_prod (s : Finset ℕ) (a : ℕ → ℕ) (hp : ∀ p ∈ s, Nat.Prime p)
    (u : ℝ) :
    cmoment (∏ p ∈ s, p ^ a p) u = dcount (∏ p ∈ s, p ^ a p) *
      (u ^ 2 + (∑ p ∈ s, (a p : ℝ) * ((a p : ℝ) + 2) * Real.log (p : ℝ) ^ 2) / 12) := by
  revert hp u
  induction s using Finset.induction_on with
  | empty =>
      intro _ u
      simp only [Finset.prod_empty, Finset.sum_empty, cmoment, dcount, Nat.divisors_one,
        Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, Real.log_one,
        zero_div, sub_zero, zero_add, add_zero, one_mul]
  | @insert p s hps ih =>
      intro hp u
      have hprime : Nat.Prime p := hp p (Finset.mem_insert_self p s)
      have hrest : ∀ q ∈ s, Nat.Prime q :=
        fun q hq => hp q (Finset.mem_insert_of_mem hq)
      let m : ℕ := p ^ a p
      let n : ℕ := ∏ q ∈ s, q ^ a q
      let primeWeight : ℝ := (a p : ℝ) * ((a p : ℝ) + 2) * Real.log (p : ℝ) ^ 2
      let restWeight : ℝ :=
        ∑ q ∈ s, (a q : ℝ) * ((a q : ℝ) + 2) * Real.log (q : ℝ) ^ 2
      have hc : m.Coprime n := prime_pow_coprime_prod s a hprime hps hrest
      have hm : cmoment m u = dcount m * (u ^ 2 + primeWeight / 12) :=
        moment_prime p (a p) hprime u
      have hn (v : ℝ) : cmoment n v = dcount n * (v ^ 2 + restWeight / 12) :=
        ih hrest v
      simp only [Finset.prod_insert hps, Finset.sum_insert hps]
      change cmoment (m * n) u =
        dcount (m * n) * (u ^ 2 + (primeWeight + restWeight) / 12)
      calc
        cmoment (m * n) u =
            ∑ d ∈ m.divisors,
              dcount n * ((Real.log (d : ℝ) - Real.log (m : ℝ) / 2 + u) ^ 2 +
                restWeight / 12) := by
          rw [moment_mul m n hc]
          simp only [hn]
        _ = dcount n * (cmoment m u + dcount m * (restWeight / 12)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
          simp only [cmoment, dcount, Finset.sum_const, nsmul_eq_mul]
        _ = dcount (m * n) * (u ^ 2 + (primeWeight + restWeight) / 12) := by
          rw [hm, dcount_mul m n hc]
          ring

theorem count_prod (s : Finset ℕ) (a : ℕ → ℕ) (hp : ∀ p ∈ s, Nat.Prime p) :
    dcount (∏ p ∈ s, p ^ a p) = ∏ p ∈ s, ((a p : ℝ) + 1) := by
  revert hp
  induction s using Finset.induction_on with
  | empty =>
      intro _
      simp only [Finset.prod_empty, dcount, Nat.divisors_one, Finset.card_singleton,
        Nat.cast_one]
  | @insert p s hps ih =>
      intro hp
      have hprime : Nat.Prime p := hp p (Finset.mem_insert_self p s)
      have hrest : ∀ q ∈ s, Nat.Prime q :=
        fun q hq => hp q (Finset.mem_insert_of_mem hq)
      have hc : (p ^ a p).Coprime (∏ q ∈ s, q ^ a q) :=
        prime_pow_coprime_prod s a hprime hps hrest
      simp only [Finset.prod_insert hps]
      rw [dcount_mul _ _ hc, count_prime p (a p) hprime, ih hrest]

theorem log_prod_pow (s : Finset ℕ) (a : ℕ → ℕ) (hp : ∀ p ∈ s, Nat.Prime p) :
    Real.log ((∏ p ∈ s, p ^ a p : ℕ) : ℝ) =
      ∑ p ∈ s, (a p : ℝ) * Real.log (p : ℝ) := by
  have hne : ∀ p ∈ s, (p : ℝ) ^ a p ≠ 0 := by
    intro p hmem
    have hpos : 0 < (p : ℝ) := by
      exact_mod_cast (hp p hmem).pos
    exact pow_ne_zero _ (ne_of_gt hpos)
  simp only [Nat.cast_prod, Nat.cast_pow]
  rw [Real.log_prod hne]
  simp only [Real.log_pow]

end MaximalLogarithmicDivisorDispersion

open scoped BigOperators

namespace MaximalLogarithmicDivisorDispersion

private theorem swap_dcount_mul (m n : ℕ) (hc : m.Coprime n) :
    dcount (m * n) = dcount m * dcount n := by
  unfold dcount
  rw [hc.card_divisors_mul, Nat.cast_mul]

private theorem swap_prime_power_products_coprime (A B : Finset ℕ) (a b : ℕ → ℕ)
    (hA : ∀ p ∈ A, Nat.Prime p) (hB : ∀ q ∈ B, Nat.Prime q)
    (hne : ∀ p ∈ A, ∀ q ∈ B, p ≠ q) :
    (∏ p ∈ A, p ^ a p).Coprime (∏ q ∈ B, q ^ b q) := by
  apply Nat.Coprime.prod_right
  intro q hq
  apply Nat.Coprime.symm
  apply Nat.Coprime.prod_right
  intro p hp
  have hpq : p.Coprime q :=
    (Nat.coprime_primes (hA p hp) (hB q hq)).mpr (hne p hp q hq)
  have hpow : (p ^ a p).Coprime q := Nat.Coprime.pow_left (a p) hpq
  exact Nat.Coprime.pow_left (b q) hpow.symm

theorem swap_primes (n : ℕ) (hn : 0 < n) (S Q : Finset ℕ) (hS : S ⊆ n.primeFactors)
    (hpr : ∀ q ∈ Q, Nat.Prime q) (hnew : ∀ q ∈ Q, q ∉ n.primeFactors)
    (hcost : (∑ q ∈ Q, Real.log (q : ℝ)) ≤
      (∑ p ∈ S, (n.factorization p : ℝ) * Real.log (p : ℝ))) :
    ∃ m : ℕ, 0 < m ∧ m ≤ n ∧ dcount n * (2 : ℝ) ^ Q.card ≤
      dcount m * (∏ p ∈ S, ((n.factorization p : ℝ) + 1)) := by
  let A : Finset ℕ := n.primeFactors \ S
  let u : ℕ := ∏ p ∈ A, p ^ n.factorization p
  let v : ℕ := ∏ p ∈ S, p ^ n.factorization p
  let w : ℕ := ∏ q ∈ Q, q ^ (1 : ℕ)

  have hAmem (p : ℕ) (hp : p ∈ A) : p ∈ n.primeFactors ∧ p ∉ S := by
    change p ∈ n.primeFactors \ S at hp
    exact Finset.mem_sdiff.mp hp
  have hAprime : ∀ p ∈ A, Nat.Prime p :=
    fun p hp => Nat.prime_of_mem_primeFactors (hAmem p hp).1
  have hSprime : ∀ p ∈ S, Nat.Prime p :=
    fun p hp => Nat.prime_of_mem_primeFactors (hS hp)

  have huv : u * v = n := by
    change (∏ p ∈ n.primeFactors \ S, p ^ n.factorization p) *
      (∏ p ∈ S, p ^ n.factorization p) = n
    exact (Finset.prod_sdiff (f := fun p : ℕ => p ^ n.factorization p) hS).trans
      (Nat.prod_primeFactors_pow_factorization (ne_of_gt hn)).symm
  have huvCoprime : u.Coprime v := by
    refine swap_prime_power_products_coprime A S (fun p => n.factorization p)
      (fun p => n.factorization p) hAprime hSprime ?_
    intro p hp q hq hpq
    subst q
    exact (hAmem p hp).2 hq
  have huwCoprime : u.Coprime w := by
    refine swap_prime_power_products_coprime A Q (fun p => n.factorization p)
      (fun _ => 1) hAprime hpr ?_
    intro p hp q hq hpq
    subst q
    exact hnew p hq (hAmem p hp).1

  have hprod_pos (T : Finset ℕ) (a : ℕ → ℕ) (hp : ∀ p ∈ T, Nat.Prime p) :
      0 < (∏ p ∈ T, p ^ a p) :=
    Finset.prod_pos (fun p hpT => pow_pos (hp p hpT).pos _)
  have hu : 0 < u := hprod_pos A (fun p => n.factorization p) hAprime
  have hv : 0 < v := hprod_pos S (fun p => n.factorization p) hSprime
  have hw : 0 < w := hprod_pos Q (fun _ => 1) hpr
  have hvReal : 0 < (v : ℝ) := by exact_mod_cast hv
  have hwReal : 0 < (w : ℝ) := by exact_mod_cast hw
  have hlogv : Real.log (v : ℝ) =
      ∑ p ∈ S, (n.factorization p : ℝ) * Real.log (p : ℝ) :=
    log_prod_pow S (fun p => n.factorization p) hSprime
  have hlogw : Real.log (w : ℝ) = ∑ q ∈ Q, Real.log (q : ℝ) := by
    simpa only [Nat.cast_one, one_mul] using (log_prod_pow Q (fun _ => 1) hpr)
  have hwv : w ≤ v := by
    have hlog : Real.log (w : ℝ) ≤ Real.log (v : ℝ) := by
      rw [hlogw, hlogv]
      exact hcost
    have hle : (w : ℝ) ≤ (v : ℝ) := (Real.log_le_log_iff hwReal hvReal).mp hlog
    exact_mod_cast hle

  have hcountn : dcount n = dcount u * dcount v :=
    (congrArg dcount huv.symm).trans (swap_dcount_mul u v huvCoprime)
  have hcountv : dcount v = ∏ p ∈ S, ((n.factorization p : ℝ) + 1) :=
    count_prod S (fun p => n.factorization p) hSprime
  have hcountw : dcount w = (2 : ℝ) ^ Q.card := by
    calc
      dcount w = ∏ _q ∈ Q, ((1 : ℝ) + 1) := by
        simpa only [Nat.cast_one] using (count_prod Q (fun _ => 1) hpr)
      _ = (2 : ℝ) ^ Q.card := by
        norm_num [Finset.prod_const]

  refine ⟨u * w, mul_pos hu hw, ?_, ?_⟩
  · exact (Nat.mul_le_mul_left u hwv).trans_eq huv
  · apply le_of_eq
    rw [hcountn, ← hcountw, ← hcountv, swap_dcount_mul u w huwCoprime]
    ring

end MaximalLogarithmicDivisorDispersion

open scoped BigOperators

namespace MaximalLogarithmicDivisorDispersion

private theorem factorization_log_identity (n : ℕ) (hn : 0 < n) :
    (∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ)) =
      Real.log (n : ℝ) := by
  calc
    _ = Real.log ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℝ) :=
      (log_prod_pow n.primeFactors (fun p => n.factorization p)
        (fun _ hp => Nat.prime_of_mem_primeFactors hp)).symm
    _ = Real.log (n : ℝ) :=
      congrArg (fun m : ℕ => Real.log (m : ℝ))
        (Nat.prod_primeFactors_pow_factorization (ne_of_gt hn)).symm

private theorem factorization_dispersion_identity (n : ℕ) (hn : 0 < n) :
    divisorDispersionReal n = divisorCountReal n / 12 *
      (∑ p ∈ n.primeFactors, (n.factorization p : ℝ) *
        ((n.factorization p : ℝ) + 2) * Real.log (p : ℝ) ^ 2) := by
  let m : ℕ := ∏ p ∈ n.primeFactors, p ^ n.factorization p
  let W : ℝ := ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) *
    ((n.factorization p : ℝ) + 2) * Real.log (p : ℝ) ^ 2
  have hm : m = n := (Nat.prod_primeFactors_pow_factorization (ne_of_gt hn)).symm
  have hprime : ∀ p ∈ n.primeFactors, Nat.Prime p :=
    fun _ hp => Nat.prime_of_mem_primeFactors hp
  calc
    divisorDispersionReal n = cmoment n 0 := by
      simp only [divisorDispersionReal, cmoment, add_zero]
    _ = cmoment m 0 := congrArg (fun k : ℕ => cmoment k 0) hm.symm
    _ = dcount m * ((0 : ℝ) ^ 2 + W / 12) :=
      moment_prod n.primeFactors (fun p => n.factorization p) hprime 0
    _ = dcount n * ((0 : ℝ) ^ 2 + W / 12) :=
      congrArg (fun k : ℕ => dcount k * ((0 : ℝ) ^ 2 + W / 12)) hm
    _ = divisorCountReal n / 12 * W := by
      change dcount n * ((0 : ℝ) ^ 2 + W / 12) = dcount n / 12 * W
      ring

private theorem factorization_asymptotic :
    Filter.Tendsto (fun x : ℝ => thresholdSup x divisorDispersionReal /
      (thresholdSup x divisorCountReal * Real.log x * Real.log (Real.log x)))
      Filter.atTop (nhds (1 / 4 : ℝ)) := by
  obtain ⟨δ, hδ, hδle, hevent⟩ := eventual_divisor_parameters
  refine tendsto_of_logarithmic_divisor_bounds
    (fun x => thresholdSup x divisorDispersionReal)
    (fun x => thresholdSup x divisorCountReal) hδ ?_
  filter_upwards [hevent] with x hx
  let L : ℝ := Real.log x
  let t : ℝ := Real.log L
  let h : ℝ := t + 2 * Real.log t
  let g : ℝ := t - 4 * Real.log t
  let z : ℝ := L / t ^ 4
  let y : ℝ := L * t ^ 2
  change 1 ≤ x ∧ 1 ≤ L ∧ 1 ≤ t ∧ 1 ≤ h ∧ Real.log 2 ≤ h ∧
    0 < z ∧ 0 ≤ Real.log z ∧ Real.log z = g ∧
    6 ≤ y ∧ Real.log y = h ∧
    1 + L / Real.log 2 ≤ Real.exp (2 * t) ∧
    (h / Real.log 2) * (Real.log 3 / 2) ≤ (1 - δ) * Real.log z ∧
    2 * (L / Real.log 2) * h ≤ Real.log 2 * y / 3 at hx
  obtain ⟨hx1, hL, ht1, hh, hch, hz, hg, hlogz, hy, hylog, hcap, hgap, hsupply⟩ := hx
  let pool : Finset ℕ := Nat.primesLE ⌊y⌋₊
  obtain ⟨hpool, hcost⟩ := prime_pool L h y hy hylog hsupply
  have hbounds := divisor_dispersion_bounds_of_replacements x t h z δ
    Nat.primeFactors (fun n p => n.factorization p) pool
    hx1 hL rfl (zero_le_one.trans ht1) hh hch hz hg hδ hδle hcap hgap hpool hcost
    (fun _ _ _ hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    (by
      intro n hn p hp
      have hnpos : 0 < n := hn.1
      exact Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp)
        (ne_of_gt hnpos) (Nat.dvd_of_mem_primeFactors hp))
    (fun n hn => factorization_log_identity n hn.1)
    (fun n hn => factorization_dispersion_identity n hn.1)
    (by
      intro n hn S hS Q hQ hbudget
      have hpr : ∀ q ∈ Q, Nat.Prime q := by
        intro q hq
        have hqPool : q ∈ Nat.primesLE ⌊y⌋₊ := (Finset.mem_sdiff.mp (hQ hq)).1
        have hqMem : q ≤ ⌊y⌋₊ ∧ q.Prime := by
          simpa only [Nat.mem_primesLE] using hqPool
        exact hqMem.2
      have hnew : ∀ q ∈ Q, q ∉ n.primeFactors :=
        fun q hq => (Finset.mem_sdiff.mp (hQ hq)).2
      obtain ⟨m, hmpos, hmn, hmcount⟩ := swap_primes n hn.1 S Q hS hpr hnew hbudget
      have hmnReal : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      exact ⟨m, ⟨hmpos, hmnReal.trans hn.2⟩, hmcount⟩)
  let B : ℝ := h * (1 + t / Real.log 2)
  let M : ℝ := B + (h / Real.log 2) * (2 * t)
  change 0 < thresholdSup x divisorCountReal ∧
    thresholdSup x divisorCountReal / 4 * (Real.log z * (L - Real.log 2 - z * M)) ≤
      thresholdSup x divisorDispersionReal ∧
    thresholdSup x divisorDispersionReal ≤ thresholdSup x divisorCountReal / 4 *
      (h * L + z * M ^ 2 + M * B / δ) at hbounds
  rw [hlogz] at hbounds
  exact hbounds

end MaximalLogarithmicDivisorDispersion

section

open MaximalLogarithmicDivisorDispersion

public theorem maximal_logarithmic_divisor_dispersion_asymptotic :
    Filter.Tendsto (fun x : ℝ => sSup (Set.image (fun n : ℕ => (Nat.divisors n).sum (fun d => (Real.log (d : ℝ) - Real.log (n : ℝ) / 2) ^ 2)) {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ x}) / (sSup (Set.image (fun n : ℕ => ((Nat.divisors n).card : ℝ)) {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ x}) * Real.log x * Real.log (Real.log x))) Filter.atTop (nhds (1 / 4 : ℝ)) := by
  exact MaximalLogarithmicDivisorDispersion.factorization_asymptotic

end
