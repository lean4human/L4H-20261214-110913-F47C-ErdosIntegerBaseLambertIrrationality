import Mathlib

/-
Copyright (c) 2026 Will Cook. All rights reserved.
Authors: Will Cook
SPDX-License-Identifier: Apache-2.0
Adapted from CertificateKernel.lean. The retained declarations establish
Erdős's 1948 integer-base Lambert series result via weighted divisor blocks.
The original Apache-2.0 license accompanies these sources.
https://github.com/wcook04/plectis-erdos-lean/blob/c4eab2571b4692ee9c08d3ec138176f7fbfa09a9/verification/FCMergedIntegerAdapters/lean/Erdos249257/CertificateKernel.lean
-/

namespace Erdos249257

open Filter Topology

/-! Integer approximation criterion and Lambert series identity. -/

/-- Integer-dilation criterion for irrationality.
If for every positive `q` some integer dilation `m * ξ` lies within `1 / q`
of an integer without being one, then `ξ` is irrational.  For rational
`ξ` with reduced denominator `d`, any `m * ξ` that is not an integer sits
at distance at least `1 / d` from every integer, so the witnesses force the
reduced denominator past every bound.  This is the classical criterion
shape behind digit/carry irrationality proofs (Erdős 1948). -/
theorem irrational_of_int_mul_near_int {ξ : ℝ}
    (h : ∀ q : ℕ, 0 < q → ∃ m z : ℤ,
      0 < |(m : ℝ) * ξ - (z : ℝ)| ∧ |(m : ℝ) * ξ - (z : ℝ)| < 1 / (q : ℝ)) :
    Irrational ξ := by
  rintro ⟨r, rfl⟩
  obtain ⟨m, z, hpos, hlt⟩ := h r.den r.den_pos
  have hden_pos : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast r.den_pos
  set N : ℤ := m * r.num - z * (r.den : ℤ) with hN
  have hval : (m : ℝ) * (r : ℝ) - (z : ℝ) = (N : ℝ) / (r.den : ℝ) := by
    rw [hN, Rat.cast_def]
    push_cast
    field_simp
  have hN0 : N ≠ 0 := by
    intro h0
    rw [hval, h0] at hpos
    simp at hpos
  have h1 : (1 : ℝ) ≤ |(N : ℝ)| := by exact_mod_cast Int.one_le_abs hN0
  have hge : (1 : ℝ) / (r.den : ℝ) ≤ |(m : ℝ) * (r : ℝ) - (z : ℝ)| := by
    rw [hval, abs_div, abs_of_pos hden_pos]
    have h2 : (0 : ℝ) ≤ 1 / (r.den : ℝ) := by positivity
    calc (1 : ℝ) / (r.den : ℝ)
        = 1 * (1 / (r.den : ℝ)) := (one_mul _).symm
      _ ≤ |(N : ℝ)| * (1 / (r.den : ℝ)) := mul_le_mul_of_nonneg_right h1 h2
      _ = |(N : ℝ)| / (r.den : ℝ) := mul_one_div _ _
  exact absurd (lt_of_le_of_lt hge hlt) (lt_irrefl _)

/-- Base-power specialisation of the near-integer criterion: witnesses of
the form `b ^ n * ξ` suffice.  This is the interface a digit/carry
construction in base `b` feeds. -/
theorem irrational_of_pow_mul_near_int (b : ℕ) {ξ : ℝ}
    (h : ∀ q : ℕ, 0 < q → ∃ (n : ℕ) (z : ℤ),
      0 < |(b : ℝ) ^ n * ξ - (z : ℝ)| ∧ |(b : ℝ) ^ n * ξ - (z : ℝ)| < 1 / (q : ℝ)) :
    Irrational ξ := by
  apply irrational_of_int_mul_near_int
  intro q hq
  obtain ⟨n, z, h1, h2⟩ := h q hq
  have hcast : (((b : ℤ) ^ n : ℤ) : ℝ) = (b : ℝ) ^ n := by push_cast; rfl
  exact ⟨(b : ℤ) ^ n, z, by rw [hcast]; exact h1, by rw [hcast]; exact h2⟩

/-- Summability of the divisor-count series `∑ τ(m+1) / b^(m+1)`:
`τ(n) ≤ n` and `∑ n · r^n` converges geometrically. -/
theorem summable_divisor_count_term (b : ℕ) (hb : 2 ≤ b) :
    Summable (fun m : ℕ => (((m + 1).divisors.card : ℝ)) / (b : ℝ) ^ (m + 1)) := by
  have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
  have hr : ‖(1 : ℝ) / (b : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_lt_one hb_pos]
    linarith
  have hgeo : Summable (fun n : ℕ => (n : ℝ) ^ 1 * ((1 : ℝ) / b) ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have hshift : Summable
      (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ 1 * ((1 : ℝ) / b) ^ (m + 1)) :=
    (summable_nat_add_iff 1).mpr hgeo
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) hshift
  have hτ : ((m + 1).divisors.card : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.card_divisors_le_self (m + 1)
  have hpow : ((1 : ℝ) / b) ^ (m + 1) = 1 / (b : ℝ) ^ (m + 1) := by
    rw [div_pow, one_pow]
  calc (((m + 1).divisors.card : ℝ)) / (b : ℝ) ^ (m + 1)
      = ((m + 1).divisors.card : ℝ) * (1 / (b : ℝ) ^ (m + 1)) :=
        (mul_one_div _ _).symm
    _ ≤ ((m + 1 : ℕ) : ℝ) * (1 / (b : ℝ) ^ (m + 1)) :=
        mul_le_mul_of_nonneg_right hτ (by positivity)
    _ = ((m + 1 : ℕ) : ℝ) ^ 1 * ((1 : ℝ) / b) ^ (m + 1) := by
        rw [pow_one, hpow]

/-- **Full-support Lambert bridge.**  For every base `b ≥ 2`, the
full-support series `∑_{n≥1} 1 / (b^n - 1)` equals the divisor-count
series `∑_{m≥1} τ(m) / b^m`.  This is the classical Lambert-series
identity (Mathlib's `tsum_pow_div_one_sub_eq_tsum_sigma` at `k = 0`,
`r = 1/b`), restated in the kernel's own series vocabulary: the left side
is the `a k = k + 1` (full-support) member of the Erdős #257 statement
family — the Erdős–Borwein shape. -/
theorem erdosSum_full_support_eq_tsum_divisor_count (b : ℕ) (hb : 2 ≤ b) :
    ∑' k : ℕ, (1 : ℝ) / ((b : ℝ) ^ (k + 1) - 1)
      = ∑' m : ℕ, (((m + 1).divisors.card : ℝ)) / (b : ℝ) ^ (m + 1) := by
  have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
  have hb1 : (1 : ℝ) < (b : ℝ) := by linarith
  have hr : ‖(1 : ℝ) / (b : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_lt_one hb_pos]
    linarith
  have hterm : ∀ n : ℕ, 0 < n →
      ((1 : ℝ) / b) ^ n / (1 - ((1 : ℝ) / b) ^ n) = 1 / ((b : ℝ) ^ n - 1) := by
    intro n hn
    have hbn : (1 : ℝ) < (b : ℝ) ^ n := one_lt_pow₀ hb1 (by omega)
    have hbn0 : (b : ℝ) ^ n ≠ 0 := by positivity
    have hbn1 : (b : ℝ) ^ n - 1 ≠ 0 := ne_of_gt (by linarith)
    have h1X : (1 : ℝ) - 1 / (b : ℝ) ^ n ≠ 0 := by
      have hEq : (1 : ℝ) - 1 / (b : ℝ) ^ n = ((b : ℝ) ^ n - 1) / (b : ℝ) ^ n := by
        field_simp
      rw [hEq]
      exact div_ne_zero hbn1 hbn0
    rw [div_pow, one_pow]
    field_simp
  have hlam := tsum_pow_div_one_sub_eq_tsum_sigma (𝕜 := ℝ) hr 0
  calc ∑' k : ℕ, (1 : ℝ) / ((b : ℝ) ^ (k + 1) - 1)
      = ∑' n : ℕ+, (1 : ℝ) / ((b : ℝ) ^ (n : ℕ) - 1) :=
        (tsum_pnat_eq_tsum_succ (f := fun n : ℕ => (1 : ℝ) / ((b : ℝ) ^ n - 1))).symm
    _ = ∑' n : ℕ+, ((n : ℝ)) ^ 0 * ((1 : ℝ) / b) ^ (n : ℕ)
          / (1 - ((1 : ℝ) / b) ^ (n : ℕ)) := by
        refine tsum_congr fun n => ?_
        rw [pow_zero, one_mul, hterm (n : ℕ) n.pos]
    _ = ∑' n : ℕ+, ((ArithmeticFunction.sigma 0 (n : ℕ) : ℝ))
          * ((1 : ℝ) / b) ^ (n : ℕ) := hlam
    _ = ∑' m : ℕ, ((ArithmeticFunction.sigma 0 (m + 1) : ℝ))
          * ((1 : ℝ) / b) ^ (m + 1) :=
        tsum_pnat_eq_tsum_succ
          (f := fun n : ℕ => ((ArithmeticFunction.sigma 0 n : ℝ)) * ((1 : ℝ) / b) ^ n)
    _ = ∑' m : ℕ, (((m + 1).divisors.card : ℝ)) / (b : ℝ) ^ (m + 1) := by
        refine tsum_congr fun m => ?_
        rw [ArithmeticFunction.sigma_zero_apply, div_pow, one_pow, mul_one_div]

/-- **Reduction of full-support (Erdős–Borwein) irrationality to
near-integer witnesses.**  For every base `b ≥ 2`: if the divisor-count
series `∑ τ(m) / b^m` admits, for every `q`, a base-power dilation lying
within `1/q` of an integer without being one, then the full-support series
`∑_{n≥1} 1 / (b^n - 1)` is irrational. The weighted divisor blocks below
provide the witnesses. -/
theorem irrational_erdosSum_full_support_of_near_int (b : ℕ) (hb : 2 ≤ b)
    (h : ∀ q : ℕ, 0 < q → ∃ (n : ℕ) (z : ℤ),
      0 < |(b : ℝ) ^ n
            * (∑' m : ℕ, (((m + 1).divisors.card : ℝ)) / (b : ℝ) ^ (m + 1))
            - (z : ℝ)| ∧
        |(b : ℝ) ^ n
            * (∑' m : ℕ, (((m + 1).divisors.card : ℝ)) / (b : ℝ) ^ (m + 1))
            - (z : ℝ)| < 1 / (q : ℝ)) :
    Irrational (∑' k : ℕ, (1 : ℝ) / ((b : ℝ) ^ (k + 1) - 1)) := by
  rw [erdosSum_full_support_eq_tsum_divisor_count b hb]
  exact irrational_of_pow_mul_near_int b h

/-! Divisor-count tails and weighted certificates. -/

/-- Summability of the shifted divisor-count tail
`∑_r τ(N+r+1) / b^(r+1)`: the `b^N`-dilated remainder series of the
divisor-count series past index `N`. -/
theorem summable_divisor_count_shift_tail (b N : ℕ) (hb : 2 ≤ b) :
    Summable (fun r : ℕ => (((N + r + 1).divisors.card : ℝ)) / (b : ℝ) ^ (r + 1)) := by
  have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
  have hb0 : (b : ℝ) ≠ 0 := ne_of_gt hb_pos
  have hbase := summable_divisor_count_term b hb
  have hshift : Summable
      (fun r : ℕ => (((r + N + 1).divisors.card : ℝ)) / (b : ℝ) ^ (r + N + 1)) :=
    (summable_nat_add_iff N).mpr hbase
  have hmul := hshift.mul_left ((b : ℝ) ^ N)
  refine hmul.congr fun r => ?_
  rw [show r + N + 1 = N + r + 1 from by omega]
  have hsplit : (b : ℝ) ^ (N + r + 1) = (b : ℝ) ^ N * (b : ℝ) ^ (r + 1) := by ring
  rw [hsplit]
  field_simp

/-- **Shifted-tail decomposition.**  Dilating the divisor-count series by
`b^N` splits it into an integer (the first `N` terms clear their
denominators) plus the shifted tail `∑_r τ(N+r+1) / b^(r+1)`.  This is the
base-`b` carry skeleton behind Erdős's 1948 argument. -/
theorem bpow_mul_divisor_count_series_eq_int_add_tail (b N : ℕ) (hb : 2 ≤ b) :
    ∃ z : ℤ,
      (b : ℝ) ^ N * (∑' m : ℕ, (((m + 1).divisors.card : ℝ)) / (b : ℝ) ^ (m + 1)) =
        (z : ℝ) + ∑' r : ℕ, (((N + r + 1).divisors.card : ℝ)) / (b : ℝ) ^ (r + 1) := by
  have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
  have hb0 : (b : ℝ) ≠ 0 := ne_of_gt hb_pos
  have hsum := summable_divisor_count_term b hb
  refine ⟨((∑ i ∈ Finset.range N, (i + 1).divisors.card * b ^ (N - (i + 1)) : ℕ) : ℤ), ?_⟩
  rw [← Summable.sum_add_tsum_nat_add N hsum, mul_add]
  congr 1
  · push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiN : i < N := Finset.mem_range.mp hi
    have hsplit : (b : ℝ) ^ N = (b : ℝ) ^ (N - (i + 1)) * (b : ℝ) ^ (i + 1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hsplit]
    field_simp
  · rw [← tsum_mul_left]
    refine tsum_congr fun r => ?_
    rw [show r + N + 1 = N + r + 1 from by omega]
    have hsplit : (b : ℝ) ^ (N + r + 1) = (b : ℝ) ^ N * (b : ℝ) ^ (r + 1) := by ring
    rw [hsplit]
    field_simp

/-- The geometric weight makes the affine sequence summable for `0 ≤ x < 1`. -/
theorem summable_const_add_mul_geometric (C : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Summable (fun t : ℕ => ((C : ℝ) + (t : ℝ)) * x ^ t) := by
  have hnorm : ‖x‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hx0]
    exact hx1
  have h1 : Summable (fun t : ℕ => (C : ℝ) * x ^ t) :=
    (summable_geometric_of_lt_one hx0 hx1).mul_left _
  have h2 : Summable (fun t : ℕ => (t : ℝ) * x ^ t) := by
    refine (summable_pow_mul_geometric_of_norm_lt_one 1 hnorm).congr fun t => ?_
    rw [pow_one]
  refine (h1.add h2).congr fun t => ?_
  ring

/-- Geometric envelope bound: for `0 ≤ x ≤ 1/2`,
`∑_t (C + t) · x^t ≤ 2C + 2` (equality at `x = 1/2`).  The closed forms are
`C/(1-x)` and `x/(1-x)^2`, each at most `2C` and `2` on this range. -/
theorem tsum_const_add_mul_geometric_le (C : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 1 / 2) :
    ∑' t : ℕ, ((C : ℝ) + (t : ℝ)) * x ^ t ≤ 2 * (C : ℝ) + 2 := by
  have hx1 : x < 1 := by linarith
  have hnorm : ‖x‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hx0]
    exact hx1
  have hx1' : (0 : ℝ) < 1 - x := by linarith
  have h1 : Summable (fun t : ℕ => (C : ℝ) * x ^ t) :=
    (summable_geometric_of_lt_one hx0 hx1).mul_left _
  have h2 : Summable (fun t : ℕ => (t : ℝ) * x ^ t) := by
    refine (summable_pow_mul_geometric_of_norm_lt_one 1 hnorm).congr fun t => ?_
    rw [pow_one]
  have hsplit : (∑' t : ℕ, ((C : ℝ) + (t : ℝ)) * x ^ t)
      = (∑' t : ℕ, (C : ℝ) * x ^ t) + ∑' t : ℕ, (t : ℝ) * x ^ t := by
    rw [← h1.tsum_add h2]
    exact tsum_congr fun t => by ring
  rw [hsplit, tsum_mul_left, tsum_geometric_of_lt_one hx0 hx1,
    tsum_coe_mul_geometric_of_norm_lt_one hnorm]
  have hinv : (1 - x)⁻¹ ≤ 2 := by
    rw [← one_div, div_le_iff₀ hx1']
    linarith
  have hfrac : x / (1 - x) ^ 2 ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - 2 * x) (by linarith : (0 : ℝ) ≤ 2 - x)]
  have hC0 : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
  nlinarith [mul_le_mul_of_nonneg_left hinv hC0]

/-- **Crude far-tail bound.**  Past index `L`, bounding `τ(n) ≤ n` and
summing the linear-times-geometric envelope gives
`∑_t τ(N+L+1+t) / b^(L+1+t) ≤ (N+L+2) / b^L` for every base `b ≥ 2`.  This
is the certificate's third window: it needs no divisor information at all. -/
theorem divisor_count_far_tail_le (b N L : ℕ) (hb : 2 ≤ b) :
    ∑' t : ℕ, (((N + L + 1 + t).divisors.card : ℝ)) / (b : ℝ) ^ (L + 1 + t)
      ≤ ((N + L + 2 : ℕ) : ℝ) / (b : ℝ) ^ L := by
  have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
  have hb0 : (b : ℝ) ≠ 0 := ne_of_gt hb_pos
  have hx0 : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
  have hx1 : 1 / (b : ℝ) < 1 := by
    rw [div_lt_one hb_pos]
    linarith
  have hx2 : 1 / (b : ℝ) ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le
    · norm_num
    · exact hb2

  have hshift := summable_divisor_count_shift_tail b (N + L) hb
  have hLHS_sum : Summable
      (fun t : ℕ => (((N + L + 1 + t).divisors.card : ℝ)) / (b : ℝ) ^ (L + 1 + t)) := by
    have hmul := hshift.mul_left ((1 : ℝ) / (b : ℝ) ^ L)
    refine hmul.congr fun t => ?_
    rw [show N + L + t + 1 = N + L + 1 + t from by omega]
    have hsplit : (b : ℝ) ^ (L + 1 + t) = (b : ℝ) ^ L * (b : ℝ) ^ (t + 1) := by ring
    rw [hsplit]
    field_simp

  have hcmp_sum : Summable
      (fun t : ℕ => ((1 : ℝ) / (b : ℝ) ^ (L + 1)) *
        (((N + L + 1 : ℕ) : ℝ) + (t : ℝ)) * ((1 : ℝ) / (b : ℝ)) ^ t) := by
    have := (summable_const_add_mul_geometric (N + L + 1) hx0 hx1).mul_left
      ((1 : ℝ) / (b : ℝ) ^ (L + 1))
    refine this.congr fun t => ?_
    ring
  have hle : ∀ t : ℕ, (((N + L + 1 + t).divisors.card : ℝ)) / (b : ℝ) ^ (L + 1 + t)
      ≤ ((1 : ℝ) / (b : ℝ) ^ (L + 1)) *
        (((N + L + 1 : ℕ) : ℝ) + (t : ℝ)) * ((1 : ℝ) / (b : ℝ)) ^ t := by
    intro t
    have hτ : (((N + L + 1 + t).divisors.card : ℝ)) ≤ ((N + L + 1 + t : ℕ) : ℝ) := by
      exact_mod_cast Nat.card_divisors_le_self (N + L + 1 + t)
    have hpow : (b : ℝ) ^ (L + 1 + t) = (b : ℝ) ^ (L + 1) * (b : ℝ) ^ t := by ring
    calc (((N + L + 1 + t).divisors.card : ℝ)) / (b : ℝ) ^ (L + 1 + t)
        ≤ ((N + L + 1 + t : ℕ) : ℝ) / (b : ℝ) ^ (L + 1 + t) := by gcongr
      _ = ((1 : ℝ) / (b : ℝ) ^ (L + 1)) *
            (((N + L + 1 : ℕ) : ℝ) + (t : ℝ)) * ((1 : ℝ) / (b : ℝ)) ^ t := by
          rw [hpow]
          push_cast
          rw [div_pow, one_pow]
          field_simp
  calc (∑' t : ℕ, (((N + L + 1 + t).divisors.card : ℝ)) / (b : ℝ) ^ (L + 1 + t))
      ≤ ∑' t : ℕ, ((1 : ℝ) / (b : ℝ) ^ (L + 1)) *
          (((N + L + 1 : ℕ) : ℝ) + (t : ℝ)) * ((1 : ℝ) / (b : ℝ)) ^ t :=
        Summable.tsum_le_tsum hle hLHS_sum hcmp_sum
    _ = ((1 : ℝ) / (b : ℝ) ^ (L + 1)) *
          ∑' t : ℕ, (((N + L + 1 : ℕ) : ℝ) + (t : ℝ)) * ((1 : ℝ) / (b : ℝ)) ^ t := by
        rw [← tsum_mul_left]
        exact tsum_congr fun t => by ring
    _ ≤ ((1 : ℝ) / (b : ℝ) ^ (L + 1)) * (2 * ((N + L + 1 : ℕ) : ℝ) + 2) := by
        apply mul_le_mul_of_nonneg_left
          (tsum_const_add_mul_geometric_le (N + L + 1) hx0 hx2) (by positivity)
    _ ≤ ((N + L + 2 : ℕ) : ℝ) / (b : ℝ) ^ L := by
        have hP : (0 : ℝ) < (b : ℝ) ^ L := by positivity
        have hS : (0 : ℝ) ≤ (N : ℝ) + (L : ℝ) + 2 := by positivity
        push_cast
        rw [pow_succ, one_div, inv_mul_eq_div, div_le_div_iff₀ (by positivity) hP]
        nlinarith [mul_nonneg (mul_nonneg hS hP.le) (by linarith : (0 : ℝ) ≤ (b : ℝ) - 2)]

/-- **Multiplicativity hinge for the first block.**  If `P` is a set of
primes at which `n` has exact valuation `b - 1`, then `b ^ |P|` divides
`τ(n)`: each such prime contributes a factor `b` to
`τ(n) = ∏_p (v_p(n) + 1)`.  This is how Erdős's 1948 congruence construction
forces the first-block divisibility — many small exact valuations, never one
huge one. -/
theorem bpow_dvd_card_divisors_of_exact_prime_block (b n : ℕ) (hb : 2 ≤ b) (hn : n ≠ 0)
    (P : Finset ℕ) (hexact : ∀ p ∈ P, n.factorization p = b - 1) :
    b ^ P.card ∣ n.divisors.card := by
  have hsub : P ⊆ n.primeFactors := by
    intro p hp
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hexact p hp]
    omega
  have h1 : ∀ p ∈ P, n.factorization p + 1 = b := by
    intro p hp
    rw [hexact p hp]
    omega
  have hval : ∏ p ∈ P, (n.factorization p + 1) = b ^ P.card := by
    rw [Finset.prod_congr rfl h1, Finset.prod_const]
  rw [Nat.card_divisors hn, ← hval]
  exact Finset.prod_dvd_prod_of_subset P n.primeFactors _ hsub

theorem geom_sum_range_le_pow (b m : ℕ) (hb : 2 ≤ b) :
    ∑ j ∈ Finset.range m, b ^ j ≤ b ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ]
      have h2 : b ^ m * 2 ≤ b ^ m * b := Nat.mul_le_mul (le_refl _) hb
      have hp : b ^ (m + 1) = b ^ m * b := pow_succ b m
      omega

/-- **Weighted certificate consumer.**  A weighted divisor block certificate
`(N, K, L, C)` for precision `q` — first-block divisibility, the exact
weighted middle sum `∑_{r=K+1}^{L} τ(N+r)·b^(L-r) ≤ C`, and the
ℕ-arithmetic inequality `q·(C + (N+L+2)) < b^L` — yields a near-integer
witness for the `b^N`-dilated divisor-count series. Averaging over the
arithmetic progression below gives the bound for the weighted sum. -/
theorem near_int_witness_of_weighted_divisor_block_certificate
    (b q N K L C : ℕ) (hb : 2 ≤ b) (hq : 0 < q) (hKL : K ≤ L)
    (hblock : ∀ r ∈ Finset.Icc 1 K, b ^ r ∣ (N + r).divisors.card)
    (hmiddle : ∑ r ∈ Finset.Icc (K + 1) L, (N + r).divisors.card * b ^ (L - r) ≤ C)
    (harith : q * (C + (N + L + 2)) < b ^ L) :
    ∃ z : ℤ,
      0 < |(b : ℝ) ^ N * (∑' m : ℕ, (((m + 1).divisors.card : ℝ)) / (b : ℝ) ^ (m + 1))
            - (z : ℝ)| ∧
        |(b : ℝ) ^ N * (∑' m : ℕ, (((m + 1).divisors.card : ℝ)) / (b : ℝ) ^ (m + 1))
            - (z : ℝ)| < 1 / (q : ℝ) := by
  have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
  have hq' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  obtain ⟨z₀, hz₀⟩ := bpow_mul_divisor_count_series_eq_int_add_tail b N hb
  have hfsum : Summable
      (fun r : ℕ => (((N + r + 1).divisors.card : ℝ)) / (b : ℝ) ^ (r + 1)) :=
    summable_divisor_count_shift_tail b N hb
  have hfarsum : Summable
      (fun t : ℕ => (((N + (t + L) + 1).divisors.card : ℝ)) / (b : ℝ) ^ ((t + L) + 1)) :=
    (summable_nat_add_iff L).mpr hfsum

  have hsplitL : (∑' r : ℕ, (((N + r + 1).divisors.card : ℝ)) / (b : ℝ) ^ (r + 1))
      = (∑ i ∈ Finset.range L, (((N + i + 1).divisors.card : ℝ)) / (b : ℝ) ^ (i + 1))
        + ∑' t : ℕ, (((N + (t + L) + 1).divisors.card : ℝ)) / (b : ℝ) ^ ((t + L) + 1) :=
    (Summable.sum_add_tsum_nat_add L hfsum).symm

  have hsplitK : (∑ i ∈ Finset.range L, (((N + i + 1).divisors.card : ℝ)) / (b : ℝ) ^ (i + 1))
      = (∑ i ∈ Finset.range K, (((N + i + 1).divisors.card : ℝ)) / (b : ℝ) ^ (i + 1))
        + ∑ i ∈ Finset.Ico K L, (((N + i + 1).divisors.card : ℝ)) / (b : ℝ) ^ (i + 1) := by
    rw [Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le K) hKL,
      ← Finset.range_eq_Ico]

  set z₁ : ℕ := ∑ i ∈ Finset.range K, (N + i + 1).divisors.card / b ^ (i + 1) with hz₁def
  have hz₁ : ((z₁ : ℕ) : ℝ)
      = ∑ i ∈ Finset.range K, (((N + i + 1).divisors.card : ℝ)) / (b : ℝ) ^ (i + 1) := by
    rw [hz₁def]
    push_cast
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiK : i < K := Finset.mem_range.mp hi
    have hdvd : b ^ (i + 1) ∣ (N + i + 1).divisors.card :=
      hblock (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hbpow0 : ((b ^ (i + 1) : ℕ) : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_div hdvd hbpow0]
    push_cast
    ring

  have hmid_nonneg : (0 : ℝ)
      ≤ ∑ i ∈ Finset.Ico K L, (((N + i + 1).divisors.card : ℝ)) / (b : ℝ) ^ (i + 1) :=
    Finset.sum_nonneg fun i _ => by positivity
  have hfar_pos : (0 : ℝ)
      < ∑' t : ℕ, (((N + (t + L) + 1).divisors.card : ℝ)) / (b : ℝ) ^ ((t + L) + 1) := by
    have hne : N + (0 + L) + 1 ≠ 0 := by omega
    have hτpos : 0 < (N + (0 + L) + 1).divisors.card :=
      Finset.card_pos.mpr (Nat.nonempty_divisors.mpr hne)
    have hterm0 : (0 : ℝ)
        < (((N + (0 + L) + 1).divisors.card : ℝ)) / (b : ℝ) ^ ((0 + L) + 1) := by
      have hc : (0 : ℝ) < (((N + (0 + L) + 1).divisors.card : ℝ)) := by exact_mod_cast hτpos
      positivity
    calc (0 : ℝ) < (((N + (0 + L) + 1).divisors.card : ℝ)) / (b : ℝ) ^ ((0 + L) + 1) := hterm0
      _ ≤ _ := hfarsum.le_tsum 0 fun j _ => by positivity

  have hterm : ∀ i ∈ Finset.Ico K L,
      (((N + i + 1).divisors.card : ℝ)) / (b : ℝ) ^ (i + 1)
        = (((N + i + 1).divisors.card * b ^ (L - (i + 1)) : ℕ) : ℝ) / (b : ℝ) ^ L := by
    intro i hi
    obtain ⟨hKi, hiL⟩ := Finset.mem_Ico.mp hi
    have hb1 : ((b : ℝ) ^ (i + 1)) ≠ 0 := by positivity
    have hbL' : ((b : ℝ) ^ L) ≠ 0 := by positivity
    have hsplit : (b : ℝ) ^ L = (b : ℝ) ^ (i + 1) * (b : ℝ) ^ (L - (i + 1)) := by
      rw [← pow_add]
      congr 1
      omega
    rw [div_eq_div_iff hb1 hbL']
    push_cast
    rw [hsplit]
    ring
  have hreindex : (∑ i ∈ Finset.Ico K L, (N + i + 1).divisors.card * b ^ (L - (i + 1)))
      = ∑ r ∈ Finset.Icc (K + 1) L, (N + r).divisors.card * b ^ (L - r) := by
    have hIccIco : Finset.Icc (K + 1) L = Finset.Ico (K + 1) (L + 1) := by
      ext a
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hIccIco, Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
    have hn : L + 1 - (K + 1) = L - K := by omega
    rw [hn]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h1 : N + (K + j) + 1 = N + (K + 1 + j) := by omega
    have h2 : L - (K + j + 1) = L - (K + 1 + j) := by omega
    rw [h1, h2]
  have hmid : (∑ i ∈ Finset.Ico K L, (((N + i + 1).divisors.card : ℝ)) / (b : ℝ) ^ (i + 1))
      ≤ (C : ℝ) / (b : ℝ) ^ L := by
    have hsum_eq : (∑ i ∈ Finset.Ico K L, (((N + i + 1).divisors.card : ℝ)) / (b : ℝ) ^ (i + 1))
        = (∑ i ∈ Finset.Ico K L,
            (((N + i + 1).divisors.card * b ^ (L - (i + 1)) : ℕ) : ℝ)) / (b : ℝ) ^ L := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl hterm
    have hnum : (∑ i ∈ Finset.Ico K L,
        (((N + i + 1).divisors.card * b ^ (L - (i + 1)) : ℕ) : ℝ)) ≤ (C : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast hreindex.trans_le hmiddle
    calc (∑ i ∈ Finset.Ico K L, (((N + i + 1).divisors.card : ℝ)) / (b : ℝ) ^ (i + 1))
        = (∑ i ∈ Finset.Ico K L,
            (((N + i + 1).divisors.card * b ^ (L - (i + 1)) : ℕ) : ℝ)) / (b : ℝ) ^ L := hsum_eq
      _ ≤ (C : ℝ) / (b : ℝ) ^ L := by gcongr

  have hfar_eq : (∑' t : ℕ, (((N + (t + L) + 1).divisors.card : ℝ)) / (b : ℝ) ^ ((t + L) + 1))
      = ∑' t : ℕ, (((N + L + 1 + t).divisors.card : ℝ)) / (b : ℝ) ^ (L + 1 + t) := by
    refine tsum_congr fun t => ?_
    rw [show N + (t + L) + 1 = N + L + 1 + t from by omega,
      show t + L + 1 = L + 1 + t from by omega]
  have hfar : (∑' t : ℕ, (((N + (t + L) + 1).divisors.card : ℝ)) / (b : ℝ) ^ ((t + L) + 1))
      ≤ ((N + L + 2 : ℕ) : ℝ) / (b : ℝ) ^ L := by
    rw [hfar_eq]
    exact divisor_count_far_tail_le b N L hb

  refine ⟨z₀ + (z₁ : ℤ), ?_⟩
  have habs : (b : ℝ) ^ N * (∑' m : ℕ, (((m + 1).divisors.card : ℝ)) / (b : ℝ) ^ (m + 1))
      - ((z₀ + (z₁ : ℤ) : ℤ) : ℝ)
      = (∑ i ∈ Finset.Ico K L, (((N + i + 1).divisors.card : ℝ)) / (b : ℝ) ^ (i + 1))
        + ∑' t : ℕ, (((N + (t + L) + 1).divisors.card : ℝ)) / (b : ℝ) ^ ((t + L) + 1) := by
    rw [hz₀, hsplitL, hsplitK]
    push_cast
    rw [← hz₁]
    ring
  have hR_pos : (0 : ℝ)
      < (∑ i ∈ Finset.Ico K L, (((N + i + 1).divisors.card : ℝ)) / (b : ℝ) ^ (i + 1))
        + ∑' t : ℕ, (((N + (t + L) + 1).divisors.card : ℝ)) / (b : ℝ) ^ ((t + L) + 1) :=
    add_pos_of_nonneg_of_pos hmid_nonneg hfar_pos
  constructor
  · rw [habs]
    exact abs_pos.mpr (ne_of_gt hR_pos)
  · rw [habs, abs_of_pos hR_pos]
    have hsum_le : (∑ i ∈ Finset.Ico K L, (((N + i + 1).divisors.card : ℝ)) / (b : ℝ) ^ (i + 1))
        + (∑' t : ℕ, (((N + (t + L) + 1).divisors.card : ℝ)) / (b : ℝ) ^ ((t + L) + 1))
        ≤ (C : ℝ) / (b : ℝ) ^ L + ((N + L + 2 : ℕ) : ℝ) / (b : ℝ) ^ L :=
      add_le_add hmid hfar
    refine lt_of_le_of_lt hsum_le ?_
    have hbL : (0 : ℝ) < (b : ℝ) ^ L := by positivity
    have hc : (q : ℝ) * ((C : ℝ) + ((N + L + 2 : ℕ) : ℝ)) < (b : ℝ) ^ L := by
      exact_mod_cast harith
    rw [← add_div, div_lt_div_iff₀ hbL hq', one_mul]
    calc ((C : ℝ) + ((N + L + 2 : ℕ) : ℝ)) * (q : ℝ)
        = (q : ℝ) * ((C : ℝ) + ((N + L + 2 : ℕ) : ℝ)) := mul_comm _ _
      _ < (b : ℝ) ^ L := hc

/-- **Full-support (Erdős–Borwein) irrationality from weighted block
certificates.**  If for every precision `q` some weighted divisor block
certificate `(N, K, L, C)` exists, the full-support series
`∑_{n≥1} 1 / (b^n - 1)` is irrational. -/
theorem irrational_erdosSum_full_support_of_weighted_block_certificates
    (b : ℕ) (hb : 2 ≤ b)
    (hcert : ∀ q : ℕ, 0 < q → ∃ N K L C : ℕ, K ≤ L ∧
        (∀ r ∈ Finset.Icc 1 K, b ^ r ∣ (N + r).divisors.card) ∧
        (∑ r ∈ Finset.Icc (K + 1) L, (N + r).divisors.card * b ^ (L - r) ≤ C) ∧
        q * (C + (N + L + 2)) < b ^ L) :
    Irrational (∑' k : ℕ, (1 : ℝ) / ((b : ℝ) ^ (k + 1) - 1)) := by
  refine irrational_erdosSum_full_support_of_near_int b hb fun q hq => ?_
  obtain ⟨N, K, L, C, hKL, hblock, hmiddle, harith⟩ := hcert q hq
  obtain ⟨z, hz⟩ := near_int_witness_of_weighted_divisor_block_certificate
    b q N K L C hb hq hKL hblock hmiddle harith
  exact ⟨N, z, hz⟩

/-! Prime valuations and divisor counts in progressions. -/

/-- **Exact valuation from a product congruence.**  If
`n ≡ π^(b-1) [MOD π^b]` where `π = ∏ P` is a product of distinct primes,
then every `p ∈ P` has exact valuation `b - 1` in `n`: writing
`n = π^b·t + π^(b-1) = π^(b-1)·(π·t + 1)`, the cofactor is prime to `p`. -/
theorem factorization_eq_of_modEq_prod_pow
    (b : ℕ) (hb : 2 ≤ b) (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (hπ : 2 ≤ ∏ p ∈ P, p) (n : ℕ)
    (hmod : n ≡ (∏ p ∈ P, p) ^ (b - 1) [MOD (∏ p ∈ P, p) ^ b]) :
    ∀ p ∈ P, n.factorization p = b - 1 := by
  intro p hpP
  set π : ℕ := ∏ p ∈ P, p with hπdef
  have hb1 : b - 1 + 1 = b := by omega
  have hπpos : 0 < π := by omega
  have hπpow : π ^ b = π ^ (b - 1) * π := by
    calc π ^ b = π ^ (b - 1 + 1) := by rw [hb1]
      _ = π ^ (b - 1) * π := pow_succ π (b - 1)
  have hpowpos : 0 < π ^ (b - 1) := pow_pos hπpos _
  have hlt : π ^ (b - 1) < π ^ b := by
    rw [hπpow]
    exact (Nat.lt_mul_iff_one_lt_right hpowpos).mpr (by omega)
  have hmodeq : n % π ^ b = π ^ (b - 1) := by
    have h : n % π ^ b = π ^ (b - 1) % π ^ b := hmod
    rw [h, Nat.mod_eq_of_lt hlt]
  have hn_eq : n = π ^ (b - 1) * (π * (n / π ^ b) + 1) := by
    have hdm := Nat.div_add_mod n (π ^ b)
    rw [hmodeq] at hdm
    calc n = π ^ b * (n / π ^ b) + π ^ (b - 1) := hdm.symm
      _ = π ^ (b - 1) * (π * (n / π ^ b) + 1) := by rw [hπpow]; ring
  have hp := hP p hpP
  have hp_dvd_π : p ∣ π := Finset.dvd_prod_of_mem _ hpP
  have hcof_ne : π * (n / π ^ b) + 1 ≠ 0 := by omega
  have hp_ndvd : ¬ p ∣ (π * (n / π ^ b) + 1) := by
    intro hdvd
    have h1 : p ∣ π * (n / π ^ b) := hp_dvd_π.mul_right _
    have h2 : p ∣ 1 := (Nat.dvd_add_right h1).mp hdvd
    have h3 := Nat.le_of_dvd one_pos h2
    have h4 := hp.two_le
    omega
  have hvπ : π.factorization p = 1 := by
    rw [hπdef, Nat.factorization_prod (fun q hq => (hP q hq).pos.ne')]
    rw [Finset.sum_apply']
    rw [Finset.sum_eq_single p]
    · rw [(hP p hpP).factorization]
      simp
    · intro q hq hqp
      rw [(hP q hq).factorization]
      exact Finsupp.single_eq_of_ne (Ne.symm hqp)
    · intro hnot
      exact absurd hpP hnot
  have hv1 : (π * (n / π ^ b) + 1).factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hp_ndvd
  rw [hn_eq, Nat.factorization_mul (pow_pos hπpos _).ne' hcof_ne, Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hvπ, hv1, mul_one, add_zero]

/-- **Middle-window coprimality from modulus support.**  If every prime of
`A` lies above `L` and divides `x + r` for some `r ∈ [1, K]`, then `A` is
coprime to every middle-window shift `x + s` with `K < s ≤ L`: a common
prime would divide `s - r`, which is positive and below `L < p`.  This is
the free lemma the CRT frame buys — the construction primes force the
first block and then vanish from the middle window. -/
theorem coprime_middle_of_first_block_support
    (x A K L s : ℕ)
    (hsupp : ∀ p : ℕ, Nat.Prime p → p ∣ A → L < p ∧ ∃ r ∈ Finset.Icc 1 K, p ∣ x + r)
    (hs1 : K < s) (hs2 : s ≤ L) :
    Nat.Coprime A (x + s) := by
  by_contra hne
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
  have hpA : p ∣ A := hpg.trans (Nat.gcd_dvd_left _ _)
  have hpxs : p ∣ x + s := hpg.trans (Nat.gcd_dvd_right _ _)
  obtain ⟨hLp, r, hrmem, hpxr⟩ := hsupp p hp hpA
  rcases Finset.mem_Icc.mp hrmem with ⟨hr1, hrK⟩
  have hsub : p ∣ x + s - (x + r) := Nat.dvd_sub hpxs hpxr
  have heq : x + s - (x + r) = s - r := by omega
  rw [heq] at hsub
  have hple : p ≤ s - r := Nat.le_of_dvd (by omega) hsub
  omega

/-- **Single-residue-class divisor counting along a progression.**  A
modulus `d` coprime to the step `A` divides `A·y + c` for at most
`Y/d + 1` of the window values `y < Y`: any two solutions differ by a
multiple of `d`.  This is the exact-arithmetic engine behind the
divisor-sum average — no analytic number theory enters. -/
theorem card_filter_dvd_progression_le
    (A c d Y : ℕ) (hd : 0 < d) (hcop : Nat.Coprime d A) :
    ((Finset.range Y).filter (fun y => d ∣ A * y + c)).card ≤ Y / d + 1 := by
  classical
  have hmono : ∀ y₁ ∈ (Finset.range Y).filter (fun y => d ∣ A * y + c),
      ∀ y₂ ∈ (Finset.range Y).filter (fun y => d ∣ A * y + c),
      y₁ < y₂ → y₁ / d < y₂ / d := by
    intro y₁ h₁ y₂ h₂ hlt
    have hy₁d := (Finset.mem_filter.mp h₁).2
    have hy₂d := (Finset.mem_filter.mp h₂).2
    obtain ⟨k, rfl⟩ : ∃ k, y₂ = y₁ + k := ⟨y₂ - y₁, by omega⟩
    have hk : 0 < k := by omega
    have h3 : A * (y₁ + k) + c = (A * y₁ + c) + A * k := by ring
    rw [h3] at hy₂d
    have hAk : d ∣ A * k := (Nat.dvd_add_right hy₁d).mp hy₂d
    have hdk : d ∣ k := hcop.dvd_of_dvd_mul_left hAk
    have hdle : d ≤ k := Nat.le_of_dvd hk hdk
    have hstep : (y₁ + d) / d ≤ (y₁ + k) / d := Nat.div_le_div_right (by omega)
    have hsucc : (y₁ + d) / d = y₁ / d + 1 := Nat.add_div_right y₁ hd
    calc y₁ / d < y₁ / d + 1 := Nat.lt_succ_self _
      _ = (y₁ + d) / d := hsucc.symm
      _ ≤ (y₁ + k) / d := hstep
  have hmaps : ∀ y ∈ (Finset.range Y).filter (fun y => d ∣ A * y + c),
      y / d ∈ Finset.range (Y / d + 1) := by
    intro y hy
    have hyY : y < Y := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
    have hle : y / d ≤ Y / d := Nat.div_le_div_right (Nat.le_of_lt hyY)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
  have hinj : Set.InjOn (fun y => y / d)
      ↑((Finset.range Y).filter (fun y => d ∣ A * y + c)) := by
    intro y₁ h₁ y₂ h₂ heq
    replace h₁ := Finset.mem_coe.mp h₁
    replace h₂ := Finset.mem_coe.mp h₂
    by_contra hne2
    rcases Nat.lt_or_ge y₁ y₂ with h | h
    · exact absurd heq (Nat.ne_of_lt (hmono y₁ h₁ y₂ h₂ h))
    · rcases Nat.lt_or_ge y₂ y₁ with h' | h'
      · exact absurd heq.symm (Nat.ne_of_lt (hmono y₂ h₂ y₁ h₁ h'))
      · exact hne2 (by omega)
  calc ((Finset.range Y).filter (fun y => d ∣ A * y + c)).card
      ≤ (Finset.range (Y / d + 1)).card :=
        Finset.card_le_card_of_injOn (fun y => y / d) hmaps hinj
    _ = Y / d + 1 := Finset.card_range _

/-- **Divisor pairing against a square bound.**  For `n ≤ X`, the divisor
count of `n` is at most twice the number of divisors of `n` up to `√X`:
divisors pair as `d·(n/d) = n`, and both partners cannot exceed `√X`. -/
theorem card_divisors_le_two_mul_card_small_divisors
    (n X : ℕ) (hnX : n ≤ X) :
    n.divisors.card
      ≤ 2 * ((Finset.Icc 1 (Nat.sqrt X)).filter (fun d => d ∣ n)).card := by
  classical
  have hsplit :
      (n.divisors.filter (fun d => d ≤ Nat.sqrt X)).card
        + (n.divisors.filter (fun d => ¬ d ≤ Nat.sqrt X)).card
      = n.divisors.card :=
    Finset.card_filter_add_card_filter_not _
  have hmaps : ∀ d ∈ n.divisors.filter (fun d => ¬ d ≤ Nat.sqrt X),
      n / d ∈ n.divisors.filter (fun d => d ≤ Nat.sqrt X) := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hddvd, hdgt⟩
    rcases Nat.mem_divisors.mp hddvd with ⟨hdvd, hne⟩
    have hq_dvd : n / d ∣ n := ⟨d, (Nat.div_mul_cancel hdvd).symm⟩
    have hq_le : n / d ≤ Nat.sqrt X := by
      by_contra hq_gt
      have h3 : (Nat.sqrt X + 1) * (Nat.sqrt X + 1) ≤ d * (n / d) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h4 : d * (n / d) = n := Nat.mul_div_cancel' hdvd
      have h5 : X < (Nat.sqrt X + 1) * (Nat.sqrt X + 1) := Nat.lt_succ_sqrt X
      omega
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hq_dvd, hne⟩, hq_le⟩
  have hinj : Set.InjOn (fun d => n / d)
      ↑(n.divisors.filter (fun d => ¬ d ≤ Nat.sqrt X)) := by
    intro d₁ h₁ d₂ h₂ heq
    replace h₁ := Finset.mem_filter.mp (Finset.mem_coe.mp h₁)
    replace h₂ := Finset.mem_filter.mp (Finset.mem_coe.mp h₂)
    rcases Nat.mem_divisors.mp h₁.1 with ⟨hdvd₁, hne⟩
    rcases Nat.mem_divisors.mp h₂.1 with ⟨hdvd₂, _⟩
    have e₁ : n / (n / d₁) = d₁ := Nat.div_div_self hdvd₁ hne
    have e₂ : n / (n / d₂) = d₂ := Nat.div_div_self hdvd₂ hne
    calc d₁ = n / (n / d₁) := e₁.symm
      _ = n / (n / d₂) := by rw [show n / d₁ = n / d₂ from heq]
      _ = d₂ := e₂
  have hlarge_le :
      (n.divisors.filter (fun d => ¬ d ≤ Nat.sqrt X)).card
        ≤ (n.divisors.filter (fun d => d ≤ Nat.sqrt X)).card :=
    Finset.card_le_card_of_injOn (fun d => n / d) hmaps hinj
  have hsmall_le :
      (n.divisors.filter (fun d => d ≤ Nat.sqrt X)).card
        ≤ ((Finset.Icc 1 (Nat.sqrt X)).filter (fun d => d ∣ n)).card := by
    apply Finset.card_le_card
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hddvd, hdle⟩
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hddvd
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hdpos, hdle⟩, (Nat.mem_divisors.mp hddvd).1⟩
  omega

/-- **Elementary divisor-sum average along a coprime progression.**  With
`gcd(A, c) = 1` and all window values bounded by `X`, the divisor counts
of `A·y + c` over `y < Y` sum to at most `2·∑_{d ≤ √X} (Y/d + 1)`:
divisor pairing plus single-residue-class counting.  PNT-free. -/
theorem sum_card_divisors_progression_le
    (A c Y X : ℕ) (hcop : Nat.Coprime A c)
    (hX : ∀ y ∈ Finset.range Y, A * y + c ≤ X) :
    ∑ y ∈ Finset.range Y, (A * y + c).divisors.card
      ≤ 2 * ∑ d ∈ Finset.Icc 1 (Nat.sqrt X), (Y / d + 1) := by
  classical
  have h1 : ∑ y ∈ Finset.range Y, (A * y + c).divisors.card
      ≤ ∑ y ∈ Finset.range Y,
          2 * ((Finset.Icc 1 (Nat.sqrt X)).filter (fun d => d ∣ A * y + c)).card :=
    Finset.sum_le_sum fun y hy =>
      card_divisors_le_two_mul_card_small_divisors (A * y + c) X (hX y hy)
  have h5 : ∀ d ∈ Finset.Icc 1 (Nat.sqrt X),
      ∑ y ∈ Finset.range Y, (if d ∣ A * y + c then 1 else 0) ≤ Y / d + 1 := by
    intro d hd
    have hd1 : 0 < d := by
      rcases Finset.mem_Icc.mp hd with ⟨h, _⟩
      omega
    have hcount : ∑ y ∈ Finset.range Y, (if d ∣ A * y + c then 1 else 0)
        = ((Finset.range Y).filter (fun y => d ∣ A * y + c)).card :=
      (Finset.card_filter _ _).symm
    rw [hcount]
    by_cases hdA : Nat.Coprime d A
    · exact card_filter_dvd_progression_le A c d Y hd1 hdA
    · have hempty : (Finset.range Y).filter (fun y => d ∣ A * y + c) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro y _ hdvd
        apply hdA
        have hg_A : Nat.gcd d A ∣ A := Nat.gcd_dvd_right _ _
        have hg_c : Nat.gcd d A ∣ c := by
          have hg_n : Nat.gcd d A ∣ A * y + c := (Nat.gcd_dvd_left d A).trans hdvd
          have hg_Ay : Nat.gcd d A ∣ A * y := hg_A.mul_right y
          have hsub := Nat.dvd_sub hg_n hg_Ay
          have heq : A * y + c - A * y = c := by omega
          rwa [heq] at hsub
        have hg1 : Nat.gcd d A ∣ Nat.gcd A c := Nat.dvd_gcd hg_A hg_c
        have hAc : Nat.gcd A c = 1 := hcop
        rw [hAc] at hg1
        exact Nat.dvd_one.mp hg1
      rw [hempty]
      simp
  calc ∑ y ∈ Finset.range Y, (A * y + c).divisors.card
      ≤ ∑ y ∈ Finset.range Y,
          2 * ((Finset.Icc 1 (Nat.sqrt X)).filter (fun d => d ∣ A * y + c)).card := h1
    _ = 2 * ∑ y ∈ Finset.range Y,
          ((Finset.Icc 1 (Nat.sqrt X)).filter (fun d => d ∣ A * y + c)).card := by
        rw [Finset.mul_sum]
    _ = 2 * ∑ y ∈ Finset.range Y,
          ∑ d ∈ Finset.Icc 1 (Nat.sqrt X), (if d ∣ A * y + c then 1 else 0) := by
        congr 1
        exact Finset.sum_congr rfl fun y _ => Finset.card_filter _ _
    _ = 2 * ∑ d ∈ Finset.Icc 1 (Nat.sqrt X),
          ∑ y ∈ Finset.range Y, (if d ∣ A * y + c then 1 else 0) := by
        rw [Finset.sum_comm]
    _ ≤ 2 * ∑ d ∈ Finset.Icc 1 (Nat.sqrt X), (Y / d + 1) :=
        Nat.mul_le_mul (le_refl 2) (Finset.sum_le_sum h5)

/-- Geometric weight of the middle window: `∑_{s=K+1}^{L} b^(L-s) ≤ b^(L-K)`. -/
theorem sum_pow_weight_middle_window_le (b K L : ℕ) (hb : 2 ≤ b) :
    ∑ s ∈ Finset.Icc (K + 1) L, b ^ (L - s) ≤ b ^ (L - K) := by
  have h3 : ∑ r ∈ Finset.Icc (K + 1) L, b ^ (L - r)
      = ∑ j ∈ Finset.range (L - K), b ^ (L - (K + 1 + j)) := by
    have hIccIco : Finset.Icc (K + 1) L = Finset.Ico (K + 1) (L + 1) := by
      ext a
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hIccIco, Finset.sum_Ico_eq_sum_range]
    have hn : L + 1 - (K + 1) = L - K := by omega
    rw [hn]
  have h4 : ∑ j ∈ Finset.range (L - K), b ^ (L - (K + 1 + j))
      = ∑ j ∈ Finset.range (L - K), b ^ (L - K - 1 - j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjlt := Finset.mem_range.mp hj
    congr 1
    omega
  have h5 : ∑ j ∈ Finset.range (L - K), b ^ (L - K - 1 - j)
      = ∑ j ∈ Finset.range (L - K), b ^ j :=
    Finset.sum_range_reflect (fun j => b ^ j) (L - K)
  rw [h3, h4, h5]
  exact geom_sum_range_le_pow b (L - K) hb

/-- **Weighted middle-window total along the progression.**  Summing the
weighted middle sums over the window `y < Y` costs at most
`b^(L-K) · (2·∑_{d ≤ √X} (Y/d + 1))`: middle-window coprimality from the
modulus support, then the elementary progression average, then the
geometric weight. -/
theorem sum_weighted_middle_window_le
    (b x A K L Y X : ℕ) (hb : 2 ≤ b)
    (hsupp : ∀ p : ℕ, Nat.Prime p → p ∣ A → L < p ∧ ∃ r ∈ Finset.Icc 1 K, p ∣ x + r)
    (hX : ∀ y ∈ Finset.range Y, x + y * A + L ≤ X) :
    ∑ y ∈ Finset.range Y,
        ∑ s ∈ Finset.Icc (K + 1) L, (x + y * A + s).divisors.card * b ^ (L - s)
      ≤ b ^ (L - K) * (2 * ∑ d ∈ Finset.Icc 1 (Nat.sqrt X), (Y / d + 1)) := by
  classical
  have hinner : ∀ s ∈ Finset.Icc (K + 1) L,
      ∑ y ∈ Finset.range Y, (x + y * A + s).divisors.card
        ≤ 2 * ∑ d ∈ Finset.Icc 1 (Nat.sqrt X), (Y / d + 1) := by
    intro s hs
    rcases Finset.mem_Icc.mp hs with ⟨hs1, hs2⟩
    have hcop : Nat.Coprime A (x + s) :=
      coprime_middle_of_first_block_support x A K L s hsupp (by omega) hs2
    have hXs : ∀ y ∈ Finset.range Y, A * y + (x + s) ≤ X := by
      intro y hy
      have h := hX y hy
      have harr : A * y + (x + s) = x + y * A + s := by ring
      omega
    have hres := sum_card_divisors_progression_le A (x + s) Y X hcop hXs
    calc ∑ y ∈ Finset.range Y, (x + y * A + s).divisors.card
        = ∑ y ∈ Finset.range Y, (A * y + (x + s)).divisors.card := by
          refine Finset.sum_congr rfl fun y _ => ?_
          have harr : x + y * A + s = A * y + (x + s) := by ring
          rw [harr]
      _ ≤ 2 * ∑ d ∈ Finset.Icc 1 (Nat.sqrt X), (Y / d + 1) := hres
  calc ∑ y ∈ Finset.range Y,
        ∑ s ∈ Finset.Icc (K + 1) L, (x + y * A + s).divisors.card * b ^ (L - s)
      = ∑ s ∈ Finset.Icc (K + 1) L,
          ∑ y ∈ Finset.range Y, (x + y * A + s).divisors.card * b ^ (L - s) :=
        Finset.sum_comm
    _ = ∑ s ∈ Finset.Icc (K + 1) L,
          (∑ y ∈ Finset.range Y, (x + y * A + s).divisors.card) * b ^ (L - s) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_mul]
    _ ≤ ∑ s ∈ Finset.Icc (K + 1) L,
          b ^ (L - s) * (2 * ∑ d ∈ Finset.Icc 1 (Nat.sqrt X), (Y / d + 1)) :=
        Finset.sum_le_sum fun s hs => by
          rw [Nat.mul_comm (b ^ (L - s)) (2 * ∑ d ∈ Finset.Icc 1 (Nat.sqrt X), (Y / d + 1))]
          exact Nat.mul_le_mul (hinner s hs) (le_refl _)
    _ = (∑ s ∈ Finset.Icc (K + 1) L, b ^ (L - s))
          * (2 * ∑ d ∈ Finset.Icc 1 (Nat.sqrt X), (Y / d + 1)) := by
        rw [Finset.sum_mul]
    _ ≤ b ^ (L - K) * (2 * ∑ d ∈ Finset.Icc 1 (Nat.sqrt X), (Y / d + 1)) :=
        Nat.mul_le_mul (sum_pow_weight_middle_window_le b K L hb) (le_refl _)

/-- **Pigeonhole selection.**  If `Y` window values sum to at most `T`,
some value is at most `T / Y`. -/
theorem exists_le_div_of_sum_le (Y T : ℕ) (hY : 0 < Y) (W : ℕ → ℕ)
    (h : ∑ y ∈ Finset.range Y, W y ≤ T) :
    ∃ y : ℕ, y < Y ∧ W y ≤ T / Y := by
  by_contra hcon
  have hall : ∀ y ∈ Finset.range Y, T / Y + 1 ≤ W y := by
    intro y hy
    by_contra hle
    exact hcon ⟨y, Finset.mem_range.mp hy, Nat.lt_succ_iff.mp (Nat.not_le.mp hle)⟩
  have hsum : Y * (T / Y + 1) ≤ ∑ y ∈ Finset.range Y, W y := by
    calc Y * (T / Y + 1) = ∑ _y ∈ Finset.range Y, (T / Y + 1) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ ∑ y ∈ Finset.range Y, W y := Finset.sum_le_sum hall
  have hTlt : T < Y * (T / Y) + Y := by
    have h1 : Y * (T / Y) + T % Y = T := Nat.div_add_mod T Y
    have h2 : T % Y < Y := Nat.mod_lt _ hY
    calc T = Y * (T / Y) + T % Y := h1.symm
      _ < Y * (T / Y) + Y := Nat.add_lt_add_left h2 _
  have hexp : Y * (T / Y + 1) = Y * (T / Y) + Y := by ring
  have hcontra : Y * (T / Y) + Y ≤ T := by
    rw [← hexp]
    exact le_trans hsum h
  exact absurd (lt_of_lt_of_le hTlt hcontra) (lt_irrefl T)

/-! Explicit bounds and construction of the certificates. -/

/-- **Parameter closure kernel.**  The linear function `c·κ + e` is dominated
by `2^κ` at `κ = 3c + e`: cube `c + 1 ≤ 2^c` and absorb the slack. -/
theorem param_linear_le_two_pow (c e : ℕ) :
    c * (3 * c + e) + e ≤ 2 ^ (3 * c + e) := by
  have hc : c + 1 ≤ 2 ^ c := Nat.lt_two_pow_self
  have he : e + 1 ≤ 2 ^ e := Nat.lt_two_pow_self
  have hcube : (c + 1) ^ 3 * (e + 1) ≤ 2 ^ (3 * c + e) := by
    calc (c + 1) ^ 3 * (e + 1) ≤ (2 ^ c) ^ 3 * 2 ^ e :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hc 3) he
      _ = 2 ^ (c * 3) * 2 ^ e := by rw [pow_mul]
      _ = 2 ^ (c * 3 + e) := (pow_add 2 (c * 3) e).symm
      _ = 2 ^ (3 * c + e) := by rw [Nat.mul_comm c 3]
  calc c * (3 * c + e) + e = 3 * c ^ 2 + c * e + e := by ring
    _ ≤ (c ^ 3 * e + 3 * c ^ 2 * e + 2 * c * e + c ^ 3 + 3 * c + 1)
          + (3 * c ^ 2 + c * e + e) := Nat.le_add_left _ _
    _ = (c + 1) ^ 3 * (e + 1) := by ring
    _ ≤ 2 ^ (3 * c + e) := hcube

/-- **Dyadic harmonic core.**  `∑_{d=1}^{S} ⌊Y/d⌋ ≤ Y·(J+1)` whenever
`S ≤ 2^J`: each dyadic bucket `(2^j, 2^{j+1}]` contributes at most `Y`. -/
theorem harmonic_div_sum_core (J : ℕ) :
    ∀ S Y : ℕ, S ≤ 2 ^ J → ∑ d ∈ Finset.Icc 1 S, Y / d ≤ Y * (J + 1) := by
  induction J with
  | zero =>
      intro S Y hS
      norm_num at hS
      interval_cases S
      · rw [Finset.Icc_eq_empty (by omega : ¬ (1 : ℕ) ≤ 0), Finset.sum_empty]
        omega
      · rw [Finset.Icc_self, Finset.sum_singleton, Nat.div_one]
        omega
  | succ J ih =>
      intro S Y hS
      by_cases hS2 : S ≤ 2 ^ J
      · calc ∑ d ∈ Finset.Icc 1 S, Y / d ≤ Y * (J + 1) := ih S Y hS2
          _ ≤ Y * (J + 1 + 1) := Nat.mul_le_mul_left Y (by omega)
      · have hS2' : 2 ^ J < S := not_le.mp hS2
        have h2Jpos : 0 < 2 ^ J := pow_pos (by norm_num) J
        have hle : 2 ^ J ≤ S := Nat.le_of_lt hS2'
        have hsplit : Finset.Icc 1 S = Finset.Icc 1 (2 ^ J) ∪ Finset.Ioc (2 ^ J) S := by
          ext a
          simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
          omega
        have hdisj : Disjoint (Finset.Icc 1 (2 ^ J)) (Finset.Ioc (2 ^ J) S) := by
          rw [Finset.disjoint_left]
          intro a ha hb
          rw [Finset.mem_Icc] at ha
          rw [Finset.mem_Ioc] at hb
          omega
        rw [hsplit, Finset.sum_union hdisj]
        have h1 : ∑ d ∈ Finset.Icc 1 (2 ^ J), Y / d ≤ Y * (J + 1) :=
          ih (2 ^ J) Y (le_refl _)
        have h2 : ∑ d ∈ Finset.Ioc (2 ^ J) S, Y / d ≤ Y := by
          have hbound : ∀ d ∈ Finset.Ioc (2 ^ J) S, Y / d ≤ Y / 2 ^ J := by
            intro d hd
            rw [Finset.mem_Ioc] at hd
            exact Nat.div_le_div_left (Nat.le_of_lt hd.1) h2Jpos
          have hcardsum : ∑ d ∈ Finset.Ioc (2 ^ J) S, Y / d
              ≤ (Finset.Ioc (2 ^ J) S).card • (Y / 2 ^ J) :=
            Finset.sum_le_card_nsmul _ _ _ hbound
          have hcard : (Finset.Ioc (2 ^ J) S).card = S - 2 ^ J := Nat.card_Ioc _ _
          have hcard2 : S - 2 ^ J ≤ 2 ^ J := by
            have hpow : (2 : ℕ) ^ (J + 1) = 2 * 2 ^ J := by rw [pow_succ]; ring
            omega
          have hmul : (S - 2 ^ J) * (Y / 2 ^ J) ≤ 2 ^ J * (Y / 2 ^ J) :=
            Nat.mul_le_mul_right _ hcard2
          have hfold : 2 ^ J * (Y / 2 ^ J) ≤ Y := Nat.mul_div_le Y (2 ^ J)
          rw [hcard, smul_eq_mul] at hcardsum
          omega
        calc (∑ d ∈ Finset.Icc 1 (2 ^ J), Y / d) + ∑ d ∈ Finset.Ioc (2 ^ J) S, Y / d
            ≤ Y * (J + 1) + Y := Nat.add_le_add h1 h2
          _ = Y * (J + 1 + 1) := by ring

/-- **Dyadic harmonic compression.**  `∑_{d=1}^{S} (⌊Y/d⌋ + 1) ≤ Y·(J+1) + S`
for `S ≤ 2^J` — the closed form that turns the raw progression divisor
average into a parameter-usable middle bound. -/
theorem harmonic_div_sum_le (S Y J : ℕ) (hS : S ≤ 2 ^ J) :
    ∑ d ∈ Finset.Icc 1 S, (Y / d + 1) ≤ Y * (J + 1) + S := by
  have hsplit : ∑ d ∈ Finset.Icc 1 S, (Y / d + 1)
      = (∑ d ∈ Finset.Icc 1 S, Y / d) + (S + 1 - 1) * 1 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
  have hcore := harmonic_div_sum_core J S Y hS
  omega

/-- **Bertrand prime block.**  `r` distinct primes in `(m, 2^r·m]`, produced
by chaining Bertrand's postulate — bounded fresh prime supply with no
prime-counting input. -/
theorem exists_bertrand_prime_block (m r : ℕ) (hm : 1 ≤ m) :
    ∃ Q : Finset ℕ, Q.card = r ∧ (∀ p ∈ Q, Nat.Prime p) ∧
      (∀ p ∈ Q, m < p) ∧ (∀ p ∈ Q, p ≤ 2 ^ r * m) := by
  induction r with
  | zero => exact ⟨∅, by simp, by simp, by simp, by simp⟩
  | succ r ih =>
      obtain ⟨Q, hcard, hprime, hgt, hle⟩ := ih
      have hn0 : 2 ^ r * m ≠ 0 := by positivity
      obtain ⟨p, hp, hpgt, hple⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ r * m) hn0
      have hpnotin : p ∉ Q := fun hmem => absurd (hle p hmem) (not_le.mpr hpgt)
      refine ⟨insert p Q, ?_, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hpnotin, hcard]
      · intro x hx
        rcases Finset.mem_insert.mp hx with h | h
        · exact h ▸ hp
        · exact hprime x h
      · intro x hx
        rcases Finset.mem_insert.mp hx with h | h
        · have h1 : m ≤ 2 ^ r * m := Nat.le_mul_of_pos_left m (pow_pos (by norm_num) r)
          omega
        · exact hgt x h
      · intro x hx
        rcases Finset.mem_insert.mp hx with h | h
        · have h2 : 2 * (2 ^ r * m) = 2 ^ (r + 1) * m := by rw [pow_succ]; ring
          omega
        · have h3 : 2 ^ r * m ≤ 2 ^ (r + 1) * m := by
            have h4 : (2 : ℕ) ^ r ≤ 2 ^ (r + 1) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
            exact Nat.mul_le_mul_right m h4
          have := hle x h
          omega

/-- **Bounded disjoint prime blocks.**  A triangular family of pairwise
disjoint prime blocks — block `r` has `r` primes — all in `(L, m]` with the
explicit global ceiling `m ≤ 2^(K(K+1))·(L+1)`.  Disjointness comes from
stacking Bertrand intervals, never from primes exceeding an accumulated
modulus. -/
theorem exists_bounded_disjoint_prime_blocks (L K : ℕ) :
    ∃ (P : ℕ → Finset ℕ) (m : ℕ),
      L + 1 ≤ m ∧ m ≤ 2 ^ (K * (K + 1)) * (L + 1) ∧
      (∀ r ∈ Finset.Icc 1 K, (P r).card = r) ∧
      (∀ r ∈ Finset.Icc 1 K, ∀ p ∈ P r, Nat.Prime p) ∧
      (∀ r ∈ Finset.Icc 1 K, ∀ p ∈ P r, L < p) ∧
      (∀ r ∈ Finset.Icc 1 K, ∀ p ∈ P r, p ≤ m) ∧
      (∀ r s, r ∈ Finset.Icc 1 K → s ∈ Finset.Icc 1 K → r ≠ s →
        Disjoint (P r) (P s)) := by
  induction K with
  | zero =>
      refine ⟨fun _ => ∅, L + 1, le_refl _, by simp, ?_, ?_, ?_, ?_, ?_⟩
      · intro r hr; exact absurd (Finset.mem_Icc.mp hr) (by omega)
      · intro r hr; exact absurd (Finset.mem_Icc.mp hr) (by omega)
      · intro r hr; exact absurd (Finset.mem_Icc.mp hr) (by omega)
      · intro r hr; exact absurd (Finset.mem_Icc.mp hr) (by omega)
      · intro r s hr hs hrs; exact absurd (Finset.mem_Icc.mp hr) (by omega)
  | succ K ih =>
      obtain ⟨P, m, hLm, hmB, hcards, hprimes, hgtL, hlem, hdisj⟩ := ih
      obtain ⟨Q, hQcard, hQprime, hQgt, hQle⟩ :=
        exists_bertrand_prime_block m (K + 1) (by omega)
      refine ⟨fun r => if r = K + 1 then Q else P r, 2 ^ (K + 1) * m,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have h1 : m ≤ 2 ^ (K + 1) * m :=
          Nat.le_mul_of_pos_left m (pow_pos (by norm_num) _)
        omega
      · calc 2 ^ (K + 1) * m
            ≤ 2 ^ (K + 1) * (2 ^ (K * (K + 1)) * (L + 1)) :=
              Nat.mul_le_mul_left _ hmB
          _ = 2 ^ ((K + 1) + K * (K + 1)) * (L + 1) := by
              rw [← mul_assoc, ← pow_add]
          _ ≤ 2 ^ ((K + 1) * (K + 1 + 1)) * (L + 1) := by
              have h5 : (K + 1) * (K + 1 + 1)
                  = ((K + 1) + K * (K + 1)) + (K + 1) := by ring
              have h6 : (K + 1) + K * (K + 1) ≤ (K + 1) * (K + 1 + 1) := by omega
              exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) h6)
      · intro r hr
        dsimp only
        rcases Finset.mem_Icc.mp hr with ⟨hr1, hr2⟩
        by_cases h : r = K + 1
        · rw [if_pos h, hQcard, h]
        · rw [if_neg h]
          exact hcards r (Finset.mem_Icc.mpr ⟨hr1, by omega⟩)
      · intro r hr p hp
        dsimp only at hp
        rcases Finset.mem_Icc.mp hr with ⟨hr1, hr2⟩
        by_cases h : r = K + 1
        · rw [if_pos h] at hp
          exact hQprime p hp
        · rw [if_neg h] at hp
          exact hprimes r (Finset.mem_Icc.mpr ⟨hr1, by omega⟩) p hp
      · intro r hr p hp
        dsimp only at hp
        rcases Finset.mem_Icc.mp hr with ⟨hr1, hr2⟩
        by_cases h : r = K + 1
        · rw [if_pos h] at hp
          have := hQgt p hp
          omega
        · rw [if_neg h] at hp
          exact hgtL r (Finset.mem_Icc.mpr ⟨hr1, by omega⟩) p hp
      · intro r hr p hp
        dsimp only at hp
        rcases Finset.mem_Icc.mp hr with ⟨hr1, hr2⟩
        by_cases h : r = K + 1
        · rw [if_pos h] at hp
          have h1 : 2 ^ (K + 1) = 2 ^ (K + 1) := rfl
          exact hQle p hp
        · rw [if_neg h] at hp
          have h1 : p ≤ m := hlem r (Finset.mem_Icc.mpr ⟨hr1, by omega⟩) p hp
          have h2 : m ≤ 2 ^ (K + 1) * m :=
            Nat.le_mul_of_pos_left m (pow_pos (by norm_num) _)
          omega
      · intro r s hr hs hrs
        dsimp only
        rcases Finset.mem_Icc.mp hr with ⟨hr1, hr2⟩
        rcases Finset.mem_Icc.mp hs with ⟨hs1, hs2⟩
        by_cases h1 : r = K + 1
        · have h2 : ¬ s = K + 1 := by omega
          rw [if_pos h1, if_neg h2, Finset.disjoint_left]
          intro p hpQ hpPs
          have hgt := hQgt p hpQ
          have hle := hlem s (Finset.mem_Icc.mpr ⟨hs1, by omega⟩) p hpPs
          omega
        · rw [if_neg h1]
          by_cases h2 : s = K + 1
          · rw [if_pos h2, Finset.disjoint_left]
            intro p hpPr hpQ
            have hgt := hQgt p hpQ
            have hle := hlem r (Finset.mem_Icc.mpr ⟨hr1, by omega⟩) p hpPr
            omega
          · rw [if_neg h2]
            exact hdisj r s (Finset.mem_Icc.mpr ⟨hr1, by omega⟩)
              (Finset.mem_Icc.mpr ⟨hs1, by omega⟩) hrs

/-- **Normalised simultaneous CRT.**  Pairwise coprime moduli share a common
residue *below the product of the moduli* — the height-aware form: old
congruences transfer by divisibility, and the representative never leaves
`[0, ∏ m_r)`. -/
theorem exists_bounded_crt_residue (K : ℕ) (m c : ℕ → ℕ)
    (hpos : ∀ r ∈ Finset.Icc 1 K, 0 < m r)
    (hcop : ∀ r s, r ∈ Finset.Icc 1 K → s ∈ Finset.Icc 1 K → r ≠ s →
      Nat.Coprime (m r) (m s)) :
    ∃ x : ℕ, x < ∏ r ∈ Finset.Icc 1 K, m r ∧
      ∀ r ∈ Finset.Icc 1 K, x ≡ c r [MOD m r] := by
  induction K with
  | zero =>
      refine ⟨0, ?_, ?_⟩
      · rw [Finset.Icc_eq_empty (by omega : ¬ (1 : ℕ) ≤ 0), Finset.prod_empty]
        omega
      · intro r hr
        exact absurd (Finset.mem_Icc.mp hr) (by omega)
  | succ K ih =>
      have hsub : ∀ r, r ∈ Finset.Icc 1 K → r ∈ Finset.Icc 1 (K + 1) := by
        intro r hr
        rcases Finset.mem_Icc.mp hr with ⟨h1, h2⟩
        exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
      obtain ⟨x₀, hx₀lt, hx₀cong⟩ := ih (fun r hr => hpos r (hsub r hr))
        (fun r s hr hs hrs => hcop r s (hsub r hr) (hsub s hs) hrs)
      have hK1mem : K + 1 ∈ Finset.Icc 1 (K + 1) :=
        Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩
      have hcopA : Nat.Coprime (∏ r ∈ Finset.Icc 1 K, m r) (m (K + 1)) :=
        Nat.Coprime.prod_left fun r hr =>
          hcop r (K + 1) (hsub r hr) hK1mem
            (by rcases Finset.mem_Icc.mp hr with ⟨_, h2⟩; omega)
      have hA0 : (∏ r ∈ Finset.Icc 1 K, m r) ≠ 0 := by
        have h1 : 0 < ∏ r ∈ Finset.Icc 1 K, m r :=
          Finset.prod_pos fun r hr => hpos r (hsub r hr)
        omega
      have hm0 : m (K + 1) ≠ 0 := by
        have := hpos (K + 1) hK1mem
        omega
      have hlt := Nat.chineseRemainder_lt_mul hcopA x₀ (c (K + 1)) hA0 hm0
      obtain ⟨hcong1, hcong2⟩ := (Nat.chineseRemainder hcopA x₀ (c (K + 1))).2
      refine ⟨(Nat.chineseRemainder hcopA x₀ (c (K + 1)) : ℕ), ?_, ?_⟩
      · rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ K + 1)]
        exact hlt
      · intro r hr
        rcases Finset.mem_Icc.mp hr with ⟨hr1, hr2⟩
        by_cases hrK : r ≤ K
        · have hrmem : r ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hr1, hrK⟩
          have hdvd : m r ∣ ∏ j ∈ Finset.Icc 1 K, m j :=
            Finset.dvd_prod_of_mem m hrmem
          exact (Nat.ModEq.of_dvd hdvd hcong1).trans (hx₀cong r hrmem)
        · have hreq : r = K + 1 := by omega
          rw [hreq]
          exact hcong2

/-- A bounded CRT frame gives the first block of divisor-count divisibilities.
Its supporting primes exceed the full window length. -/
theorem exists_bounded_first_block_frame
    (b L K : ℕ) (hb : 2 ≤ b) (hK : 1 ≤ K) (hKL : K ≤ L) :
    ∃ x A : ℕ, 0 < A ∧ x < A ∧ L + 1 ≤ A ∧
      A ≤ (2 ^ (K * (K + 1)) * (L + 1)) ^ (b * K ^ 2) ∧
      (∀ p : ℕ, Nat.Prime p → p ∣ A → L < p ∧ ∃ r ∈ Finset.Icc 1 K, p ∣ x + r) ∧
      (∀ y : ℕ, ∀ r ∈ Finset.Icc 1 K, b ^ r ∣ (x + y * A + r).divisors.card) := by
  classical
  obtain ⟨P, M, hLM, hMB, hcards, hprimes, hgtL, hleM, hdisj⟩ :=
    exists_bounded_disjoint_prime_blocks L K
  set π : ℕ → ℕ := fun r => ∏ p ∈ P r, p with hπdef
  set mm : ℕ → ℕ := fun r => (π r) ^ b with hmmdef
  have hπpos : ∀ r ∈ Finset.Icc 1 K, 0 < π r := fun r hr =>
    Finset.prod_pos fun p hp => (hprimes r hr p hp).pos
  have hπ2 : ∀ r ∈ Finset.Icc 1 K, 2 ≤ π r := by
    intro r hr
    rcases Finset.mem_Icc.mp hr with ⟨hr1, hr2⟩
    have hne : (P r).Nonempty := by
      rw [← Finset.card_pos, hcards r hr]
      omega
    obtain ⟨p₀, hp₀⟩ := hne
    have h1 : p₀ ≤ π r := Nat.le_of_dvd (hπpos r hr) (Finset.dvd_prod_of_mem _ hp₀)
    have h2 := (hprimes r hr p₀ hp₀).two_le
    omega
  have hπgtL : ∀ r ∈ Finset.Icc 1 K, L < π r := by
    intro r hr
    rcases Finset.mem_Icc.mp hr with ⟨hr1, hr2⟩
    have hne : (P r).Nonempty := by
      rw [← Finset.card_pos, hcards r hr]
      omega
    obtain ⟨p₀, hp₀⟩ := hne
    have h1 : p₀ ≤ π r := Nat.le_of_dvd (hπpos r hr) (Finset.dvd_prod_of_mem _ hp₀)
    have h2 := hgtL r hr p₀ hp₀
    omega
  have hmmpos : ∀ r ∈ Finset.Icc 1 K, 0 < mm r := fun r hr => pow_pos (hπpos r hr) b
  have hmmcop : ∀ r s, r ∈ Finset.Icc 1 K → s ∈ Finset.Icc 1 K → r ≠ s →
      Nat.Coprime (mm r) (mm s) := by
    intro r s hr hs hrs
    have hππ : Nat.Coprime (π r) (π s) := by
      apply Nat.Coprime.prod_left
      intro p hp
      have h1 : Nat.Coprime (π s) p := by
        apply Nat.Coprime.prod_left
        intro p' hp'
        have hne' : p' ≠ p := by
          intro heq
          have hp'' : p ∈ P s := heq ▸ hp'
          exact (Finset.disjoint_left.mp (hdisj r s hr hs hrs) hp) hp''
        exact (Nat.coprime_primes (hprimes s hs p' hp') (hprimes r hr p hp)).mpr hne'
      exact h1.symm
    exact Nat.Coprime.pow b b hππ
  have hrle : ∀ r ∈ Finset.Icc 1 K, r ≤ (π r) ^ (b - 1) := by
    intro r hr
    rcases Finset.mem_Icc.mp hr with ⟨hr1, hr2⟩
    have h1 : π r ≤ (π r) ^ (b - 1) := Nat.le_self_pow (by omega) _
    have h2 := hπgtL r hr
    omega
  obtain ⟨x, hxlt, hxcong⟩ := exists_bounded_crt_residue K mm
    (fun r => (π r) ^ (b - 1) - r) hmmpos hmmcop
  set A : ℕ := ∏ r ∈ Finset.Icc 1 K, mm r with hAdef
  have hApos : 0 < A := Finset.prod_pos hmmpos
  have hmmdvdA : ∀ r ∈ Finset.Icc 1 K, mm r ∣ A := fun r hr =>
    Finset.dvd_prod_of_mem mm hr
  have h1mem : (1 : ℕ) ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨le_refl _, hK⟩
  have hLA : L + 1 ≤ A := by
    have h1 : mm 1 ≤ A := Nat.le_of_dvd hApos (hmmdvdA 1 h1mem)
    have h2 : π 1 ≤ mm 1 := Nat.le_self_pow (by omega) _
    have h3 := hπgtL 1 h1mem
    omega
  have hshift : ∀ r ∈ Finset.Icc 1 K, x + r ≡ (π r) ^ (b - 1) [MOD mm r] := by
    intro r hr
    have h1 := (hxcong r hr).add_right r
    have h2 : (π r) ^ (b - 1) - r + r = (π r) ^ (b - 1) :=
      Nat.sub_add_cancel (hrle r hr)
    rwa [h2] at h1
  have hprogcong : ∀ y : ℕ, ∀ r ∈ Finset.Icc 1 K,
      x + y * A + r ≡ (π r) ^ (b - 1) [MOD mm r] := by
    intro y r hr
    have h1 : mm r ∣ y * A := Dvd.dvd.mul_left (hmmdvdA r hr) y
    have h2 : x + y * A + r ≡ x + 0 + r [MOD mm r] :=
      ((Nat.ModEq.refl x).add ((Nat.modEq_zero_iff_dvd).mpr h1)).add_right r
    have h3 : x + 0 + r = x + r := by ring
    rw [h3] at h2
    exact h2.trans (hshift r hr)
  have hval : ∀ y : ℕ, ∀ r ∈ Finset.Icc 1 K, ∀ p ∈ P r,
      (x + y * A + r).factorization p = b - 1 := by
    intro y r hr p hp
    exact factorization_eq_of_modEq_prod_pow b hb (P r)
      (fun p' hp' => hprimes r hr p' hp') (hπ2 r hr) _ (hprogcong y r hr) p hp
  refine ⟨x, A, hApos, hxlt, hLA, ?_, ?_, ?_⟩
  ·
    have hMpos : 0 < M := by omega
    have hπleMK : ∀ r ∈ Finset.Icc 1 K, π r ≤ M ^ K := by
      intro r hr
      have h1 : π r ≤ M ^ (P r).card :=
        Finset.prod_le_pow_card (P r) _ M (fun p hp => hleM r hr p hp)
      have h2 : M ^ (P r).card = M ^ r := by rw [hcards r hr]
      have h3 : M ^ r ≤ M ^ K :=
        Nat.pow_le_pow_right hMpos (Finset.mem_Icc.mp hr).2
      omega
    have hmmle : ∀ r ∈ Finset.Icc 1 K, mm r ≤ (M ^ K) ^ b := fun r hr =>
      Nat.pow_le_pow_left (hπleMK r hr) b
    have hAle1 : A ≤ ((M ^ K) ^ b) ^ K := by
      have h1 : A ≤ ((M ^ K) ^ b) ^ (Finset.Icc 1 K).card :=
        Finset.prod_le_pow_card _ _ _ hmmle
      have h2 : (Finset.Icc 1 K).card = K := by rw [Nat.card_Icc]; omega
      rwa [h2] at h1
    have hAle2 : ((M ^ K) ^ b) ^ K = M ^ (b * K ^ 2) := by
      rw [← pow_mul, ← pow_mul]
      congr 1
      ring
    have hMle : M ^ (b * K ^ 2) ≤ (2 ^ (K * (K + 1)) * (L + 1)) ^ (b * K ^ 2) :=
      Nat.pow_le_pow_left hMB _
    omega
  ·
    intro p hp hpA
    rw [hAdef] at hpA
    obtain ⟨r, hrmem, hpmm⟩ := Prime.exists_mem_finset_dvd hp.prime hpA
    have hpπ : p ∣ π r := hp.dvd_of_dvd_pow hpmm
    obtain ⟨p', hp'mem, hpp'⟩ := Prime.exists_mem_finset_dvd hp.prime hpπ
    have heq : p = p' :=
      (Nat.prime_dvd_prime_iff_eq hp (hprimes r hrmem p' hp'mem)).mp hpp'
    have hpP : p ∈ P r := heq ▸ hp'mem
    refine ⟨hgtL r hrmem p hpP, r, hrmem, ?_⟩
    have h1 : p ∣ mm r := hpπ.trans (dvd_pow_self (π r) (by omega : b ≠ 0))
    have h2 : x + r ≡ (π r) ^ (b - 1) [MOD p] :=
      Nat.ModEq.of_dvd h1 (hshift r hrmem)
    have h3 : p ∣ (π r) ^ (b - 1) :=
      hpπ.trans (dvd_pow_self (π r) (by omega : b - 1 ≠ 0))
    have h4 : (π r) ^ (b - 1) ≡ 0 [MOD p] := (Nat.modEq_zero_iff_dvd).mpr h3
    exact (Nat.modEq_zero_iff_dvd).mp (h2.trans h4)
  ·
    intro y r hr
    have hne : x + y * A + r ≠ 0 := by
      have := (Finset.mem_Icc.mp hr).1
      omega
    have hdvd := bpow_dvd_card_divisors_of_exact_prime_block b (x + y * A + r)
      hb hne (P r) (fun p hp => hval y r hr p hp)
    rwa [hcards r hr] at hdvd

/-- **Selected weighted middle for an external supported frame.**  The
middle-window selection argument, freed from the internal CRT supply: any
`x, A` with exposed support yield some `y < Y` whose weighted middle sum is
bounded by the elementary divisor-pair average.  This is the consumer the
bounded frame feeds. -/
theorem selected_weighted_middle_of_supported_frame
    (b x A K L Y : ℕ) (hb : 2 ≤ b) (hY : 0 < Y)
    (hsupp : ∀ p : ℕ, Nat.Prime p → p ∣ A → L < p ∧ ∃ r ∈ Finset.Icc 1 K, p ∣ x + r) :
    ∃ y : ℕ, y < Y ∧
      ∑ s ∈ Finset.Icc (K + 1) L, (x + y * A + s).divisors.card * b ^ (L - s)
        ≤ (b ^ (L - K)
            * (2 * ∑ d ∈ Finset.Icc 1 (Nat.sqrt (x + Y * A + L)), (Y / d + 1))) / Y := by
  have hX : ∀ y ∈ Finset.range Y, x + y * A + L ≤ x + Y * A + L := by
    intro y hy
    have hyY : y ≤ Y := Nat.le_of_lt (Finset.mem_range.mp hy)
    have hmul : y * A ≤ Y * A := Nat.mul_le_mul_right A hyY
    omega
  have htotal := sum_weighted_middle_window_le b x A K L Y (x + Y * A + L) hb hsupp hX
  exact exists_le_div_of_sum_le Y
    (b ^ (L - K) * (2 * ∑ d ∈ Finset.Icc 1 (Nat.sqrt (x + Y * A + L)), (Y / d + 1)))
    hY
    (fun y => ∑ s ∈ Finset.Icc (K + 1) L, (x + y * A + s).divisors.card * b ^ (L - s))
    htotal

/-- **Certificate parameter arithmetic.**  For `K = 9(q+b+100)` and the
explicit `κ`, `E` below: the middle cost `4q(E+κ+5)` fits under `b^K`, the
far-tail exponent budget `2E+κ+q+4` fits under `2^κ`, and `K ≤ 2^κ`.
Everything reduces to `n < 2^n` and exponent bookkeeping — no logarithms,
no analytic input. -/
theorem certificate_param_arithmetic
    (b q K κ E : ℕ) (hb : 2 ≤ b) (hq : 0 < q)
    (hK : K = 9 * (q + b + 100))
    (hκ : κ = 3 * (2 * b * K ^ 2 + 1) + (2 * b * K ^ 2 * (K * (K + 1) + 1) + q + 4))
    (hE : E = b * K ^ 2 * (K * (K + 1) + κ + 1)) :
    4 * q * (E + κ + 5) ≤ b ^ K ∧ 2 * E + κ + q + 4 ≤ 2 ^ κ ∧ 1 ≤ K ∧ K ≤ 2 ^ κ := by
  have hK1 : 1 ≤ K := by omega
  have hKκ : K ≤ κ := by
    have h1 : K ≤ K * K := Nat.le_mul_of_pos_left K (by omega)
    have h2 : K * K ≤ b * (K * K) := Nat.le_mul_of_pos_left (K * K) (by omega)
    have h3 : b * (K * K) = b * K ^ 2 := by ring
    have h4 : 2 * (b * K ^ 2) = 2 * b * K ^ 2 := by ring
    omega
  have hκpow : κ < 2 ^ κ := Nat.lt_two_pow_self
  have hKκpow : K ≤ 2 ^ κ := by omega
  have hclosure : 2 * E + κ + q + 4 ≤ 2 ^ κ := by
    have hkey := param_linear_le_two_pow (2 * b * K ^ 2 + 1)
      (2 * b * K ^ 2 * (K * (K + 1) + 1) + q + 4)
    rw [← hκ] at hkey
    have hle : 2 * E + κ + q + 4
        = (2 * b * K ^ 2 + 1) * κ + (2 * b * K ^ 2 * (K * (K + 1) + 1) + q + 4) := by
      rw [hE]; ring
    omega
  have hgrind : 4 * q * (E + κ + 5) ≤ b ^ K := by
    have hq2 : q < 2 ^ q := Nat.lt_two_pow_self
    have hb2 : b < 2 ^ b := Nat.lt_two_pow_self
    have hKle : K ≤ 2 ^ (q + b + 10) := by
      have h1 : q + b < 2 ^ (q + b) := Nat.lt_two_pow_self
      have h2 : (2 : ℕ) ^ (q + b + 10) = 2 ^ (q + b) * 1024 := by
        rw [pow_add]; norm_num
      omega
    have hK1le : K + 1 ≤ 2 ^ (q + b + 11) := by
      have h2 : (2 : ℕ) ^ (q + b + 11) = 2 ^ (q + b + 10) * 2 := pow_succ 2 (q + b + 10)
      omega
    have hKsq : K ^ 2 ≤ 2 ^ (2 * q + 2 * b + 20) := by
      have h1 : K ^ 2 = K * K := by ring
      have h2 : K * K ≤ 2 ^ (q + b + 10) * 2 ^ (q + b + 10) := Nat.mul_le_mul hKle hKle
      have h3 : (2 : ℕ) ^ (q + b + 10) * 2 ^ (q + b + 10) = 2 ^ (2 * q + 2 * b + 20) := by
        rw [← pow_add]; congr 1; ring
      omega
    have hKK1 : K * (K + 1) ≤ 2 ^ (2 * q + 2 * b + 21) := by
      have h2 : K * (K + 1) ≤ 2 ^ (q + b + 10) * 2 ^ (q + b + 11) :=
        Nat.mul_le_mul hKle hK1le
      have h3 : (2 : ℕ) ^ (q + b + 10) * 2 ^ (q + b + 11) = 2 ^ (2 * q + 2 * b + 21) := by
        rw [← pow_add]; congr 1; ring
      omega
    have hbK2 : b * K ^ 2 ≤ 2 ^ (3 * q + 3 * b + 20) := by
      have h1 : b * K ^ 2 ≤ 2 ^ b * 2 ^ (2 * q + 2 * b + 20) :=
        Nat.mul_le_mul (Nat.le_of_lt hb2) hKsq
      have h2 : (2 : ℕ) ^ b * 2 ^ (2 * q + 2 * b + 20) = 2 ^ (2 * q + 3 * b + 20) := by
        rw [← pow_add]; congr 1; ring
      have h3 : (2 : ℕ) ^ (2 * q + 3 * b + 20) ≤ 2 ^ (3 * q + 3 * b + 20) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hKK1' : K * (K + 1) + 1 ≤ 2 ^ (2 * q + 2 * b + 22) := by
      have h1 : (1 : ℕ) ≤ 2 ^ (2 * q + 2 * b + 21) := Nat.one_le_two_pow
      have h2 : (2 : ℕ) ^ (2 * q + 2 * b + 22) = 2 ^ (2 * q + 2 * b + 21) * 2 :=
        pow_succ 2 _
      omega
    have hκle : κ ≤ 2 ^ (5 * q + 5 * b + 46) := by
      have hprod : b * K ^ 2 * (K * (K + 1) + 1) ≤ 2 ^ (5 * q + 5 * b + 42) := by
        have h1 : b * K ^ 2 * (K * (K + 1) + 1)
            ≤ 2 ^ (3 * q + 3 * b + 20) * 2 ^ (2 * q + 2 * b + 22) :=
          Nat.mul_le_mul hbK2 hKK1'
        have h2 : (2 : ℕ) ^ (3 * q + 3 * b + 20) * 2 ^ (2 * q + 2 * b + 22)
            = 2 ^ (5 * q + 5 * b + 42) := by
          rw [← pow_add]; congr 1; ring
        omega
      have hκ' : κ = 6 * (b * K ^ 2) + 2 * (b * K ^ 2 * (K * (K + 1) + 1)) + (q + 7) := by
        rw [hκ]; ring
      have hq7 : q + 7 ≤ 2 ^ (q + 3) := by
        have h1 : (2 : ℕ) ^ (q + 3) = 2 ^ q * 8 := by rw [pow_add]; norm_num
        omega
      have hup1 : (2 : ℕ) ^ (3 * q + 3 * b + 20) ≤ 2 ^ (5 * q + 5 * b + 42) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have hup2 : (2 : ℕ) ^ (q + 3) ≤ 2 ^ (5 * q + 5 * b + 42) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have hfin : (2 : ℕ) ^ (5 * q + 5 * b + 46) = 2 ^ (5 * q + 5 * b + 42) * 16 := by
        rw [show 5 * q + 5 * b + 46 = 5 * q + 5 * b + 42 + 4 by omega, pow_add]
        norm_num
      omega
    have hEle : E ≤ 2 ^ (8 * q + 8 * b + 70) := by
      have hin : K * (K + 1) + κ + 1 ≤ 2 ^ (5 * q + 5 * b + 48) := by
        have h1 : (2 : ℕ) ^ (2 * q + 2 * b + 21) ≤ 2 ^ (5 * q + 5 * b + 46) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : (1 : ℕ) ≤ 2 ^ (5 * q + 5 * b + 46) := Nat.one_le_two_pow
        have h3 : (2 : ℕ) ^ (5 * q + 5 * b + 48) = 2 ^ (5 * q + 5 * b + 46) * 4 := by
          rw [show 5 * q + 5 * b + 48 = 5 * q + 5 * b + 46 + 2 by omega, pow_add]
          norm_num
        omega
      have h4 : E ≤ 2 ^ (3 * q + 3 * b + 20) * 2 ^ (5 * q + 5 * b + 48) := by
        rw [hE]
        exact Nat.mul_le_mul hbK2 hin
      have h5 : (2 : ℕ) ^ (3 * q + 3 * b + 20) * 2 ^ (5 * q + 5 * b + 48)
          = 2 ^ (8 * q + 8 * b + 68) := by
        rw [← pow_add]; congr 1; ring
      have h6 : (2 : ℕ) ^ (8 * q + 8 * b + 68) ≤ 2 ^ (8 * q + 8 * b + 70) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hEκ5 : E + κ + 5 ≤ 2 ^ (8 * q + 8 * b + 72) := by
      have h1 : (2 : ℕ) ^ (5 * q + 5 * b + 46) ≤ 2 ^ (8 * q + 8 * b + 70) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2a : (2 : ℕ) ^ 3 ≤ 2 ^ (8 * q + 8 * b + 70) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : (5 : ℕ) ≤ 2 ^ (8 * q + 8 * b + 70) := by
        norm_num at h2a
        omega
      have h3 : (2 : ℕ) ^ (8 * q + 8 * b + 72) = 2 ^ (8 * q + 8 * b + 70) * 4 := by
        rw [show 8 * q + 8 * b + 72 = 8 * q + 8 * b + 70 + 2 by omega, pow_add]
        norm_num
      omega
    have h4q : 4 * q ≤ 2 ^ (q + 2) := by
      have h1 : (2 : ℕ) ^ (q + 2) = 2 ^ q * 4 := by rw [pow_add]; norm_num
      omega
    have hprodf : 4 * q * (E + κ + 5) ≤ 2 ^ (q + 2) * 2 ^ (8 * q + 8 * b + 72) :=
      Nat.mul_le_mul h4q hEκ5
    have hexpf : (2 : ℕ) ^ (q + 2) * 2 ^ (8 * q + 8 * b + 72)
        = 2 ^ (9 * q + 8 * b + 74) := by
      rw [← pow_add]; congr 1; ring
    have hKexp : (2 : ℕ) ^ (9 * q + 8 * b + 74) ≤ 2 ^ K := by
      apply Nat.pow_le_pow_right (by norm_num)
      omega
    have hbK : (2 : ℕ) ^ K ≤ b ^ K := Nat.pow_le_pow_left hb K
    omega
  exact ⟨hgrind, hclosure, hK1, hKκpow⟩

/-- **Weighted divisor block certificates exist for every precision.**  For
every base `b ≥ 2` and every `q > 0`, explicit parameters
`K = 9(q+b+100)`, `L = 2^κ` and the bounded Bertrand/CRT frame produce a
weighted certificate `(N, K, L, C)`: first-block divisibility, weighted
middle sum ≤ `C`, and `q·(C + N + L + 2) < b^L`.  This discharges the
certificate-existence hypothesis of the weighted closure — the
divisor-average half and the size-control half of Erdős 1948, composed. -/
theorem exists_weighted_block_certificates (b : ℕ) (hb : 2 ≤ b) :
    ∀ q : ℕ, 0 < q → ∃ N K L C : ℕ, K ≤ L ∧
      (∀ r ∈ Finset.Icc 1 K, b ^ r ∣ (N + r).divisors.card) ∧
      (∑ r ∈ Finset.Icc (K + 1) L, (N + r).divisors.card * b ^ (L - r) ≤ C) ∧
      q * (C + (N + L + 2)) < b ^ L := by
  intro q hq
  set K : ℕ := 9 * (q + b + 100) with hKdef
  set κ : ℕ := 3 * (2 * b * K ^ 2 + 1) + (2 * b * K ^ 2 * (K * (K + 1) + 1) + q + 4)
    with hκdef
  set E : ℕ := b * K ^ 2 * (K * (K + 1) + κ + 1) with hEdef
  obtain ⟨hparamA, hparamB, hK1, hKκpow⟩ :=
    certificate_param_arithmetic b q K κ E hb hq hKdef hκdef hEdef
  set L : ℕ := 2 ^ κ with hLdef
  clear_value K κ E L
  have hKL : K ≤ L := hKκpow
  obtain ⟨x, A, hApos, hxA, hLA, hAle, hsupp, hfirst⟩ :=
    exists_bounded_first_block_frame b L K hb hK1 hKL
  have hA2E : A ≤ 2 ^ E := by
    have h1 : L + 1 ≤ 2 ^ (κ + 1) := by
      have h1a : (2 : ℕ) ^ (κ + 1) = 2 ^ κ * 2 := pow_succ 2 κ
      omega
    have h4 : A ≤ (2 ^ (K * (K + 1) + (κ + 1))) ^ (b * K ^ 2) := by
      calc A ≤ (2 ^ (K * (K + 1)) * (L + 1)) ^ (b * K ^ 2) := hAle
        _ ≤ (2 ^ (K * (K + 1)) * 2 ^ (κ + 1)) ^ (b * K ^ 2) := by
            apply Nat.pow_le_pow_left
            exact Nat.mul_le_mul_left _ h1
        _ = (2 ^ (K * (K + 1) + (κ + 1))) ^ (b * K ^ 2) := by rw [← pow_add]
    have h5 : ((2 : ℕ) ^ (K * (K + 1) + (κ + 1))) ^ (b * K ^ 2)
        = 2 ^ ((K * (K + 1) + (κ + 1)) * (b * K ^ 2)) := (pow_mul 2 _ _).symm
    have h6 : (2 : ℕ) ^ ((K * (K + 1) + (κ + 1)) * (b * K ^ 2)) ≤ 2 ^ E := by
      apply Nat.pow_le_pow_right (by norm_num)
      have h7 : E = (K * (K + 1) + (κ + 1)) * (b * K ^ 2) := by rw [hEdef]; ring
      omega
    omega
  obtain ⟨y, hyA, hWy⟩ :=
    selected_weighted_middle_of_supported_frame b x A K L A hb hApos hsupp
  refine ⟨x + y * A, K, L,
    (b ^ (L - K) * (2 * ∑ d ∈ Finset.Icc 1 (Nat.sqrt (x + A * A + L)), (A / d + 1))) / A,
    hKL, fun r hr => hfirst y r hr, hWy, ?_⟩
  set S : ℕ := Nat.sqrt (x + A * A + L) with hSdef
  have hSle : S ≤ A + L + 1 := by
    have h1 : x + A * A + L ≤ (A + L + 1) * (A + L + 1) := by
      have hexp : (A + L + 1) * (A + L + 1)
          = A * A + (2 * (A * (L + 1)) + (L + 1) * (L + 1)) := by ring
      have h2 : A ≤ A * (L + 1) := Nat.le_mul_of_pos_right A (by omega)
      have h3 : L + 1 ≤ (L + 1) * (L + 1) :=
        Nat.le_mul_of_pos_right (L + 1) (by omega)
      omega
    have h4 : Nat.sqrt (x + A * A + L) ≤ Nat.sqrt ((A + L + 1) * (A + L + 1)) :=
      Nat.sqrt_le_sqrt h1
    rw [Nat.sqrt_eq] at h4
    rw [hSdef]
    exact h4
  have hS2A : S ≤ 2 * A := by omega
  have hSpow : S ≤ 2 ^ (E + κ + 2) := by
    have h1 : (2 : ℕ) ^ (E + κ + 2) = 2 ^ E * 2 ^ (κ + 2) := pow_add 2 E (κ + 2)
    have h2 : (4 : ℕ) ≤ 2 ^ (κ + 2) := by
      have h2a : (2 : ℕ) ^ (κ + 2) = 2 ^ κ * 4 := by rw [pow_add]; norm_num
      have h2b : (1 : ℕ) ≤ 2 ^ κ := Nat.one_le_two_pow
      omega
    have h5 : 2 ^ E * 4 ≤ 2 ^ E * 2 ^ (κ + 2) := Nat.mul_le_mul_left _ h2
    omega
  have hHle : (∑ d ∈ Finset.Icc 1 S, (A / d + 1)) ≤ A * (E + κ + 5) := by
    have h1 := harmonic_div_sum_le S A (E + κ + 2) hSpow
    have h2 : A * (E + κ + 2 + 1) + 2 * A = A * (E + κ + 5) := by ring
    omega
  have hCle : (b ^ (L - K) * (2 * ∑ d ∈ Finset.Icc 1 S, (A / d + 1))) / A
      ≤ 2 * b ^ (L - K) * (E + κ + 5) := by
    have h1 : b ^ (L - K) * (2 * ∑ d ∈ Finset.Icc 1 S, (A / d + 1))
        ≤ b ^ (L - K) * (2 * (A * (E + κ + 5))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hHle)
    have h2 : b ^ (L - K) * (2 * (A * (E + κ + 5)))
        = A * (2 * b ^ (L - K) * (E + κ + 5)) := by ring
    calc (b ^ (L - K) * (2 * ∑ d ∈ Finset.Icc 1 S, (A / d + 1))) / A
        ≤ (A * (2 * b ^ (L - K) * (E + κ + 5))) / A := by
          apply Nat.div_le_div_right
          omega
      _ = 2 * b ^ (L - K) * (E + κ + 5) := Nat.mul_div_cancel_left _ hApos
  have hNle : x + y * A + L + 2 ≤ A * A + L + 2 := by
    have h1 : y * A ≤ (A - 1) * A := Nat.mul_le_mul_right A (by omega)
    have h3 : (A - 1) * A = A * A - A := Nat.sub_one_mul A A
    have h4 : A ≤ A * A := Nat.le_mul_of_pos_left A hApos
    omega
  have hhalf1 : 2 * (q * (2 * b ^ (L - K) * (E + κ + 5))) ≤ b ^ L := by
    have h1 : 2 * (q * (2 * b ^ (L - K) * (E + κ + 5)))
        = (4 * q * (E + κ + 5)) * b ^ (L - K) := by ring
    have h2 : (4 * q * (E + κ + 5)) * b ^ (L - K) ≤ b ^ K * b ^ (L - K) :=
      Nat.mul_le_mul_right _ hparamA
    have h3 : b ^ K * b ^ (L - K) = b ^ (K + (L - K)) := (pow_add b K (L - K)).symm
    have h4 : K + (L - K) = L := Nat.add_sub_cancel' hKL
    rw [h1]
    rw [h3, h4] at h2
    exact h2
  have hhalf2 : 2 * (q * (A * A + L + 2)) < b ^ L := by
    have hA2 : A * A ≤ 2 ^ (2 * E) := by
      have h1 : A * A ≤ 2 ^ E * 2 ^ E := Nat.mul_le_mul hA2E hA2E
      have h2 : (2 : ℕ) ^ E * 2 ^ E = 2 ^ (2 * E) := by
        rw [← pow_add]; congr 1; ring
      omega
    have hsum : A * A + L + 2 ≤ 2 ^ (2 * E + κ + 2) := by
      have hex : (2 : ℕ) ^ (2 * E + κ + 2) = 2 ^ (2 * E) * 2 ^ κ * 4 := by
        rw [pow_add, pow_add]; norm_num
      have hac1 : (2 : ℕ) ^ (2 * E) ≤ 2 ^ (2 * E) * 2 ^ κ :=
        Nat.le_mul_of_pos_right _ (by positivity)
      have hac2 : (2 : ℕ) ^ κ ≤ 2 ^ (2 * E) * 2 ^ κ :=
        Nat.le_mul_of_pos_left _ (by positivity)
      omega
    have h2q : 2 * q ≤ 2 ^ (q + 1) := by
      have h1 : q < 2 ^ q := Nat.lt_two_pow_self
      have h2 : (2 : ℕ) ^ (q + 1) = 2 ^ q * 2 := pow_succ 2 q
      omega
    have hmul : 2 * (q * (A * A + L + 2)) ≤ 2 ^ (q + 1) * 2 ^ (2 * E + κ + 2) := by
      have h1 : 2 * (q * (A * A + L + 2)) = (2 * q) * (A * A + L + 2) := by ring
      rw [h1]
      exact Nat.mul_le_mul h2q hsum
    have hexp : (2 : ℕ) ^ (q + 1) * 2 ^ (2 * E + κ + 2) = 2 ^ (2 * E + κ + q + 3) := by
      rw [← pow_add]; congr 1; ring
    have hlt : (2 : ℕ) ^ (2 * E + κ + q + 3) * 2 ≤ 2 ^ L := by
      have h1 : (2 : ℕ) ^ (2 * E + κ + q + 3) * 2 = 2 ^ (2 * E + κ + q + 4) :=
        (pow_succ 2 _).symm
      rw [h1]
      apply Nat.pow_le_pow_right (by norm_num)
      omega
    have ht1 : (1 : ℕ) ≤ 2 ^ (2 * E + κ + q + 3) := Nat.one_le_two_pow
    have h2L : (2 : ℕ) ^ L ≤ b ^ L := Nat.pow_le_pow_left hb L
    omega
  have hqC : q * ((b ^ (L - K) * (2 * ∑ d ∈ Finset.Icc 1 S, (A / d + 1))) / A)
      ≤ q * (2 * b ^ (L - K) * (E + κ + 5)) := Nat.mul_le_mul_left q hCle
  have hqN : q * (x + y * A + L + 2) ≤ q * (A * A + L + 2) :=
    Nat.mul_le_mul_left q hNle
  have hdist : q * ((b ^ (L - K) * (2 * ∑ d ∈ Finset.Icc 1 S, (A / d + 1))) / A
        + (x + y * A + L + 2))
      = q * ((b ^ (L - K) * (2 * ∑ d ∈ Finset.Icc 1 S, (A / d + 1))) / A)
        + q * (x + y * A + L + 2) := by ring
  omega

/-- **Full-support (Erdős–Borwein) irrationality, unconditional.**  For every
base `b ≥ 2` the series `∑_{n≥1} 1/(b^n - 1)` is irrational — Erdős (1948),
through the certificate machine: bounded Bertrand/CRT first-block frame,
middle-window divisor-pair average with pigeonhole selection, and explicit
parameter closure. -/
theorem irrational_erdosSum_full_support (b : ℕ) (hb : 2 ≤ b) :
    Irrational (∑' k : ℕ, (1 : ℝ) / ((b : ℝ) ^ (k + 1) - 1)) :=
  irrational_erdosSum_full_support_of_weighted_block_certificates b hb
    (exists_weighted_block_certificates b hb)

end Erdos249257
