import Target
import Erdos249257.IntegerBaseLambert

/-
Copyright (c) 2026 Will Cook. All rights reserved.
Authors: Will Cook
SPDX-License-Identifier: Apache-2.0
Adapted from the integer-base theorem at lines 96–107 of FormalConjecturesAdapter.lean
to state the frozen proposition directly.
The original Apache-2.0 license accompanies these sources.
https://github.com/wcook04/plectis-erdos-lean/blob/c4eab2571b4692ee9c08d3ec138176f7fbfa09a9/verification/FCMergedIntegerAdapters/research/adapters/FormalConjecturesAdapter.lean
-/

theorem wishpool_solution : wishpool_target_prop := by
  intro t ht
  obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = t := ⟨t.toNat, Int.toNat_of_nonneg (by omega)⟩
  have hb2 : 2 ≤ b := by omega
  have hcast : ((b : ℕ) : ℝ) = (t : ℝ) := by rw [← hb]; push_cast; ring
  have hpnat := tsum_pnat_eq_tsum_succ
    (f := fun n : ℕ => (1 : ℝ) / ((b : ℝ) ^ n - 1))
  have hres : Irrational (∑' n : ℕ+, (1 : ℝ) / ((b : ℝ) ^ (n : ℕ) - 1)) := by
    rw [hpnat]; exact Erdos249257.irrational_erdosSum_full_support b hb2
  rw [hcast] at hres
  exact hres
