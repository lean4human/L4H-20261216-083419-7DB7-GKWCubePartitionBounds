import CoverageTotal
import SubsetBound

namespace CubePartitions

open Set Finset Filter Topology
open scoped Classical BigOperators

noncomputable def mainTerm (d : ℕ) : ℝ := gkwN d*(Real.log d-1+gkwGamma)

theorem log_subset_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop, 0 < gkwF 2 d {0,1,2} →
      Real.log (gkwF 2 d {0,1,2}) ≤ mainTerm d+C*gkwN d*(d:ℝ)^(-(1/3:ℝ)) := by
  obtain ⟨C,hC,h⟩ := vertex_subset_bound
  refine ⟨C,hC,?_⟩
  filter_upwards [h,Filter.eventually_ge_atTop (1:ℕ)] with d h hd pos
  have eq : (((Set.univ : Set (Vertex d))).ncard:ℝ)/2 = gkwN d := by
    rw [SquareCount.total_of_balanced (full_parity (by omega : 0 < d)),Nat.cast_mul]
    push_cast
    unfold gkwN
    ring
  have bound := h (Set.univ : Set (Vertex d))
  rw [eq] at bound
  exact (Real.log_le_iff_le_exp pos).mpr bound

theorem log_full_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop, 0 < gkwF 2 d Set.univ →
      Real.log (gkwF 2 d Set.univ) ≤ mainTerm d+C*gkwN d*(d:ℝ)^(-(1/4:ℝ)) := by
  obtain ⟨C,hC,h⟩ := large_bound_from_subset vertex_subset_bound
  let B := 2*Real.exp (1-gkwGamma)
  refine ⟨C+B,by unfold B; positivity,?_⟩
  filter_upwards [h,Filter.eventually_ge_atTop (1:ℕ)] with d h hd pos
  let N : ℕ := 2^(d-1)
  let x := B*(d:ℝ)^(-(1/4:ℝ))
  let c := Real.exp (mainTerm d+C*gkwN d*(d:ℝ)^(-(1/3:ℝ)))
  have dx : 0 ≤ x := by unfold x B; positivity
  have hc : 0 < c := Real.exp_pos _
  have binom : ∑ T ∈ Finset.range (N+1), (N.choose T:ℝ)*x^T = (1+x)^N := by
    rw [add_comm 1 x,add_pow]
    apply Finset.sum_congr rfl
    intro T _
    rw [one_pow,mul_one,mul_comm]
  rw [coverage_total (by omega : 0 < d)]
  have bound : (∑ T ∈ Finset.range (N+1), gkwFT d T) ≤ c*(1+x)^N := by
    rw [← binom,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro T hT
    exact (h T (by have := Finset.mem_range.mp hT; dsimp [N] at this; omega)).trans_eq (mul_assoc _ _ _)
  have sp : 0 < (∑ T ∈ Finset.range (N+1), gkwFT d T) := by
    rw [← coverage_total (by omega : 0 < d)]
    exact pos
  have lg := Real.log_le_log sp bound
  have px : 0 < 1+x := by positivity
  rw [Real.log_mul hc.ne' (pow_pos px N).ne',Real.log_pow,Real.log_exp] at lg
  have err := mul_le_mul_of_nonneg_left
    (show Real.log (1+x) ≤ x by linarith [Real.log_le_sub_one_of_pos px]) (Nat.cast_nonneg (α := ℝ) N)
  have one : (1:ℝ) ≤ d := by exact_mod_cast hd
  have scales := Real.rpow_le_rpow_of_exponent_le one (by norm_num : -(1/3:ℝ) ≤ -(1/4:ℝ))
  have scale := mul_le_mul_of_nonneg_left scales (mul_nonneg hC.le (show 0 ≤ gkwN d by unfold gkwN; positivity))
  have same : (N:ℝ) = gkwN d := by unfold N gkwN; push_cast; rfl
  rw [same] at err lg
  unfold x at err lg
  exact lg.trans (by nlinarith only [err,scale])

end CubePartitions
