import Target
import FullUpper
import CompleteLower

open Filter Topology
open scoped Classical

theorem wishpool_solution : wishpool_target_prop := by
  obtain ⟨L,hL,low⟩ := CubeLower.from_few_singletons
  obtain ⟨U,hU,upZ⟩ := CubePartitions.log_subset_upper
  obtain ⟨V,hV,upF⟩ := CubePartitions.log_full_upper
  let C := L+U+V
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [low,upZ,upF,Filter.eventually_ge_atTop (1:ℕ)] with d lo uz uf hd
  have sub1 : ({1,2} : Set ℕ) ⊆ {0,1,2} := by
    intro x hx
    exact Set.mem_insert_of_mem _ hx
  have first := CubePartitions.f_partition_mono (d := d) sub1
  have second := CubePartitions.f_partition_mono (d := d)
    (Set.subset_univ ({0,1,2}:Set ℕ))
  have zp := lo.1.trans_le first
  have fp := zp.trans_le second
  have hh := uz zp
  have n0 : 0 ≤ gkwN d := by unfold gkwN; positivity
  have ff := uf fp
  have lowLoss : L*gkwN d*(d:ℝ)^(-(1/3:ℝ))*(Real.log d)^(4/3:ℝ) ≤
      C*gkwN d*(d:ℝ)^(-(1/3:ℝ))*(Real.log d)^(4/3:ℝ) := by
    have ld : 0 ≤ Real.log (d:ℝ) := Real.log_nonneg (by exact_mod_cast hd)
    have le : L ≤ C := by dsimp [C]; linarith
    gcongr
  have aZ : U*gkwN d*(d:ℝ)^(-(1/3:ℝ)) ≤ C*gkwN d*(d:ℝ)^(-(1/3:ℝ)) := by
    have le : U ≤ C := by dsimp [C]; linarith
    gcongr
  have aF : V*gkwN d*(d:ℝ)^(-(1/4:ℝ)) ≤ C*gkwN d*(d:ℝ)^(-(1/4:ℝ)) := by
    have le : V ≤ C := by dsimp [C]; linarith
    gcongr
  refine ⟨?_,Real.log_le_log lo.1 first,Real.log_le_log zp second,?_,?_⟩
  · linarith only [lo.2,lowLoss]
  · unfold CubePartitions.mainTerm at ff
    linarith only [ff,aF]
  · unfold CubePartitions.mainTerm at hh
    linarith only [hh,aZ]
