import Mathlib

open Filter Topology
open scoped Classical

abbrev GKWPoint (q d : ℕ) := Fin d → Fin q

def gkwCube {q d : ℕ} (B : Set (GKWPoint q d)) (r : ℕ) : Prop :=
  ∃ (S : Finset (Fin d)) (a : GKWPoint q d),
    S.card = r ∧ B = {x | ∀ i, i ∉ S → x i = a i}

def gkwPartitions (q d : ℕ) (D : Set ℕ) (A : Set (GKWPoint q d)) :=
  {P : Set (Set (GKWPoint q d)) |
    (∀ B ∈ P, ∃ r ∈ D, gkwCube B r) ∧
    P.Pairwise Disjoint ∧ ⋃₀ P = A}

noncomputable def gkwF (q d : ℕ) (D : Set ℕ) : ℝ :=
  (gkwPartitions q d D Set.univ).ncard

noncomputable def gkwN (d : ℕ) : ℝ := (2 : ℝ)^(d-1)
noncomputable def gkwP : ℝ := Real.sqrt 3 - 1
noncomputable def gkwAlpha : ℝ := (1 - gkwP) / 2
noncomputable def gkwGamma : ℝ := -Real.log gkwP - gkwAlpha

def wishpool_target_prop : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
    let a := gkwN d * (Real.log d - 1 + gkwGamma)
    let b := C * gkwN d * (d : ℝ)^(-(1/3:ℝ))
    let R := Real.log (gkwF 2 d {1,2})
    let Z := Real.log (gkwF 2 d {0,1,2})
    let F := Real.log (gkwF 2 d Set.univ)
    a - b * (Real.log d)^(4/3:ℝ) ≤ R ∧ R ≤ Z ∧ Z ≤ F ∧
      F ≤ a + C * gkwN d * (d : ℝ)^(-(1/4:ℝ)) ∧ Z ≤ a + b
