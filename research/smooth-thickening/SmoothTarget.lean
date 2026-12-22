import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Computability.RE

def eval37237 {G : Type} [Group G] {k : ℕ} (s : Fin k → G)
    (w : List (Fin k × Bool)) : G :=
  (w.map fun i => if i.2 then s i.1 else (s i.1)⁻¹).prod

def bad37237 (G : Type) [Group G] : Prop :=
  ∃ (k : ℕ) (s : Fin k → G),
    (∀ g : G, ∃ w, eval37237 s w = g) ∧
    ¬ ComputablePred (fun w => eval37237 s w = 1)

open scoped ContDiff

abbrev E437237 := EuclideanSpace ℝ (Fin 4)

def wishpool_target_prop : Prop :=
  ∃ F : E437237 → ℝ, ContDiff ℝ ∞ F ∧
    (∀ x, F x = 0 → fderiv ℝ F x ≠ 0) ∧
    IsCompact {x | F x ≤ 0} ∧ IsConnected {x | F x ≤ 0} ∧
    ∃ x : {x // F x ≤ 0}, bad37237 (FundamentalGroup {x // F x ≤ 0} x)
