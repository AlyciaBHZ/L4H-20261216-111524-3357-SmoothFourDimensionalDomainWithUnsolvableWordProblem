import SmoothAffine
import SmoothThicken

namespace Thick

-- The enlarged inequalities can be bounded by adding redundant box constraints.
theorem polytopes {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J]
    (L : ι → J → E437237 →L[ℝ] ℝ) (b : ι → J → ℝ)
    (hk : ∀ i, IsCompact {x | ∀ j, L i j x ≤ b i j + 1})
    (hc : IsConnected {x | ∃ i, ∀ j, L i j x ≤ b i j})
    (hb : ∃ x : {x // ∃ i, ∀ j, L i j x ≤ b i j},
      bad37237 (FundamentalGroup {x // ∃ i, ∀ j, L i j x ≤ b i j} x)) :
    wishpool_target_prop := by
  let f := fun i => penalty (L i) (b i)
  have eq : {x | ∃ i, f i x = 0} = {x | ∃ i, ∀ j, L i j x ≤ b i j} := by
    ext x
    simp only [Set.mem_ofPred_eq, f, penalty_zero]
  have hk' : ∀ i, IsCompact {x | f i x ≤ gate 1 / 2} := by
    intro i
    refine (hk i).of_isClosed_subset
      (isClosed_le (penalty_smooth (L i) (b i)).continuous continuous_const) ?_
    intro x hx j
    by_contra! h
    have hi : gate 1 ≤ gate (L i j x - b i j) := mono (by linarith)
    exact (half_lt_self (positive (show (0 : ℝ) < 1 by norm_num))).not_ge
      (hi.trans ((term_le (L i) (b i) x j).trans hx))
  refine thicken f (fun i => penalty_smooth (L i) (b i))
    (fun i => penalty_nonneg (L i) (b i)) (fun i => penalty_convex (L i) (b i))
    (fun i => penalty_decrease (L i) (b i)) (fun i => penalty_segment (L i) (b i))
    (gate 1 / 2) (half_pos (positive one_pos)) hk' (eq.symm ▸ hc) ?_
  change ∃ x : {x | ∃ i, f i x = 0}, bad37237 (FundamentalGroup {x | ∃ i, f i x = 0} x)
  rw [eq]
  exact hb

end Thick

#print axioms Thick.polytopes
