import SmoothTarget
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

namespace SmoothCore
open Filter Set
open scoped Topology ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : E → ℝ} {x : E}

theorem growing (h : fderiv ℝ g x ≠ 0) : ∃ v, 0 < fderiv ℝ g x v := by
  by_contra! hn
  apply h
  ext v
  have hv := hn (-v)
  rw [map_neg] at hv
  exact le_antisymm (hn v) (neg_nonpos.mp hv)

theorem dominates (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (fx : f x = 0) (gx : g x = 0)
    (le : ∀ y, 0 < g y → g y ≤ f y) (h : fderiv ℝ g x ≠ 0) :
    fderiv ℝ f x ≠ 0 := by
  obtain ⟨v,hv⟩ := growing h
  have G := (hg.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right
  have F := (hf.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right
  simp only [gx,fx,sub_zero,smul_eq_mul] at G F
  have hl : fderiv ℝ g x v ≤ fderiv ℝ f x v := by
    apply le_of_tendsto_of_tendsto G F
    filter_upwards [self_mem_nhdsWithin, G.eventually (lt_mem_nhds hv)] with t ht hgt
    have ip : 0 < t⁻¹ := inv_pos.mpr (show 0 < t from ht)
    exact mul_le_mul_of_nonneg_left (le _ (pos_of_mul_pos_right hgt ip.le)) ip.le
  intro zero
  rw [zero] at hl
  exact hv.not_ge hl

end SmoothCore
#print axioms SmoothCore.dominates
