import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic

open scoped ContDiff
noncomputable section
namespace Thick

def gate (x : ℝ) : ℝ := x * expNegInvGlue x

theorem smooth : ContDiff ℝ ∞ gate := contDiff_id.mul expNegInvGlue.contDiff

theorem vanishes {x : ℝ} (hx : x ≤ 0) : gate x = 0 := by
  rw [gate, expNegInvGlue.zero_of_nonpos hx, mul_zero]

theorem positive {x : ℝ} (hx : 0 < x) : 0 < gate x :=
  mul_pos hx (expNegInvGlue.pos_of_pos hx)

theorem nonneg (x : ℝ) : 0 ≤ gate x := by
  rcases le_or_gt x 0 with h | h
  · exact (vanishes h).ge
  · exact (positive h).le

theorem mono : Monotone gate := by
  intro x y h
  rcases le_or_gt x 0 with hx | hx
  · rw [vanishes hx]
    exact nonneg y
  · exact mul_le_mul h (expNegInvGlue.monotone h) (expNegInvGlue.nonneg x)
      (hx.le.trans h)

theorem slope_pos {x : ℝ} (hx : 0 < x) : 0 < deriv gate x := by
  have hg : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff
  have hd := hg.differentiable (by simp) x
  have he : HasDerivAt gate (1 * expNegInvGlue x + x * deriv expNegInvGlue x) x :=
    (hasDerivAt_id' x).mul hd.hasDerivAt
  rw [he.deriv, one_mul]
  exact add_pos_of_pos_of_nonneg (expNegInvGlue.pos_of_pos hx)
    (mul_nonneg hx.le expNegInvGlue.monotone.deriv_nonneg)

theorem slope_zero {x : ℝ} (hx : x ≤ 0) : deriv gate x = 0 :=
  IsLocalMin.deriv_eq_zero (f := gate) (a := x)
    (Filter.Eventually.of_forall fun y => (vanishes hx).le.trans (nonneg y))

end Thick
