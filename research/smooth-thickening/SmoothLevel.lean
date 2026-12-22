import SmoothGate
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith

noncomputable section
open scoped ContDiff
namespace Thick
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

def score (f : ι → E → ℝ) (ε : ℝ) (x : E) := ∑ i, gate (ε - f i x)

theorem score_smooth {f : ι → E → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i)) (ε : ℝ) :
    ContDiff ℝ ∞ (score f ε) := by
  unfold score
  exact ContDiff.sum fun i _ => smooth.comp (contDiff_const.sub (hf i))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem active {f : ι → E → ℝ} {ε : ℝ} {x : E} (h : 0 < score f ε x) :
    ∃ i, f i x < ε := by
  by_contra! hn
  apply h.ne'
  exact Finset.sum_eq_zero fun i _ => vanishes (sub_nonpos.mpr (hn i))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem below {f : ι → E → ℝ} {ε : ℝ} {x : E} (i : ι) (h : f i x = 0) :
    gate ε ≤ score f ε x := by
  have he : gate (ε - f i x) ≤ score f ε x :=
    Finset.single_le_sum (f := fun j => gate (ε - f j x))
      (fun j _ => nonneg _) (Finset.mem_univ i)
  simpa [h] using he

theorem regular {f : ι → E → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hn : ∀ i x, 0 ≤ f i x)
    (hd : ∀ i x y, 0 < f i x → f i y = 0 → fderiv ℝ (f i) x (y - x) < 0)
    {ε c : ℝ} (hc : 0 < c) (hε : c < gate ε)
    {x y : E} (hy : ∀ i, f i x ≤ ε → f i y = 0)
    (hx : c - score f ε x = 0) :
    fderiv ℝ (fun z => c - score f ε z) x ≠ 0 := by
  have he : c = score f ε x := sub_eq_zero.mp hx
  obtain ⟨j,hj⟩ := active (he ▸ hc : 0 < score f ε x)
  let D := fun i => deriv gate (ε - f i x) • (-fderiv ℝ (f i) x)
  have hD : HasFDerivAt (score f ε) (∑ i, D i) x := by
    apply HasFDerivAt.fun_sum
    intro i _
    exact ((smooth.differentiable (by simp) (ε - f i x)).hasDerivAt).comp_hasFDerivAt x
      (((hf i).differentiable (by simp) x).hasFDerivAt.const_sub ε)
  have hp (i : ι) (hi : f i x < ε) : 0 < D i (y - x) := by
    have hi' : 0 < f i x := (hn i x).lt_of_ne fun hz =>
      hε.not_ge ((below (ε := ε) i hz.symm).trans he.ge)
    change 0 < deriv gate (ε - f i x) * (-fderiv ℝ (f i) x (y - x))
    exact mul_pos (slope_pos (sub_pos.mpr hi)) (neg_pos.mpr (hd i x y hi' (hy i hi.le)))
  have hs : 0 < (∑ i, D i) (y - x) := by
    rw [sum_apply]
    apply Finset.sum_pos' _ ⟨j,Finset.mem_univ j,hp j hj⟩
    intro i _
    rcases lt_or_ge (f i x) ε with h | h
    · exact (hp i h).le
    · simp [D, slope_zero (sub_nonpos.mpr h)]
  rw [(hD.const_sub c).fderiv, neg_ne_zero]
  intro h
  rw [h] at hs
  exact lt_irrefl (0 : ℝ) hs

end Thick
