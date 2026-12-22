import SmoothGate
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith

open scoped ContDiff
noncomputable section
namespace Thick

variable {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype J]
    (L : J → E →L[ℝ] ℝ) (b : J → ℝ)

def penalty (x : E) := ∑ j, gate (L j x - b j)

theorem penalty_nonneg (x : E) : 0 ≤ penalty L b x :=
  Finset.sum_nonneg (fun _ _ => nonneg _)

theorem penalty_smooth : ContDiff ℝ ∞ (penalty L b) := by
  unfold penalty
  exact ContDiff.sum fun j _ => smooth.comp ((L j).contDiff.sub contDiff_const)

theorem term_le (x : E) (j : J) : gate (L j x - b j) ≤ penalty L b x :=
  Finset.single_le_sum (f := fun k => gate (L k x - b k))
    (fun _ _ => nonneg _) (Finset.mem_univ j)

theorem penalty_zero (x : E) : penalty L b x = 0 ↔ ∀ j, L j x ≤ b j := by
  constructor
  · intro h j
    by_contra! hj
    exact (positive (sub_pos.mpr hj)).not_ge ((term_le L b x j).trans h.le)
  · intro h
    exact Finset.sum_eq_zero fun j _ => vanishes (sub_nonpos.mpr (h j))

theorem penalty_segment (x y : E) (hy : penalty L b y = 0)
    (z : E) (hz : z ∈ segment ℝ y x) : penalty L b z ≤ penalty L b x := by
  obtain ⟨s,t,hs,ht,hst,rfl⟩ := hz
  apply Finset.sum_le_sum
  intro j _
  have h := (penalty_zero L b y).mp hy j
  simp only [map_add, map_smul, smul_eq_mul]
  rcases le_total (L j x) (b j) with h₁ | h₁
  · rw [vanishes (sub_nonpos.mpr h₁)]
    apply le_of_eq
    apply vanishes
    nlinarith [mul_le_mul_of_nonneg_left h hs, mul_le_mul_of_nonneg_left h₁ ht,
      congrArg (fun u : ℝ => u * b j) hst]
  · apply mono
    nlinarith [mul_le_mul_of_nonneg_left (h.trans h₁) hs,
      congrArg (fun u : ℝ => u * L j x) hst]

theorem penalty_convex : Convex ℝ {x | penalty L b x = 0} := by
  intro x hx y hy s t hs ht hst
  exact le_antisymm ((penalty_segment L b y x hx _ ⟨s,t,hs,ht,hst,rfl⟩).trans
    (le_of_eq hy)) (penalty_nonneg L b _)

theorem penalty_decrease (x y : E) (hx : 0 < penalty L b x) (hy : penalty L b y = 0) :
    fderiv ℝ (penalty L b) x (y - x) < 0 := by
  let D := fun j => deriv gate (L j x - b j) • L j
  have hD : HasFDerivAt (penalty L b) (∑ j, D j) x := by
    apply HasFDerivAt.fun_sum
    intro j _
    exact ((smooth.differentiable (by simp) (L j x - b j)).hasDerivAt).comp_hasFDerivAt x
      ((L j).hasFDerivAt.sub_const (b j))
  have h : ∃ j, b j < L j x := by
    by_contra! he
    exact hx.ne' ((penalty_zero L b x).mpr he)
  have neg (j : J) (hj : b j < L j x) : D j (y - x) < 0 := by
    change deriv gate (L j x - b j) * L j (y - x) < 0
    rw [map_sub]
    exact mul_neg_of_pos_of_neg (slope_pos (sub_pos.mpr hj))
      (sub_neg.mpr (((penalty_zero L b y).mp hy j).trans_lt hj))
  obtain ⟨j,hj⟩ := h
  rw [hD.fderiv, sum_apply]
  apply Finset.sum_neg' _ ⟨j,Finset.mem_univ j,neg j hj⟩
  intro k _
  rcases lt_or_ge (b k) (L k x) with h | h
  · exact (neg k h).le
  · simp [D, slope_zero (sub_nonpos.mpr h)]

end Thick
