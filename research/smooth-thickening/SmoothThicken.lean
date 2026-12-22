import SmoothLevel
import SmoothSegments
import SmoothMargin
import SmoothSelector
import SmoothTransfer

open scoped ContDiff
namespace Thick

theorem thicken {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : ι → E437237 → ℝ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hn : ∀ i x, 0 ≤ f i x)
    (hv : ∀ i, Convex ℝ {x | f i x = 0})
    (hd : ∀ i x y, 0 < f i x → f i y = 0 → fderiv ℝ (f i) x (y - x) < 0)
    (hm : ∀ i x y, f i y = 0 → ∀ z ∈ segment ℝ y x, f i z ≤ f i x)
    (δ : ℝ) (hδ : 0 < δ) (hk : ∀ i, IsCompact {x | f i x ≤ δ})
    (hc : IsConnected {x | ∃ i, f i x = 0})
    (hb : ∃ x : {x // ∃ i, f i x = 0},
      bad37237 (FundamentalGroup {x // ∃ i, f i x = 0} x)) :
    wishpool_target_prop := by
  have hf' : ∀ i, Continuous (f i) := fun i => (hf i).continuous
  obtain ⟨ε,hε,he,hgood⟩ := smoothMargin587 f hf' hn δ hδ hk
  obtain ⟨r,cr,hr⟩ := smoothSelector587 f (fun i => {x | f i x = 0}) ε hf' hv hgood
  let c := gate ε / 2
  have cp : 0 < c := half_pos (positive hε)
  have cl : c < gate ε := half_lt_self (positive hε)
  let P := {x | ∃ i, f i x = 0}
  let Q := {x | c - score f ε x ≤ 0}
  have sub : P ⊆ Q := by
    rintro x ⟨i,hi⟩
    exact sub_nonpos.mpr (cl.le.trans (below i hi))
  have act : ∀ x ∈ Q, ∃ i, f i x < ε := fun _ hx =>
    active (cp.trans_le (sub_nonpos.mp hx))
  have rp : ∀ x ∈ Q, r x ∈ P := by
    intro x hx
    obtain ⟨i,hi⟩ := act x hx
    exact ⟨i, hr x i hi.le⟩
  have sp : ∀ x ∈ P, segment ℝ (r x) x ⊆ P := by
    rintro x ⟨i,hi⟩ z hz
    exact ⟨i,(hv i).segment_subset (hr x i (hi.le.trans hε.le)) hi hz⟩
  have sq : ∀ x ∈ Q, segment ℝ (r x) x ⊆ Q := by
    intro x hx z hz
    change c - score f ε z ≤ 0
    change c - score f ε x ≤ 0 at hx
    refine sub_nonpos.mpr ((sub_nonpos.mp hx).trans ?_)
    unfold score
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : f i x ≤ ε
    · exact mono (sub_le_sub_left (hm i x (r x) (hr x i hi) z hz) ε)
    · rw [vanishes (sub_nonpos.mpr (lt_of_not_ge hi).le)]
      exact nonneg _
  have cq : IsCompact Q := by
    have cv : IsCompact (⋃ i, {x | f i x ≤ δ}) := isCompact_iUnion hk
    refine cv.of_isClosed_subset
      (isClosed_le (continuous_const.sub (score_smooth hf ε).continuous) continuous_const) ?_
    intro x hx
    obtain ⟨i,hi⟩ := act x hx
    exact Set.mem_iUnion.mpr ⟨i,hi.le.trans he⟩
  refine ⟨fun x => c - score f ε x, contDiff_const.sub (score_smooth hf ε), ?_, cq,
    connect hc sub r rp sq, bad37237.homotopyEquiv (equivalent sub r cr rp sp sq) hb⟩
  intro x hx
  exact regular hf hn hd cp cl (y := r x) (hr x) hx

end Thick
#print axioms Thick.thicken
