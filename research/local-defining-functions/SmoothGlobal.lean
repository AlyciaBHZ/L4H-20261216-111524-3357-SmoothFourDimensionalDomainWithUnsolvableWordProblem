import SmoothPatch
namespace SmoothCore
open Set
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem globalize {K : Set E} (hk : IsCompact K) (h : LocalDef K) :
    ∃ F : E → ℝ, ContDiff ℝ ∞ F ∧ (∀ x, F x = 0 → fderiv ℝ F x ≠ 0) ∧
      {x | F x ≤ 0} = K ∧ {x | F x = 0} = frontier K := by
  classical
  have hc := hk.isClosed
  choose f V op mem smooth sign reg using patch hc h
  have cover : frontier K ⊆ ⋃ i, V i :=
    fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem ⟨x,hx⟩⟩
  obtain ⟨s,hs⟩ := (hk.of_isClosed_subset isClosed_frontier hc.frontier_subset).elim_finite_subcover V op cover
  obtain ⟨u,hu,cu,ru⟩ := hc.isOpen_compl.exists_contDiff_support_eq (n := ⊤)
  obtain ⟨v,hv,cv,rv⟩ := (show IsOpen (interior K) from isOpen_interior).exists_contDiff_support_eq (n := ⊤)
  have up : ∀ x, u x ≠ 0 ↔ x ∉ K := by
    intro x
    change x ∈ Function.support u ↔ x ∈ Kᶜ
    rw [hu]
  have vp : ∀ x, v x ≠ 0 ↔ x ∈ interior K := by
    intro x
    change x ∈ Function.support v ↔ x ∈ interior K
    rw [hv]
  let F := fun x => (∑ i ∈ s, f i x) + u x - v x
  have c : ContDiff ℝ ∞ F :=
    ((ContDiff.sum (s := s) (f := f) fun i _ => smooth i).add cu).sub cv
  have inside : ∀ x ∈ K, (∑ i ∈ s, f i x) + u x ≤ 0 := by
    intro x hx
    have ux : u x = 0 := Classical.byContradiction fun e => (up x).mp e hx
    rw [ux,add_zero]
    exact Finset.sum_nonpos fun i _ => (sign i).1 x hx
  have outside : ∀ x ∉ K, v x = 0 ∧ 0 < u x := by
    intro x hx
    exact ⟨Classical.byContradiction fun e => hx (interior_subset ((vp x).mp e)),
      lt_of_le_of_ne (ru (mem_range_self x)).1 ((up x).mpr hx).symm⟩
  have sub : ∀ x, F x ≤ 0 ↔ x ∈ K := by
    intro x
    constructor
    · intro fx
      by_contra hx
      have sn : 0 ≤ ∑ i ∈ s, f i x :=
        Finset.sum_nonneg fun i _ => (sign i).2.1 x hx
      exact (not_lt_of_ge fx) (sub_pos.mpr (by
        rw [(outside x hx).1]
        exact add_pos_of_nonneg_of_pos sn (outside x hx).2))
    · intro hx
      exact sub_nonpos.mpr ((inside x hx).trans (rv (mem_range_self x)).1)
  have zero : ∀ x, F x = 0 ↔ x ∈ frontier K := by
    intro x
    constructor
    · intro fx
      have kx := (sub x).mp fx.le
      refine ⟨subset_closure kx,fun ix => ?_⟩
      have ve : v x ≤ 0 := (sub_eq_zero.mp fx) ▸ inside x kx
      exact (vp x).mpr ix (le_antisymm ve (rv (mem_range_self x)).1)
    · intro hx
      have ux : u x = 0 := Classical.byContradiction fun e => (up x).mp e (hc.frontier_subset hx)
      have vx : v x = 0 := Classical.byContradiction fun e => hx.2 ((vp x).mp e)
      have sum : (∑ i ∈ s, f i x) = 0 :=
        Finset.sum_eq_zero fun i _ => (sign i).2.2 x hx
      simp [F,sum,ux,vx]
  refine ⟨F,c,?_,Set.ext sub,Set.ext zero⟩
  intro x fx
  have bx := (zero x).mp fx
  obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (hs bx)
  apply dominates (c.differentiable (by simp) x) ((smooth i).differentiable (by simp) x)
    fx ((sign i).2.2 x bx) _ (reg i x ⟨hxi,bx⟩)
  intro y hy
  have ky : y ∉ K := fun e => hy.not_ge ((sign i).1 y e)
  unfold F
  rw [(outside y ky).1,sub_zero]
  exact (Finset.single_le_sum (f := fun j => f j y)
    (fun j _ => (sign j).2.1 y ky) hi).trans (le_add_of_nonneg_right (outside y ky).2.le)

end SmoothCore
#print axioms SmoothCore.globalize
