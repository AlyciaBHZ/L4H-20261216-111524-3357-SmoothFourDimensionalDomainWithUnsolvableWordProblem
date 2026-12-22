import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Homotopy.Equiv

noncomputable section
open scoped ContinuousMap
namespace Thick

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem connect {P Q : Set E} (hP : IsConnected P) (sub : P ⊆ Q)
    (r : E → E) (hr : ∀ x ∈ Q, r x ∈ P)
    (hs : ∀ x ∈ Q, segment ℝ (r x) x ⊆ Q) : IsConnected Q := by
  obtain ⟨a,ha⟩ := hP.nonempty
  refine ⟨⟨a,sub ha⟩,isPreconnected_of_forall a ?_⟩
  intro x hx
  refine ⟨P ∪ segment ℝ (r x) x, Set.union_subset sub (hs x hx),
    Or.inl ha, Or.inr (right_mem_segment ℝ _ _), ?_⟩
  exact hP.isPreconnected.union (r x) (hr x hx) (left_mem_segment ℝ _ _)
    (convex_segment (r x) x).isPreconnected

theorem straight {Q : Set E} (r : C(Q,Q))
    (hs : ∀ x : Q, segment ℝ (r x).val x.val ⊆ Q) :
    r.Homotopic (ContinuousMap.id Q) := by
  refine ⟨{ toFun := fun z => ⟨(1 - (z.1 : ℝ)) • (r z.2).val + (z.1 : ℝ) • z.2.val,
            hs z.2 ⟨_, _, sub_nonneg.mpr z.1.property.2, z.1.property.1,
              sub_add_cancel _ _, rfl⟩⟩
            continuous_toFun := by fun_prop
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · intro x
    apply Subtype.ext
    change (1 - (0 : ℝ)) • (r x).val + (0 : ℝ) • x.val = (r x).val
    simp
  · intro x
    apply Subtype.ext
    change (1 - (1 : ℝ)) • (r x).val + (1 : ℝ) • x.val = x.val
    simp

def equivalent {P Q : Set E} (sub : P ⊆ Q)
    (r : E → E) (hc : Continuous r) (hr : ∀ x ∈ Q, r x ∈ P)
    (hp : ∀ x ∈ P, segment ℝ (r x) x ⊆ P)
    (hq : ∀ x ∈ Q, segment ℝ (r x) x ⊆ Q) : P ≃ₕ Q where
  toFun := ⟨Set.inclusion sub, continuous_inclusion sub⟩
  invFun := ⟨fun x => ⟨r x,hr x x.property⟩, (hc.comp continuous_subtype_val).subtype_mk _⟩
  left_inv := straight _ (fun x => hp x x.property)
  right_inv := straight _ (fun x => hq x x.property)

end Thick
