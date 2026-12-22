import SmoothTarget
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

namespace bad37237

theorem map_eval {G H : Type} [Group G] [Group H] (e : G ≃* H)
    {k : ℕ} (s : Fin k → G) (w : List (Fin k × Bool)) :
    eval37237 (e ∘ s) w = e (eval37237 s w) := by
  simp only [eval37237, map_list_prod, List.map_map, Function.comp_def, apply_ite e, map_inv]

/-- Transport the generating list without changing the language of trivial words. -/
theorem mulEquiv {G H : Type} [Group G] [Group H] (e : G ≃* H)
    (hG : bad37237 G) : bad37237 H := by
  obtain ⟨k, s, hs, hn⟩ := hG
  refine ⟨k, e ∘ s, ?_, ?_⟩
  · intro y
    obtain ⟨w, hw⟩ := hs (e.symm y)
    exact ⟨w, by rw [map_eval, hw, e.apply_symm_apply]⟩
  · have heq : (fun w => eval37237 (e ∘ s) w = 1) = (fun w => eval37237 s w = 1) := by
      funext w
      apply propext
      rw [map_eval]
      exact map_eq_one_iff e e.injective
    rw [heq]
    exact hn

/-- The image basepoint inherits the original fundamental group's word problem. -/
theorem atImage {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (h : ContinuousMap.HomotopyEquiv X Y) (x : X)
    (hx : bad37237 (FundamentalGroup X x)) :
    bad37237 (FundamentalGroup Y (h x)) := by
  let e := FundamentalGroupoidFunctor.equivOfHomotopyEquiv h
  exact mulEquiv (e.fullyFaithfulFunctor.mulEquivEnd (FundamentalGroupoid.mk x)) hx

theorem homotopyEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (h : ContinuousMap.HomotopyEquiv X Y)
    (hx : ∃ x : X, bad37237 (FundamentalGroup X x)) :
    ∃ y : Y, bad37237 (FundamentalGroup Y y) := by
  obtain ⟨x, hb⟩ := hx
  exact ⟨h x, atImage h x hb⟩

#print axioms mulEquiv
#print axioms homotopyEquiv

end bad37237
