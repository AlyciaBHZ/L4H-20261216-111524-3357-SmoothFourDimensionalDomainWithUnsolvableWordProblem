import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.EMetricSpace.Paracompact

open scoped Topology

/-- A continuous selector for the convex constraints active at a fixed threshold. -/
theorem smoothSelector587 {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Finite ι] (f : ι → E → ℝ) (K : ι → Set E) (ε : ℝ)
    (hf : ∀ i, Continuous (f i)) (hK : ∀ i, Convex ℝ (K i))
    (h : ∀ x : E, ∃ y : E, ∀ i, f i x ≤ ε → y ∈ K i) :
    ∃ r : E → E, Continuous r ∧ ∀ x i, f i x ≤ ε → r x ∈ K i := by
  let t (x : E) : Set E := {y | ∀ i, f i x ≤ ε → y ∈ K i}
  have ht (x : E) : Convex ℝ (t x) := by
    intro y hy z hz a b ha hb hab i hi
    exact hK i (hy i hi) (hz i hi) ha hb hab
  have localChoice (x : E) : ∃ y : E, ∀ᶠ z in 𝓝 x, y ∈ t z := by
    obtain ⟨y, hy⟩ := h x
    refine ⟨y, ?_⟩
    change ∀ᶠ z in 𝓝 x, ∀ i, f i z ≤ ε → y ∈ K i
    apply Filter.eventually_all.mpr
    intro i
    by_cases hmem : y ∈ K i
    · exact Filter.Eventually.of_forall fun _ _ => hmem
    have hi : ε < f i x := lt_of_not_ge fun hle => hmem (hy i hle)
    exact ((hf i).continuousAt.eventually (lt_mem_nhds hi)).mono
      fun _ hlt hle => (not_lt_of_ge hle hlt).elim
  obtain ⟨r, hr⟩ := exists_continuous_forall_mem_convex_of_local_const ht localChoice
  exact ⟨r, r.continuous, hr⟩
