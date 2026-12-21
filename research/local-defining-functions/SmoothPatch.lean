import SmoothSlope
namespace SmoothCore
open Set Filter
open scoped Topology ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def SignOn (K : Set E) (g : E → ℝ) : Prop :=
  (∀ y ∈ K, g y ≤ 0) ∧ (∀ y ∉ K, 0 ≤ g y) ∧ (∀ y ∈ frontier K, g y = 0)

def LocalDef (K : Set E) : Prop :=
  ∀ x ∈ frontier K, ∃ (U : Set E) (g : E → ℝ), IsOpen U ∧ x ∈ U ∧
    ContDiffOn ℝ ∞ g U ∧ (∀ y ∈ U, g y ≤ 0 ↔ y ∈ K) ∧
    ∀ y ∈ U ∩ frontier K, fderiv ℝ g y ≠ 0

theorem patch {K : Set E} (hk : IsClosed K) (h : LocalDef K) (x : frontier K) :
    ∃ (f : E → ℝ) (V : Set E), IsOpen V ∧ x.val ∈ V ∧ ContDiff ℝ ∞ f ∧
      SignOn K f ∧ ∀ y ∈ V ∩ frontier K, fderiv ℝ f y ≠ 0 := by
  obtain ⟨U,g,hu,hx,hg,sg,rg⟩ := h x x.property
  obtain ⟨b,hb,_,cb,rb,bx⟩ := exists_contDiff_tsupport_subset (n := ⊤) (hu.mem_nhds hx)
  have inside : ∀ y, b y ≠ 0 → y ∈ U :=
    fun _ hy => hb (subset_closure (show _ ∈ Function.support b from hy))
  have bn : ∀ y, 0 ≤ b y := fun y => (rb (mem_range_self y)).1
  have zero : ∀ y ∈ U ∩ frontier K, g y = 0 := by
    intro y hy
    have gy := hg.continuousOn.continuousAt (hu.mem_nhds hy.1)
    refine le_antisymm ((sg y hy.1).mpr (hk.frontier_subset hy.2)) ?_
    by_contra! lt
    apply hy.2.2
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hu.mem_nhds hy.1,gy.eventually (gt_mem_nhds lt)] with z uz gz
    exact (sg z uz).mp (le_of_lt gz)
  refine ⟨b * g,{y | 0 < b y},isOpen_lt continuous_const cb.continuous,by
    show 0 < b x
    rw [bx]
    exact zero_lt_one,?_,⟨?_,?_,?_⟩,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ U
    · exact cb.contDiffAt.mul (hg.contDiffAt (hu.mem_nhds hy))
    · have ny : y ∉ closure (Function.support b) := fun e => hy (hb e)
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds ny] with z hz
      have bz : b z = 0 := by
        by_contra e
        exact hz (subset_closure e)
      simp [bz]
  · intro y hy
    by_cases e : b y = 0
    · simp [e]
    exact mul_nonpos_of_nonneg_of_nonpos (bn y) ((sg y (inside y e)).mpr hy)
  · intro y hy
    by_cases e : b y = 0
    · simp [e]
    exact mul_nonneg (bn y) (le_of_not_ge fun m => hy ((sg y (inside y e)).mp m))
  · intro y hy
    by_cases e : b y = 0
    · simp [e]
    simp [zero y ⟨inside y e,hy⟩]
  · intro y hy
    have byp : 0 < b y := hy.1
    have yum := inside y byp.ne'
    rw [fderiv_mul (cb.differentiable (by simp) y)
      ((hg.contDiffAt (hu.mem_nhds yum)).differentiableAt (by simp)),
      zero y ⟨yum,hy.2⟩,zero_smul,add_zero]
    exact smul_ne_zero byp.ne' (rg y ⟨yum,hy.2⟩)

end SmoothCore
#print axioms SmoothCore.patch
