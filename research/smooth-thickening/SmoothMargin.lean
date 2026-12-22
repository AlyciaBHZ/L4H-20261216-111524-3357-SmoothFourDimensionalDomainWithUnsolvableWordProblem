import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max

theorem smoothMargin587 {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (f : ι → E → ℝ) (hf : ∀ i, Continuous (f i)) (hn : ∀ i x, 0 ≤ f i x)
    (δ : ℝ) (hd : 0 < δ) (hk : ∀ i, IsCompact {x | f i x ≤ δ}) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧ ∀ x : E, ∃ y : E, ∀ i, f i x ≤ ε → f i y = 0 := by
  classical
  have threshold (s : Finset ι) : ∃ e : ℝ, 0 < e ∧ e ≤ δ ∧
      ∀ x : E, (∀ i ∈ s, f i x ≤ e) → ∃ y : E, ∀ i ∈ s, f i y = 0 := by
    by_cases hs : s.Nonempty
    · obtain ⟨j, hj⟩ := hs
      by_cases hK : {x | f j x ≤ δ}.Nonempty
      · let F : E → ℝ := fun x => s.sup' ⟨j, hj⟩ (fun i => f i x)
        have hF : Continuous F := Continuous.finset_sup'_apply ⟨j, hj⟩ (fun i _ => hf i)
        obtain ⟨y, _, hy⟩ := (hk j).exists_isMinOn hK hF.continuousOn
        by_cases hpos : 0 < F y
        · refine ⟨min δ (F y / 2), lt_min hd (half_pos hpos), min_le_left _ _, ?_⟩
          intro x hx
          have hxK : f j x ≤ δ := (hx j hj).trans (min_le_left _ _)
          have hFx : F x ≤ F y / 2 :=
            (Finset.sup'_le_iff ⟨j, hj⟩ (fun i => f i x)).mpr fun i hi =>
              (hx i hi).trans (min_le_right _ _)
          exact False.elim ((not_le_of_gt (half_lt_self hpos)) ((hy hxK).trans hFx))
        · refine ⟨δ, hd, le_rfl, fun _ _ => ⟨y, ?_⟩⟩
          intro i hi
          have hFy : f i y ≤ F y := Finset.le_sup' (fun l => f l y) hi
          exact le_antisymm (hFy.trans (le_of_not_gt hpos)) (hn i y)
      · refine ⟨δ, hd, le_rfl, ?_⟩
        intro x hx
        exact False.elim (hK ⟨x, hx j hj⟩)
    · exact ⟨δ, hd, le_rfl, fun x _ => ⟨x, fun i hi => False.elim (hs ⟨i, hi⟩)⟩⟩
  choose e he using threshold
  obtain ⟨s, _, hs⟩ := Finset.univ.exists_min_image e Finset.univ_nonempty
  refine ⟨e s, (he s).1, (he s).2.1, ?_⟩
  intro x
  let t := Finset.univ.filter (fun i => f i x ≤ e s)
  have ht (i) (hi : i ∈ t) : f i x ≤ e t :=
    (Finset.mem_filter.mp hi).2.trans (hs t (Finset.mem_univ _))
  obtain ⟨y, hy⟩ := (he t).2.2 x ht
  exact ⟨y, fun i hi => hy i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)⟩

#print axioms smoothMargin587
