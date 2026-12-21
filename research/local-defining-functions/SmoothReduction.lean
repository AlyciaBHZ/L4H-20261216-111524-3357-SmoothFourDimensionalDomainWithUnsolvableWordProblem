import SmoothGlobal
namespace SmoothCore

theorem from_local {K : Set E437237} (hk : IsCompact K) (hc : IsConnected K)
    (hl : LocalDef K) (x : K) (hx : bad37237 (FundamentalGroup K x)) :
    wishpool_target_prop := by
  obtain ⟨F,cf,reg,sub,_⟩ := globalize hk hl
  refine ⟨F,cf,reg,sub.symm ▸ hk,sub.symm ▸ hc,?_⟩
  change ∃ y : {x | F x ≤ 0}, bad37237 (FundamentalGroup {x | F x ≤ 0} y)
  rw [sub]
  exact ⟨x,hx⟩

end SmoothCore
#print axioms SmoothCore.from_local
