import OMAReductions.R_mo_440308_R1
import Mathlib

open Filter Set Topology

theorem OMA.solution : OMA.R_mo_440308_R1.H2 := by
  intro X _ _ f hfin y hy
  have hyS : interior {x | f x ≤ f y} ∈ 𝓝 y := interior_mem_nhds.2 hy
  have hFcl : IsClosed ({z | IsLocalMax f z} \ {y}) := (hfin.subset Set.diff_subset).isClosed
  have hU : ({z | IsLocalMax f z} \ {y})ᶜ ∈ 𝓝 y :=
    hFcl.isOpen_compl.mem_nhds (fun h => h.2 (Set.mem_singleton y))
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hyS, hU] with z hzS hzU hzy
  have hle : f z ≤ f y := by
    simpa using (interior_subset hzS : z ∈ {x | f x ≤ f y})
  rcases hle.lt_or_eq with h | h
  · exact h
  · exfalso
    apply hzU
    refine ⟨?_, hzy⟩
    show IsLocalMax f z
    have hz : interior {x | f x ≤ f y} ∈ 𝓝 z := isOpen_interior.mem_nhds hzS
    filter_upwards [hz] with w hw
    rw [h]
    simpa using (interior_subset hw : w ∈ {x | f x ≤ f y})
