module

import Silmaril.SSA.OfferNI.Thms
import Silmaril.SSA.RoundDisclosure.Thms

/-! The race refuting literal (E2) satisfies the new criterion.
The lock is pool-written. The readable stopped payload is external. -/

open SSA SSA.Pool SSA.Nom SSA.Pool.RoundNames SSA.Pool.OfferNI
open SSA.Pool.RoundDisclosure SSA.Pool.RoundDisclosure.Gate
open scoped Pointwise ProdAlg

private abbrev v : Val Nat := .name 4

private theorem mixed_chain :
    ∃ D vs K, Trail (machine Nat) (observer v) [] vs (reserve, initial v, cursor v 0)
        (D, cut v, cursor v 0) K ∧ Slot.lock 3 ∈ K ∧ Slot.ent 1 ∉ K ∧
      Protected 4 K (cut v) (share false) ∧
      ∃ D', RoundNames.Receipt.Logged (machine Nat) Std.Fml.sem (observer v) [letter v 0, letter v 1] []
        (D, cut v, cursor v 0) (D', (cut v).withTbl ((table v).thDel 1), cursor v 2) := by
  obtain ⟨D, src⟩ := first v
  obtain ⟨vs, K, path, visits⟩ := record src
  have begin := start (v := v) (by decide)
  have test := round_protected (K := K) (word := []) (visits := vs) (y := (D, cut v, cursor v 0))
    square (by decide) entry.1 entry.2 (w := 4) (by decide) lost.2 (by simp) begin
  rw [projected] at test
  rcases test (fits v) path with ⟨s, hs, got⟩ | ok
  · have mem := List.mem_map_of_mem (f := Visit.turn) hs
    rw [visits, List.mem_singleton] at mem
    exact (no_receipt v 4 (mem ▸ Visit.took got)).elim
  have active : Slot.lock 3 ∈ K := by
    by_contra h
    have drop : PayloadSwap.Holds (cut v).toTbl (.lock 3) guard handle := rfl
    rcases (path.origin drop).2 h with old | ⟨_, bad, _⟩
    · cases old
    · cases bad
  have external : Slot.ent 1 ∉ K := by
    obtain ⟨_, _, sub, rigid⟩ := ok.chain (chain v)
    intro inside
    have mem := sub (rigid inside (by simp [payload_names, v]))
    have here : 4 ∈ supp (share false) := by rw [supp_prod]; exact Finset.mem_union_right _ mem
    exact (show 4 ∉ parameters by decide) (share_names false here)
  exact ⟨D, vs, K, path, active, external, ok, two_moves v D⟩
