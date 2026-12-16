module

public import Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Process.Defs

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Process.Proofs

open Silmaril.SSA.RangeCSL _root_.SSA.SepAlg

variable {V S T U : Type} {c : Bulk.Call} {h f w : Heap V}

theorem triple (fresh : BitVec 8 → V) {p : Bulk.Policy} (ok : Bulk.Allowed p c)
    (o : OwnsCall h c) (bank : S → Set (Heap V)) :
    (call fresh p c).Triple bank {h} (fun r => {v | r = .ok c.dst ∧ v = after fresh c h}) := by
  let A : Bool → Set (Heap V) := fun done => if done then {after fresh c h} else {h}
  refine ⟨A, fun _ e => e, ?_, ?_, ?_⟩
  · rintro _ _ ⟨rfl, rfl⟩ _ e
    exact ⟨rfl, e⟩
  · rintro _ _ _ _ ⟨a, i, k, ⟨b, g, j, hb, _⟩, _⟩ ⟨rfl, bad⟩
    change b = h at hb
    subst b
    exact bad ⟨ok, owns_join k (owns_join j o)⟩
  · rintro _ _ _ _ _ _ _ ⟨a, i, k, ⟨b, g, j, hb, hg⟩, hi⟩ ⟨rfl, rfl, _, _, rfl, rfl⟩
    change b = h at hb
    subst b
    exact ⟨_, i, after_frame fresh k (owns_join j o),
      ⟨_, g, after_frame fresh j o, rfl, hg⟩, hi⟩

theorem step_iff (p : Bulk.Port T U V) (t : T) (u : U) (s : S) (o : OwnsCall h c)
    (j : Join h f w) (hv : Agrees w (p.view u)) (w' : Heap V) :
    (call p.fresh (p.policy t u) c).step false s w true s w' ↔
      ∃ z, p.spec t c u = some (.ok c.dst, z) ∧
        Join (after p.fresh c h) f w' ∧ Agrees w' (p.view z) := by
  constructor
  · rintro ⟨_, _, ok, _, _, rfl⟩
    obtain ⟨run, _, hj, agree⟩ := port_rule p t u ok o j hv
    exact ⟨_, run, hj, agree⟩
  · rintro ⟨z, run, hj, _⟩
    have eq : w' = after p.fresh c w := join_func hj (after_frame p.fresh j o)
    exact ⟨rfl, rfl, ((Bulk.spec_ok ..).mp run).1, owns_join j o, rfl, eq⟩

end Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Process.Proofs
