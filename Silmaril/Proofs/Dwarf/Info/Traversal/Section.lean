module

public import Silmaril.Dwarf.Info.Traversal.Defs
import Silmaril.Dwarf.Info.Thms
import Silmaril.Proofs.Dwarf.Info.Traversal.Scan

public section
namespace Silmaril.Proofs.Dwarf.Info.Traversal

open Silmaril.Dwarf Silmaril.Dwarf.Info Silmaril.Dwarf.Info.Traversal
open Wire (Cursor Endian)

variable {p : Profile} {e : Endian} {sections : Sections}
variable {obj : Nat} {space : Space} {idx : Index}

theorem cursor_eq {a b : Cursor} (d : a.data = b.data) (i : a.pos = b.pos)
    (l : a.limit = b.limit) : a = b := by
  cases a; cases b; cases d; cases i; cases l; rfl

private theorem formed {us : List DebugUnit} {n i : Nat} {u : DebugUnit}
    (cov : Covers p obj space n i us) (mem : u ∈ us) : u.WellFormed p := by
  induction us generalizing i with
  | nil => contradiction
  | cons a us ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact cov.2.1
    · exact ih cov.2.2 mem

theorem decode_complete (ok : Traversal.decode p e sections obj space = .ok idx) :
    Complete p e sections obj space idx := by
  unfold Traversal.decode at ok
  split at ok
  · contradiction
  · rename_i abbr ha
    split at ok
    · contradiction
    · rename_i ts ht
      split at ok
      · contradiction
      · rename_i us hu
        split at ok
        · rename_i starts
          cases ok
          have run := scan_sound ht
          obtain ⟨data, hd, cov, headers⟩ := Info.decode_sound hu
          obtain ⟨_, hd', payloads⟩ := Payload.decode_tables hu
          cases Option.some.inj (hd.symm.trans hd')
          refine ⟨abbr, data, ha, hd, run, cov, fun u mem => ?_⟩
          simp only [List.all_eq_true, List.any_eq_true, beq_iff_eq] at starts
          obtain ⟨t, mt, pos⟩ := starts u mem
          obtain ⟨_, i, j, id, il, ip, _, table⟩ := source run mt
          obtain ⟨a, _, first, last, xs, src, ap, al, bytes, d, f, l, evs⟩ := payloads u mem
          have dEq : i.data = a.data := id.trans (Option.some.inj (ha.symm.trans src))
          have lEq : i.limit = a.limit := il.trans ((congrArg ByteArray.size
            (Option.some.inj (ha.symm.trans src))).trans al.symm)
          have atEq := cursor_eq dEq (ip.trans (pos.trans ap.symm)) lEq
          rw [atEq] at table
          rw [← (Payload.table_unique table bytes).1] at evs
          exact ⟨headers u mem, t, mt, pos, first, last, d, f.trans (formed cov mem).2.1.1, l, evs⟩
        · contradiction

end Silmaril.Proofs.Dwarf.Info.Traversal
