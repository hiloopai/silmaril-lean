module

public import Silmaril.Dwarf.Location.Pieces.Selection.Defs
import Silmaril.Proofs.Dwarf.Location.Pieces.Decode
import Silmaril.Proofs.Dwarf.Location.Pieces.Model
import Silmaril.Proofs.Dwarf.Location.Pieces.Values
import Silmaril.Proofs.Dwarf.Location.Selection

public section

namespace Silmaril.Proofs.Dwarf.Location.Pieces

open Silmaril.Dwarf Silmaril.Dwarf.Location Silmaril.Dwarf.Location.Pieces
open Wire (Cursor)

theorem select_iff (ls : Locals) (pc : Nat) (c : Cursor) :
    c ∈ ls.select pc ↔ ls.Applies pc c := by
  unfold Locals.Applies Locals.select
  dsimp only
  split <;> simp_all [List.isEmpty_iff, List.filter_eq_nil_iff, List.mem_map] <;> grind

private theorem blocks_spec (ctx : Context) (m : Machine) (base fuel : Nat) (e : Expected)
    (cs : List Cursor) (h : checkBlocks ctx m base fuel e cs = .ok true) :
    ∀ c ∈ cs, ∃ l, Parsed ctx c l ∧ TrueWithin l m (some base) fuel e := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [checkBlocks, bind_ok, pure, Except.pure, Except.ok.injEq, Bool.and_eq_true] at h
    obtain ⟨l, hl, _, hc, _, ht, rfl, rfl⟩ := h
    exact List.forall_mem_cons.mpr ⟨⟨l, readLocal_spec _ _ _ hl, (check_iff ..).mp hc⟩, ih ht⟩

theorem checkAtPC_sound (ls : Locals) (frames : Locations) (scope : List Span) (m : Machine)
    (base fuel : Nat) (e : Expected) (h : checkAtPC ls frames scope m base fuel e = .ok true) :
    AtPC ls frames scope m base fuel e := by
  unfold checkAtPC at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · rename_i size pc inScope
    simp only [List.any_eq_true, decide_eq_true_eq] at inScope
    dsimp only at h
    split at h
    · cases h
    rename_i nonempty
    simp only [bind_ok, map_ok] at h
    obtain ⟨ok, hf, h⟩ := h
    cases ok with
    | false => cases h
    | true =>
      have framesOk := (copies_iff ..).mp hf
      have localsOk := blocks_spec _ _ _ _ _ _ h
      simp only [AtPC, ← mem_select_iff, ← select_iff]
      refine ⟨by grind, by omega, inScope, ?_, ?_, ?_, localsOk⟩
      · cases hf : frames.select m.pc <;> simp_all
      · exact fun f hmem => (frame_iff ..).mp (framesOk f hmem)
      · cases hl : ls.select m.pc <;> simp_all
  · cases h

end Silmaril.Proofs.Dwarf.Location.Pieces
