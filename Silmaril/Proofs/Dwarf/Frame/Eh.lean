module

public import Silmaril.Dwarf.Frame.Eh.Defs
import Silmaril.Dwarf.Frame.Encoding.Thms
import Silmaril.Dwarf.Wire.Thms
import Silmaril.Proofs.Dwarf.Frame.Bodies
import Silmaril.Proofs.Dwarf.Frame.Grammar

public section
namespace Silmaril.Proofs.Dwarf.Frame.Eh

open Silmaril.Dwarf Silmaril.Dwarf.Frame Silmaril.Dwarf.Frame.Eh
open Wire (Cursor)

theorem relative_iff (b r t : Nat) : relative b r = some t ↔ Relative b r t := by
  unfold relative Relative
  by_cases low : r < 2^31
  all_goals simp [low]
  all_goals constructor
  · intro h; refine ⟨by omega, by omega, by omega, by omega, by omega, r, ?_⟩; omega
  · rintro ⟨_, _, _, _, _, d, hd⟩; omega
  · intro h; refine ⟨by omega, by omega, by omega, by omega, by omega, (r : Int) - 2^32, ?_⟩; omega
  · rintro ⟨_, _, _, _, _, d, hd⟩; omega

private theorem bound {α β : Type} {x : Except Fault α} {f : α → Except Fault β} {b : β}
    (h : x.bind f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp_all [Except.bind]

private theorem mapped {α β : Type} {x : Except Fault α} {f : α → β} {b : β}
    (h : x.map f = .ok b) : ∃ a, x = .ok a ∧ b = f a := by
  cases x <;> simp_all [Except.map]

private theorem unmapped {α ε : Type} {x : Except ε α} {f : ε → Fault} {a : α}
    (h : x.mapError f = .ok a) : x = .ok a := by
  cases x <;> simp_all [Except.mapError]

private theorem program_sound {c : Cursor} {ops : List Instr} (h : program c = .ok ops) :
    Encoding.Program .little .w64 (-8) c ops ∧ ops.all ordinary = true := by
  unfold program at h
  obtain ⟨xs, hx, h⟩ := bound h
  split at h
  · cases Except.ok.inj h
    exact ⟨(Encoding.program_iff ..).mp (unmapped hx), by assumption⟩
  · contradiction

private theorem common_sound {c : Cursor} {cie : Cie} (h : readCommon c = .ok cie) :
    CommonBody c cie := by
  rw [readCommon, Grammar.field_ok] at h
  obtain ⟨slice, tail, hs, h⟩ := h
  split at h
  · contradiction
  · rename_i hdr
    obtain ⟨ops, ho, h⟩ := bound h
    obtain ⟨edits, he, h⟩ := bound h
    obtain ⟨rules, hr, h⟩ := bound h
    have eq := (edits_iff ..).mp (unmapped he)
    cases Except.ok.inj h
    exact ⟨slice, tail, edits, (Wire.take_iff ..).mp hs, by simp_all,
      eq ▸ (program_sound ho).1, rfl, rules, unmapped hr⟩

private theorem frame_sound {a off target : Nat} {c : Cursor} {p : Pending}
    (h : readFrame a off target c = .ok p) :
    p.offset = off ∧ p.target = target ∧ FrameBody a c p := by
  rw [readFrame, Grammar.field_ok] at h
  obtain ⟨raw, mid, hx, h⟩ := h
  split at h
  · contradiction
  · rename_i start hs
    rw [Grammar.field_ok] at h
    obtain ⟨size, aug, hz, h⟩ := h
    split at h
    · rename_i valid
      rw [Grammar.field_ok] at h
      obtain ⟨n, tail, hn, h⟩ := h
      split at h
      · subst n
        obtain ⟨ops, ho, rfl⟩ := mapped h
        exact ⟨rfl, rfl, raw, mid, aug, tail, (Wire.uint_iff ..).mp hx,
          (relative_iff ..).mp hs, (Wire.uint_iff ..).mp hz, valid.1, valid.2.1, valid.2.2,
          (Wire.uint_iff ..).mp hn, program_sound ho⟩
      · contradiction
    · contradiction

private theorem record_sound {a off : Nat} {c : Cursor} {item : Record}
    (h : readRecord a off c = .ok item) : Body a off c item := by
  rw [readRecord, Grammar.field_ok] at h
  obtain ⟨id, mid, hx, h⟩ := h
  split at h
  · subst id
    obtain ⟨cie, hc, rfl⟩ := mapped h
    exact ⟨rfl, mid, (Wire.uint_iff ..).mp hx, common_sound hc⟩
  · split at h
    · obtain ⟨p, hp, rfl⟩ := mapped h
      obtain ⟨key, target, body⟩ := frame_sound hp
      exact ⟨key, id, mid, (Wire.uint_iff ..).mp hx, by omega, by omega, body⟩
    · contradiction

private theorem scan_sound {a fuel : Nat} {c : Cursor} {items : List Record}
    (h : scan a fuel c = .ok items) : Records a c items := by
  induction fuel generalizing c items with
  | zero =>
    rw [scan] at h
    split at h
    · cases Except.ok.inj h; exact .done (by assumption)
    · contradiction
  | succ n ih =>
    rw [scan] at h
    split at h
    · cases Except.ok.inj h; exact .done (by assumption)
    · rw [Grammar.field_ok] at h
      obtain ⟨len, mid, hl, h⟩ := h
      split at h
      · subst len
        split at h
        · cases Except.ok.inj h; exact .zero ((Wire.uint_iff ..).mp hl) (by assumption)
        · contradiction
      · split at h
        · rw [Grammar.field_ok] at h
          obtain ⟨body, rest, hs, h⟩ := h
          obtain ⟨item, hi, h⟩ := bound h
          obtain ⟨tail, ht, rfl⟩ := mapped h
          exact .next ((Wire.uint_iff ..).mp hl) (by omega) ((Wire.take_iff ..).mp hs)
            (record_sound hi) (ih ht)
        · contradiction

private theorem link_sound {cs : List (Nat × Cie)} {p : Pending} {d : Description}
    (h : link cs p = .ok d) : pending d = p ∧
      cs.filter (fun x => x.1 == d.cieOffset) = [(d.cieOffset, d.fde.cie)] ∧
      d.fde.compile = .ok d.table := by
  unfold link at h
  split at h
  · rename_i key cie hc
    have mem : (key, cie) ∈ cs.filter (fun x => x.1 == p.target) := by rw [hc]; simp
    have eq : key = p.target := by simpa using (List.mem_filter.mp mem).2
    subst key
    obtain ⟨rows, hr, rfl⟩ := mapped h
    exact ⟨rfl, hc, unmapped hr⟩
  · contradiction

private theorem links {cs : List (Nat × Cie)} {ps : List Pending} {ds : List Description}
    (h : ps.mapM (link cs) = .ok ds) :
    (DebugFrame.mk cs ds).Linked ∧ ds.map pending = ps := by
  induction ps generalizing ds with
  | nil => cases Except.ok.inj h; simp [DebugFrame.Linked]
  | cons p ps ih =>
    rw [List.mapM_cons] at h
    obtain ⟨d, hd, h⟩ := bound h
    obtain ⟨tail, ht, h⟩ := bound h
    cases Except.ok.inj h
    obtain ⟨key, hd⟩ := link_sound hd
    obtain ⟨linked, ht⟩ := ih ht
    exact ⟨List.forall_mem_cons.mpr ⟨hd, linked⟩, by simp [key, ht]⟩

theorem decode_sound {src : Source} {s : DebugFrame} (h : decode src = .ok s) :
    src.Describes s := by
  unfold decode at h
  split at h
  · contradiction
  · rename_i resolved
    split at h
    · rename_i valid
      obtain ⟨items, hs, h⟩ := bound h
      obtain ⟨ds, hd, rfl⟩ := mapped h
      obtain ⟨linked, inv⟩ := links hd
      exact ⟨⟨by simpa using resolved, valid⟩, linked, items, scan_sound hs, rfl, inv⟩
    · contradiction

end Silmaril.Proofs.Dwarf.Frame.Eh
