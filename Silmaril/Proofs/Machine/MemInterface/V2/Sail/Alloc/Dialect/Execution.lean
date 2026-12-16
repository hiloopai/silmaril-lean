module

public import Silmaril.Machine.MemInterface.V2.Sail.Alloc.Dialect.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.Alloc.Models.Thms

/-! # Executable choices and the relational scheduler -/

public section

namespace Silmaril.Proofs.Machine.MemInterface.V2.Sail.Alloc.Dialect

open Silmaril.Machine.MemInterface Silmaril.Machine.MemInterface.V2
open Silmaril.Machine.MemInterface.V2.Sail.Alloc
open Silmaril.Machine.MemInterface.V2.Sail.Alloc.Dialect

theorem handled_iff {T : Type} (p : Policy) (t : T) (c : full.Cmd) (r : full.Reply c)
    (s u : Heap) :
    (∃ e, (arrayModel p T).handle t c r e s u) ↔
      ∃ d, (machine p (fun _ _ => d)).step s c = (r, u) := by
  rcases c with ((a | op) | arr)
  · constructor
    · rintro ⟨((e | e) | e), h⟩
      · obtain ⟨_, b, hb⟩ := h
        exact ⟨{ byte := b }, hb⟩
      · exact False.elim h
      · exact False.elim h
    · rintro ⟨d, hd⟩
      exact ⟨.inl (.inl (t, ⟨a, r⟩)), rfl, d.byte, hd⟩
  · constructor
    · rintro ⟨((e | e) | e), h⟩
      · exact False.elim h
      · obtain ⟨_, _, d, hv, hr, hu⟩ := h
        refine ⟨d, ?_⟩
        change run p s d op = _
        rw [run_eq_step hv]
        exact Prod.ext hr.symm hu.symm
      · exact False.elim h
    · rintro ⟨d, hd⟩
      refine ⟨.inl (.inr (t, ⟨op, r⟩)), trivial, rfl, _, select_allows p op.request d, ?_⟩
      exact ⟨congrArg Prod.fst hd.symm, congrArg Prod.snd hd.symm⟩
  · constructor
    · rintro ⟨(e | e), h⟩
      · exact False.elim h
      · obtain ⟨_, _, d, hr, hu⟩ := h
        exact ⟨d, Prod.ext hr.symm hu.symm⟩
    · rintro ⟨d, hd⟩
      exact ⟨.inr (t, ⟨arr, r⟩), trivial, rfl, d,
        congrArg Prod.fst hd.symm, congrArg Prod.snd hd.symm⟩

theorem deterministic_outcome {α : Type} (p : Policy) (pick : Heap → full.Cmd → Choice)
    (tree : Free.FreeI full α) (s : Heap) :
    let out := Supported.run (machine p pick) tree s
    outcomes p tree s out.1 out.2 := by
  induction tree generalizing s with
  | ret => exact ⟨rfl, rfl⟩
  | request c k ih =>
    refine ⟨pick s c, ?_⟩
    exact ih ((machine p pick).step s c).1 ((machine p pick).step s c).2

theorem machine_safe (p : Policy) (pick : Heap → full.Cmd → Choice) (s : Heap) (c : full.Cmd) :
    s.table.SafeAfter ((machine p pick).step s c).2.table := by
  rcases c with ((a | op) | arr)
  · change s.table.SafeAfter (access _ _ _ _).2.table
    rw [access_table]
    exact safe_refl _
  · exact run_safe p s _ op
  · exact calloc_safe p s _ arr

theorem outcomes_safe {α : Type} {p : Policy} {tree : Free.FreeI full α} {s u : Heap} {x : α}
    (h : outcomes p tree s x u) : s.table.SafeAfter u.table := by
  induction tree generalizing s with
  | ret => obtain ⟨_, rfl⟩ := h; exact safe_refl _
  | request c k ih =>
    obtain ⟨d, hd⟩ := h
    exact safe_trans (machine_safe p (fun _ _ => d) s c) (ih _ hd)

theorem outcomes_iff {T α : Type} (p : Policy) (t : T) (tree : Free.FreeI full α)
    (s : Heap) (x : α) (u : Heap) : outcomes p tree s x u ↔ follows p t tree s x u := by
  induction tree generalizing s with
  | ret => rfl
  | request c k ih =>
    constructor
    · rintro ⟨d, hd⟩
      let out := (machine p (fun _ _ => d)).step s c
      obtain ⟨e, he⟩ := (handled_iff p t c out.1 s out.2).2 ⟨d, rfl⟩
      exact ⟨out.1, e, out.2, he, (ih _ _).1 hd⟩
    · rintro ⟨r, e, v, he, hv⟩
      obtain ⟨d, hd⟩ := (handled_iff p t c r s v).1 ⟨e, he⟩
      refine ⟨d, ?_⟩
      rw [hd]
      exact (ih r v).2 hv

theorem unspecified_read {p : Policy} {s : Heap} {r : Ref} {b : Block}
    (hp : p.unwritten = .unspecified) (hc : s.check r .read 1 = .ok b)
    (hu : s.bytes r.address = none) (x : Except Fault (BitVec 8)) (u : Heap) :
    admits p (readOnce r) s x u ↔ (∃ v, x = .ok v) ∧ u = s := by
  have obs (y : Exit (BitVec 8)) (h : Heap) :
      outcomes p (readOnce r) s y h ↔ ∃ c : Choice, y = .done c.byte ∧ h = s := by
    simp [outcomes, readOnce, machine, access, hc, hu, hp]
  cases x with
  | error f => cases f <;> simp [admits, obs]
  | ok v =>
    simp only [admits, obs]
    constructor
    · rintro (⟨_, _, _, bad, _⟩ | ⟨_, _, he⟩)
      · contradiction
      · exact ⟨⟨v, rfl⟩, he⟩
    · rintro ⟨_, he⟩
      exact Or.inr ⟨{ byte := v }, rfl, he⟩

theorem undefined_read {p : Policy} {s : Heap} {r : Ref} {b : Block}
    (hp : p.unwritten = .ub) (hc : s.check r .read 1 = .ok b)
    (hu : s.bytes r.address = none) (x : Except Fault (BitVec 8)) (u : Heap) :
    admits p (readOnce r) s x u := by
  left
  refine ⟨.unwritten, s, {}, ?_⟩
  simp [machine, outcomes, access, hc, hu, hp]

end Silmaril.Proofs.Machine.MemInterface.V2.Sail.Alloc.Dialect
