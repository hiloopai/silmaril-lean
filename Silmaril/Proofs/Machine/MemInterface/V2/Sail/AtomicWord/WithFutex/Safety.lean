module

public import Silmaril.Machine.MemInterface.V2.Sail.AtomicWord.WithFutex.Defs
import Silmaril.Machine.MemInterface.V2.Sail.AtomicWord.Thms

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.AtomicWord.WithFutex.Proofs

open Silmaril.X86.MemoryModel.Tso
open Futex (Addr Word readWord)

variable {T : Type} [DecidableEq T] {a : Addr} {m m' : Mem}

/-- Only reading zero grants entry. Only an owner can free a nonzero word. -/
private def Moves (p q : PC) (x y : Option Word) : Prop :=
  (q = .held → x = some 0 ∧ y ≠ some 0) ∧ (p ≠ .held → x ≠ some 0 → y ≠ some 0)

private theorem atomic_moves {p q : PC} {c : Cmd} {w : Word}
    (call : Call a p (.inr (.inl c)) w q) (h : Update m c w m') :
    Moves p q (readWord m a) (readWord m' a) := by
  have before := h.1
  have after := h.after
  cases call with
  | unlock => simp [Moves]; split <;> simp
  | fast | slow =>
    simp only [fast, contend] at before after
    rw [before, after]
    by_cases zero : w = 0#32 <;> simp [Moves, Cmd.next, Cmd.succeeds, zero]

private theorem no_plain {p q : PC} {c : V2.X86.x86Interface.Cmd} {r : V2.X86.x86Interface.Reply c}
    (h : Call a p (.inl c) r q) : False := by cases h

private theorem futex_moves {p q : PC} {c : Futex.Cmd} {r : Futex.Reply c}
    (call : Call a p (.inr (.inr c)) r q) (x : Option Word) : Moves p q x x := by
  cases call <;> simp [Moves]

private def Invariant (q : T → PC) (w : Option Word) : Prop :=
  Exclusive q ∧ ∀ t, q t = .held → w ≠ some 0

private theorem invariant_step {p q : T → PC} {t : T} {x y : Option Word}
    (h : Invariant p x) (moves : Moves (p t) (q t) x y)
    (others : ∀ u, u ≠ t → q u = p u) : Invariant q y := by
  by_cases own : q t = .held
  · obtain ⟨free, held⟩ := moves.1 own
    have sole (u : T) (hu : q u = .held) : u = t := by
      by_contra ne
      exact h.2 u ((others u ne).symm.trans hu) free
    exact ⟨fun u v hu hv => (sole u hu).trans (sole v hv).symm, fun _ _ => held⟩
  · have prev (u : T) (hu : q u = .held) : p u = .held :=
      (others u (fun eq => own (eq ▸ hu))).symm.trans hu
    refine ⟨fun u v hu hv => h.1 u v (prev u hu) (prev v hv), fun u hu => ?_⟩
    apply moves.2 _ (h.2 u (prev u hu))
    intro owner
    exact own ((h.1 u t (prev u hu) owner) ▸ hu)

private theorem exclusive (M : Model T) (shared : M.base.State → Mem) (ok : M.base.State → Prop)
    (updates : ∀ {s u t c old e}, ok s → M.extra t c old e s u →
      ok u ∧ Update (shared s) c old (shared u))
    (noEnv : ∀ {s u}, ok s → ¬ M.base.env s u)
    {s : M.base.State} (init : ok s) {q : T → PC} (h : Reaches M shared a s q) : Exclusive q := by
  let inv (x : (T → PC) × (M.base.State × Futex.Slots T)) :=
    ok x.2.1 ∧ Invariant x.1 (readWord (shared x.2.1) a)
  let L := run M shared (fragment a).interleave
  have step {x y z} (hz : L.Tr x z y) (hx : inv x) : inv y := by
    cases z with
    | silent => exact hz.1.1.1.elim
    | env => exact (noEnv hx.1 hz.1.2.1).elim
    | effect t e =>
      obtain ⟨c, r, ⟨call, others⟩, ans⟩ := hz.1
      cases c with
      | inl c => exact (no_plain call).elim
      | inr c =>
        cases e with
        | inl _ => exact ans.elim
        | inr e =>
          cases c <;> cases e
          case inl.inl =>
            obtain ⟨ok', write⟩ := updates hx.1 ans.2.1
            exact ⟨ok', invariant_step hx.2 (atomic_moves call write) others⟩
          case inr.inr =>
            have frame : y.2.1 = x.2.1 := ans.2.2
            unfold inv
            rw [frame]
            exact ⟨hx.1, invariant_step hx.2 (futex_moves call _) others⟩
          case inr.inl | inl.inr => exact ans.elim
  have finite {x y zs} (path : L.MTr x zs y) (hx : inv x) : inv y := by
    induction path with
    | refl => exact hx
    | stepL hz _ ih => exact ih (step hz hx)
  obtain ⟨zs, u, path⟩ := h
  exact (finite path ⟨init, by simp [Invariant, Exclusive]⟩).2.1

variable {q : T → PC}

theorem sc_exclusive (h : Reaches (AtomicWord.scModel T) id a m q) : Exclusive q :=
  exclusive _ _ (fun _ => True) (fun _ step => ⟨trivial, (sc_iff.mp step).2⟩)
    (fun _ env => env) trivial h

theorem tso_exclusive (h : Reaches (AtomicWord.tsoModel T) XState.memory a (xembed m) q) :
    Exclusive q := by
  refine exclusive (AtomicWord.tsoModel T) XState.memory (fun s => ∀ t, s.buffer t = [])
    ?_ ?_ (fun _ => rfl) h
  · intro s u t c old e drain step
    obtain ⟨_, _, write, eq⟩ := tso_iff.mp step
    exact ⟨fun t => by rw [eq, drain], write⟩
  · intro s u drain flush
    cases flush with
    | head t _ _ _ oldest => rw [drain] at oldest; contradiction

theorem ra_exclusive (h : Reaches (AtomicWord.raModel T) RA.finalMem a (RA.initial m) q) :
    Exclusive q :=
  exclusive _ _ (fun _ => True) (fun _ step => ⟨trivial, ra_update step⟩)
    (fun _ env => env) trivial h

end Silmaril.Machine.MemInterface.V2.Sail.AtomicWord.WithFutex.Proofs
