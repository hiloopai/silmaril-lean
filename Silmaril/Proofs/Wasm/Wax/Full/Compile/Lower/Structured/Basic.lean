module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Structured.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Total.Thms

@[expose] public section

/-! # Composing successful lowerings across changes of local scope -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Structured

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lower
open Silmaril.Wasm.Wax.Full.Lower.Structured

abbrev Code := List Target.TInstr

/-- Keep the label stack and return depth. The namespace and allocated locals can grow. -/
def Runs {α : Type} (T : Typing) (Γ Δ : List String) (k : LowerM α)
    (P : α → Prop := fun _ => True) : Prop :=
  ∀ s : LState, s.locals.map Prod.fst = Γ →
    ∃ v s', (k.run T).run s = .ok (v, s') ∧ s'.locals.map Prod.fst = Δ ∧
      s'.labels = s.labels ∧ s'.retLabel = s.retLabel ∧ P v

variable {α β : Type} {T : Typing} {Γ Δ Ξ : List String} {P : α → Prop} {Q : β → Prop}

private theorem ok_bind {v : α} {f : α → Except String β} :
    (Except.ok v >>= f) = f v := rfl

theorem Runs.bind {k : LowerM α} {f : α → LowerM β} (hk : Runs T Γ Δ k)
    (hf : ∀ v, Runs T Δ Ξ (f v) Q) : Runs T Γ Ξ (k >>= f) Q := by
  intro s hs
  obtain ⟨v, t, hv, ht, hl, hr, _⟩ := hk s hs
  obtain ⟨w, u, hw, hu, hl', hr', hq⟩ := hf v t ht
  refine ⟨w, u, ?_, hu, hl'.trans hl, hr'.trans hr, hq⟩
  simp only [ReaderT.run_bind, StateT.run_bind, hv, ok_bind, hw]

theorem Runs.pure {v : α} (h : P v) : Runs T Γ Γ (pure v) P :=
  fun s hs => ⟨v, s, rfl, hs, rfl, rfl, h⟩

theorem Runs.read {f : Typing → LowerM α} (h : Runs T Γ Δ (f T) P) :
    Runs T Γ Δ (read >>= f) P := h

theorem Runs.get {f : LState → LowerM α}
    (h : ∀ s : LState, s.locals.map Prod.fst = Γ → Runs T Γ Δ (f s) P) :
    Runs T Γ Δ (get >>= f) P := fun s hs => h s hs s hs

theorem Runs.inside {k : LowerM α} {l : Option String} (hk : Runs T Γ Δ k P) :
    Runs T Γ Γ (inside l k) P := by
  intro s hs
  obtain ⟨t, ht, keys⟩ : ∃ t : LState, ((pushLabel l).run T).run s = .ok ((), t) ∧
      t.locals.map Prod.fst = Γ := ⟨_, rfl, hs⟩
  obtain ⟨v, u, hu, _, _, _, hp⟩ := hk t keys
  refine ⟨v, { u with locals := s.locals, labels := s.labels, retLabel := s.retLabel },
    ?_, hs, rfl, rfl, hp⟩
  change (((pushLabel l >>= fun _ => k >>= fun r => do
    modify fun st => { st with retLabel := s.retLabel, labels := s.labels, locals := s.locals }
    Pure.pure r : LowerM α).run T).run s) = _
  simp only [ReaderT.run_bind, StateT.run_bind, ht, ok_bind, hu]
  rfl

theorem Runs.seq {is : List TypedInstr} {r : TypedInstr → LowerM Code}
    (h : Runs T Γ Δ (is.mapM r)) : Runs T Γ Δ ((lowerHooksOf r).lowerSeq is) :=
  h.bind fun _ => Runs.pure trivial

theorem lookup {s : LState} {x : String} (hs : s.locals.map Prod.fst = Γ) (hx : x ∈ Γ) :
    ∃ w, s.locals.lookup x = some w := by
  rw [← hs, List.mem_map] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  exact Option.isSome_iff_exists.mp (List.lookup_isSome_iff.mpr ⟨p, hp, by simp⟩)

abbrev lower (L : GC.LEnv) := lowerWith (lanesWith L)

/-- Discharge the hint pass using either an empty hint or a nonempty emission. -/
theorem finish {L : GC.LEnv} {i : TypedInstr}
    (h : Runs T Γ Δ (lowerDescWith (lanesWith L) (lower L) i)
      (fun code => Hints.isEmpty i.hints ∨ code ≠ [])) : Runs T Γ Δ (lower L i) := by
  intro s hs
  obtain ⟨code, t, he, ht, hl, hr, hp⟩ := h s hs
  have ha : ∃ out, attachHintsLast T.info.remap i.hints code = .ok out := by
    unfold attachHintsLast
    split
    · exact ⟨_, rfl⟩
    next hn =>
      cases hc : code.reverse with
      | nil => exact absurd (List.reverse_eq_nil_iff.mp hc) (hp.resolve_left hn)
      | cons => exact ⟨_, rfl⟩
  obtain ⟨out, ho⟩ := ha
  refine ⟨out, t, ?_, ht, hl, hr, trivial⟩
  unfold lower at *
  rw [Total.lowerWith_lanesWith_unfold]
  simp only [ReaderT.run_bind, StateT.run_bind, he, ok_bind]
  change ((liftE (attachHintsLast T.info.remap i.hints code)).run T).run t = _
  rw [ho]
  rfl

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Lower.Structured
