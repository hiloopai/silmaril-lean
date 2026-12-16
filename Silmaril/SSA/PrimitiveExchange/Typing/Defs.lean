module

public import Silmaril.SSA.PrimitiveExchange.Loop.Defs

/-! Set effects (§1.5) for Neel Krishnaswami's sequential rule commute-regions. -/

@[expose] public section

namespace SSA.PrimitiveExchange

open Ref

inductive Generator
  | act (k : Op) | exhale | inhale | observe | new | par

/-- Nonblocking real actions. Read-only and deterministic attributes
are assigned according to the step semantics. -/
def attr : Generator → Fx
  | .act k => ⟨k = .read ∧ model.ReadOnly k, model.Deterministic k, True⟩
  | .exhale | .new => .detNb
  | .observe => .one
  | .inhale | .par => .none

/-- All pairs of real actions are declared independent. Neither effect may
contain a ghost or parallel generator. -/
def Independent (p q : Set Generator) : Prop :=
  p ⊆ Set.range Generator.act ∧ q ⊆ Set.range Generator.act

def grade (c : Cmd) : Set Generator := {Generator.act (.cmd c)}

noncomputable def effects : EffAlg model where
  E _ := Set Generator
  one := ∅
  seq := (· ∪ ·)
  join := (· ∪ ·)
  star := id
  act k _ := {Generator.act k}
  inhale := {.inhale}
  exhale := {.exhale}
  observe := {.observe}
  new := {.new}
  par := {.par}
  wk := id
  le _ := (· ⊆ ·)
  pred π s := ∀ g ∈ s, (attr g).has π
  pred_seq _ _ _ h := ⟨fun _ hg => h _ (.inl hg), fun _ hg => h _ (.inr hg)⟩
  pred_join _ _ _ h := ⟨fun _ hg => h _ (.inl hg), fun _ hg => h _ (.inr hg)⟩
  pred_star _ _ h := h
  pred_wk _ _ h := h
  pred_le _ _ _ _ sub h := fun _ hg => h _ (sub hg)
  ro_act k _ h := (h (.act k) rfl).2
  det_act k _ h := h (.act k) rfl
  not_inhale π h := Fx.not_has_none π (h .inhale rfl)
  not_ro_exhale h := h .exhale rfl
  not_ro_new h := h .new rfl
  not_par π h := Fx.not_has_none π (h .par rfl)

end SSA.PrimitiveExchange
