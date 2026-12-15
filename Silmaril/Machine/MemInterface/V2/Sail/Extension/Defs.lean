module

public import Silmaril.Machine.MemInterface.V2.Restrict.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.Control.Defs

/-!
# Adding typed requests to a Sail memory interface

The two handlers share one state. Either may inspect or change it. Memory
and API observations have disjoint tags. Restriction keeps the whole state
and the independent environment relation.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Extension

open CategoryTheory
open Control (Handler)

variable {I A : Interface.{0, 0}} {T E F S : Type}

/-- Add requests without changing the reply type of any request. -/
abbrev sum (I A : Interface.{0, 0}) : Interface.{0, 0} where
  Cmd := I.Cmd ⊕ A.Cmd
  Reply := Sum.elim I.Reply A.Reply

/-- Embed the original memory vocabulary. -/
def inl (I A : Interface.{0, 0}) : Interface.Hom I (sum I A) :=
  ⟨Sum.inl, fun _ r => r⟩

/-- Embed the extra API. -/
def inr (I A : Interface.{0, 0}) : Interface.Hom A (sum I A) :=
  ⟨Sum.inr, fun _ r => r⟩

/-- Answer a request with its own handler and tag the resulting event. -/
def handler (H : Handler I T E S) (K : Handler A T F S) :
    Handler (sum I A) T (E ⊕ F) S
  | t, .inl c, r, .inl e, s, s' => H t c r e s s'
  | t, .inr c, r, .inr f, s, s' => K t c r f s s'
  | _, _, _, _, _, _ => False

/-- The two relations consumed by `Control.Program.run`. Initial states
and completion tests are supplied by the caller. -/
structure Model (I : Interface.{0, 0}) (T E : Type) : Type 1 where
  State : Type
  handle : Handler I T E State
  env : State → State → Prop

/-- Forward simulation preserving the thread, request, reply and event.
Independent environment ticks must also be simulated. -/
structure Model.Hom (M N : Model I T E) where
  fn : M.State → N.State
  handles : ∀ {t c r e s s'}, M.handle t c r e s s' → N.handle t c r e (fn s) (fn s')
  steps : ∀ {s s'}, M.env s s' → N.env (fn s) (fn s')

instance : Category.{0} (Model I T E) where
  Hom := Model.Hom
  id _ := ⟨id, fun h => h, fun h => h⟩
  comp f g := ⟨g.fn ∘ f.fn, fun h => g.handles (f.handles h), fun h => g.steps (f.steps h)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Carry an auxiliary state unchanged through memory and environment steps.
The extra handler of an extension may update either component. -/
def frame (M : Model I T E) (X : Type) : Model I T E where
  State := M.State × X
  handle t c r e s s' := M.handle t c r e s.1 s'.1 ∧ s.2 = s'.2
  env s s' := M.env s.1 s'.1 ∧ s.2 = s'.2

/-- Drop the passive component when comparing memory runs. -/
def frameProj (M : Model I T E) (X : Type) : frame M X ⟶ M :=
  ⟨Prod.fst, fun h => h.1, fun h => h.1⟩

/-- Embed memory at a fixed auxiliary state. -/
def frameLift (M : Model I T E) {X : Type} (x : X) : M ⟶ frame M X :=
  ⟨fun s => (s, x), fun h => ⟨h, rfl⟩, fun h => ⟨h, rfl⟩⟩

/-- A model with a second family of requests on the very same state. -/
structure Extended (I A : Interface.{0, 0}) (T E F : Type) : Type 1 where
  base : Model I T E
  extra : Handler A T F base.State

/-- Use the existing Sail scheduler with both request families. -/
def Extended.handle (X : Extended I A T E F) : Handler (sum I A) T (E ⊕ F) X.base.State :=
  handler X.base.handle X.extra

/-- The same state map must simulate both handlers. -/
structure Extended.Hom (X Y : Extended I A T E F) where
  base : X.base ⟶ Y.base
  extra : ∀ {t c r f s s'}, X.extra t c r f s s' → Y.extra t c r f (base.fn s) (base.fn s')

instance : Category.{0} (Extended I A T E F) where
  Hom := Extended.Hom
  id X := ⟨𝟙 X.base, fun h => h⟩
  comp f g := ⟨f.base ≫ g.base, fun h => g.extra (f.extra h)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Forget the API vocabulary and its simulation obligation. No state,
environment step or memory response is discarded. -/
def forget (I A : Interface.{0, 0}) (T E F : Type) :
    Extended I A T E F ⥤ Model I T E where
  obj X := X.base
  map f := f.base
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Canonical section. All new requests are disabled. -/
def disabled (I A : Interface.{0, 0}) (T E F : Type) :
    Model I T E ⥤ Extended I A T E F where
  obj M := ⟨M, fun _ _ _ _ _ _ => False⟩
  map f := ⟨f, fun h => h⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Restriction in the original category of total deterministic models. -/
def forgetStep (I A : Interface.{0, 0}) :
    StepCat.StepModel (sum I A) ⥤ StepCat.StepModel I :=
  StepCat.restrictFunctor (inl I A)

/-- A total step model needs a reply even when the API has no implementation.
Given one reply per command, a section can return it and preserve the state. -/
def defaultStep (I A : Interface.{0, 0}) (reply : (a : A.Cmd) → A.Reply a) :
    StepCat.StepModel I ⥤ StepCat.StepModel (sum I A) where
  obj M := {
    State := M.State
    step s c := match c with
      | .inl c => M.step s c
      | .inr a => (reply a, s) }
  map f := ⟨f.fn, fun s c => by cases c with
    | inl c => exact f.comm s c
    | inr a => rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Restriction in the original category of monadic implementations. -/
def forgetImpl (I A : Interface.{0, 0}) :
    MonadImpl.MonadImpl (sum I A) ⥤ MonadImpl.MonadImpl I :=
  MonadImpl.restrictFunctor (inl I A)

/-- Regard a memory handler as producing only left-tagged observations. -/
def tag (F : Type) (H : Handler I T E S) : Handler I T (E ⊕ F) S
  | t, c, r, .inl e, s, s' => H t c r e s s'
  | _, _, _, .inr _, _, _ => False

/-- Preserve thread identities, private ticks and environment ticks. -/
def embedTick (F : Type) : Control.Tick T E → Control.Tick T (E ⊕ F)
  | .silent t => .silent t
  | .effect t e => .effect t (.inl e)
  | .env => .env

/-- Keep memory events. Interpret each API event by a finite word, possibly empty. -/
def expand (emit : F → List E) (es : List (E ⊕ F)) : List E :=
  es.flatMap (Sum.elim (fun e => [e]) emit)

/-- Overapproximate the control graph by guessing API replies in private
steps. This forgets enabling conditions, including whether a thread is blocked. -/
def hide {Q : Type} (P : Control.Program (sum I A) T Q) : Control.Program I T Q where
  silent q t q' := P.silent q t q' ∨ ∃ a r, P.issue q t (.inr a) r q'
  issue q t c r q' := P.issue q t (.inl c) r q'

end Silmaril.Machine.MemInterface.V2.Sail.Extension
