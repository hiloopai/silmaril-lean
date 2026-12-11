module

public import Silmaril.Logic.Lem.Indreln.Source.Positive.Thms
public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Defs

/-! # Predicate-only declarations with a fixed source interpretation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Positive
open Core Reconstruction.Expression
open Elaboration (Frame Namespace World Scope Key Entry Publication)

/-- Fixed before checking declarations. A form can inspect the
preceding frame and evaluate children at arbitrary local assignments.
It has no access to the table being installed. -/
structure Dialect (T : TypeModel) where
  forms : Frame → Namespace → (ps : List String) → Forms ps
  value : ∀ (f : Frame), f.types = T → ∀ ns ps (δ : TyEnv ps.length),
    Handler (forms f ns ps) (@Site.Value ps f.types δ)

def Dialect.ordinary (T : TypeModel) : Dialect T :=
  ⟨fun _ _ ps => Reconstruction.Expression.ordinary ps, fun _ _ _ _ _ => noForms⟩

variable {T : TypeModel}

/-- Proof-bearing input to the file compiler. Lowering must implement
the fixed dialect, and monotonicity covers the *whole* operator at
every instance. Neither a predicate table nor a fixed point is an input. -/
structure Batch (L : Dialect T) (t : Surface.Target) (w : World)
    (s : Scope) (d : Surface.Decl) (pub : Publication) where
  types : w.types = T
  targets : Surface.Targets
  ms : List Surface.Relation
  rs : List Surface.Rule
  original : d.val = .relations targets ms rs
  selected : Elaboration.selected t targets
  plain : generates ms = false
  published : pub = Adapter.publication s ms rs
  ps : List String
  rigid : ps.Nodup
  sig : Signature ps.length ms.length
  headers : ∀ i, Header (Adapter.environment s) ps (ms.get i) (sig i)
  fits : ∀ i, FitsSpec s (memberNames ms i) ⟨ps.length, predicateTypes sig i⟩
  fresh : ∀ i, w.lookup (s.key (memberNames ms i)) = none ∧ w.familyAt (s.key (memberNames ms i)) = none
  code : Handler (L.forms w.frame s.visible ps) (Site.Code w.frag)
  ok : Condition (L.forms w.frame s.visible ps) w.frag
  group : Group w s.visible ps ms rs sig (Elaboration.TypeIn s.visible ps) (L.forms w.frame s.visible ps) code
  meets : group.Meets ok
  realizes : letI := w.types; ∀ δ, Realizes w.runtime δ code ok (L.value w.frame types s.visible ps δ)
  mono : letI := w.types; ∀ δ, Monotone (Indreln.Positive.consequences w.runtime δ group.clauses)

namespace Batch
variable {L : Dialect T} {t w s d pub} (b : Batch L t w s d pub)

def key (i : Fin b.ms.length) : Key := s.key (memberNames b.ms i)

def symbol (i : Fin b.ms.length) : Entry (declarations b.sig) := ⟨_, .rel i⟩

def lookup (k : Key) : Option (Entry (declarations b.sig)) :=
  ((List.finRange b.ms.length).find? fun i => b.key i == k).map b.symbol

noncomputable def table : @Model w.types (declarations b.sig) :=
  letI := w.types
  Indreln.Positive.model w.runtime b.group.clauses b.mono

/-- Characterize the public table by the written bodies. -/
def Specifies (Y : @Model w.types (declarations b.sig)) : Prop :=
  letI := w.types
  ∀ δ i xs, Binders.applyPred (b.sig i).types (Y _ (.rel i) δ) xs = true ↔
    ∀ Z, b.group.Closed w.runtime δ (L.value w.frame b.types s.visible b.ps δ) Z → xs ∈ Z i

theorem agrees (on : w.rules.isSome) (δ : TyEnv b.ps.length) :
    letI := w.types; b.group.Agrees w.runtime δ (L.value w.frame b.types s.visible b.ps δ) b.ok :=
  ⟨w.dataLaw on, w.listsLaw on, b.realizes δ, b.meets⟩

theorem specifies (on : w.rules.isSome) : b.Specifies b.table :=
  fun δ i xs => (b.agrees on δ).member b.mono i xs

theorem specifies_unique {Y Z} (h : b.Specifies Y) (k : b.Specifies Z) : Y = Z := by
  funext ty c δ
  cases c with
  | rel i => exact applyPred_ext fun xs => (h δ i xs).trans (k δ i xs).symm

end Batch
end Silmaril.Logic.Lem.Indreln.Source.Positive
