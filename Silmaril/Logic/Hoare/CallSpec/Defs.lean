module

public import Silmaril.Semantics.CallSpec.Defs
public import Silmaril.Logic.Hoare.Bundle.Defs
public import Silmaril.Logic.Hoare.Implementation.Selection

/-! # Total functions as typed Hoare programs -/

@[expose] public section

namespace Silmaril.Logic.Hoare.CallSpec

open Typed Implementation

universe u v

/-- Arguments and results can include snapshots, traces or status codes. -/
abbrev functions := Program.of (fun (A : Type u) (B : Type v) => A → B)

/-- Exactly one returning observation. Reindex with `Selection.logic`
when a language is defined by evaluation into total functions. -/
abbrev execution : Execution functions.{u, v} where
  Input A := A
  Exit _ B := B
  eval {A B} f a := (Bundle.functions A B).run f a

/-- Members of a single bundle may have different argument and result types. -/
def sentence {A : Type u} {B : Type v} (s : Semantics.CallSpec.Spec A B) (f : A → B) :
    Transport.Sentence (Transport.System.of execution.{u, v}.logic) :=
  ⟨true, {a | s.pre a}, f, s.post⟩

/-- Homogeneous families can also use the plain bundle resolution and frame rules. -/
abbrev entries {K A B : Type*} (code : K → A → B)
    (contracts : K → Semantics.CallSpec.Spec A B) :=
  Bundle.calls (Bundle.functions A B).logic code (fun k => {a | (contracts k).pre a})
    (fun k => (contracts k).post)

end Silmaril.Logic.Hoare.CallSpec
