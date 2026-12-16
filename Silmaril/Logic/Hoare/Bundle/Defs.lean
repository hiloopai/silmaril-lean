module

public import Silmaril.Logic.Hoare.Implementation.Defs
public import Silmaril.Logic.Hoare.Transport.Category

/-! # Keyed families of Hoare judgments

Keys can be public names, admitted slots or members of a function bag.
Each sentence keeps its own interface indices, assertions and progress policy.
-/

@[expose] public section

namespace Silmaril.Logic.Hoare.Bundle

open Typed Transport Implementation Fragment

/-- Certify exactly the requested entries. No judgment about unlisted code is implicit. -/
class Valid {K : Type*} {S : System} (entries : K → Sentence S) : Prop where
  get : ∀ k, (entries k).Valid

variable {K C A B : Type*}

/-- Common case of a total call at each key. The keys need not be distinct code bodies. -/
def calls (L : HoareLogic (Program.plain C)) (code : K → C)
    (pre : K → L.Pre ()) (post : K → L.Post () ()) : K → Sentence (System.of L) :=
  fun k => ⟨true, pre k, code k, post k⟩

/-- Interpret a pure function as a single ordinary return, even if its value is an error. -/
abbrev functions (A B : Type*) :=
  Execution.plain fun (f : A → B) a => Behavior.done (f a)

/-- An unresolved entry faults before invoking any code. An ordinary return
of the selected code (including a parser's rejection) stays an ordinary return. -/
abbrev optional (M : Execution (Program.plain C)) :=
  Execution.plain fun (entry : Option C) x =>
    match entry with
    | none => Behavior.trap
    | some c => M.run c x

end Silmaril.Logic.Hoare.Bundle
