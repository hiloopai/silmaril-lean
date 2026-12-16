module

public import Mathlib.Order.Basic

/-!
# Typed programs and Hoare judgments

The semantic logic, the proof relation, and representability of weakest
preconditions are separate. No syntax, operational model or decidability
assumption is built into these interfaces.
-/

@[expose] public section

namespace Silmaril.Logic.Hoare.Typed

universe u v w a b k

/-- A family of programs with typed inputs and outputs. The two
indices can describe different kinds of contexts. -/
structure Program where
  Input : Type u
  Output : Type v
  Code : Input → Output → Type w

/-- Use an existing indexed syntax without changing its constructors. -/
abbrev Program.of {I : Type u} {O : Type v} (C : I → O → Type w) : Program :=
  ⟨I, O, C⟩

/-- A single program type is a family with one pair of indices. -/
abbrev Program.plain (Prog : Type w) : Program :=
  Program.of (fun (_ _ : Unit) => Prog)

variable (P : Program.{u, v, w})

/-- The postcondition may depend on the input context, e.g. to mention
immutable inputs. Orders mean entailment. A semantic model specifies
demonic partial correctness with its safety policy, and an additional
all-path termination and progress condition. -/
structure HoareLogic where
  Pre : P.Input → Type a
  Post : P.Input → P.Output → Type b
  [preOrder : ∀ i, Preorder (Pre i)]
  [postOrder : ∀ i o, Preorder (Post i o)]
  partialValid : ∀ {i o}, Pre i → P.Code i o → Post i o → Prop
  must : ∀ {i o}, Pre i → P.Code i o → Prop

attribute [instance] HoareLogic.preOrder HoareLogic.postOrder

/-- Register a logic for an existing syntax. The key can be a model
value, a mode or a type. No global choice of logic for a type is made. -/
class HasHoareLogic {K : Sort k} (key : K) where
  logic : HoareLogic.{u, v, w, a, b} P

abbrev logicFor {K : Sort k} (key : K) [h : HasHoareLogic P key] :=
  match h with | ⟨L⟩ => L

variable {P} (logic : HoareLogic.{u, v, w, a, b} P)

def PartialCorrectness {i o} (pre : logic.Pre i) (prog : P.Code i o)
    (post : logic.Post i o) : Prop :=
  logic.partialValid pre prog post

def TotalCorrectness {i o} (pre : logic.Pre i) (prog : P.Code i o)
    (post : logic.Post i o) : Prop :=
  PartialCorrectness logic pre prog post ∧ logic.must pre prog

/-- A derivation need not coincide with validity. No proof search or
relative completeness is assumed. -/
structure ProofSystem where
  partialDeriv : ∀ {i o}, logic.Pre i → P.Code i o → logic.Post i o → Prop
  totalDeriv : ∀ {i o}, logic.Pre i → P.Code i o → logic.Post i o → Prop

class Sound {logic : HoareLogic P} (D : ProofSystem logic) : Prop where
  partial_sound : ∀ {i o pre} {prog : P.Code i o} {post},
    D.partialDeriv pre prog post → PartialCorrectness logic pre prog post
  total_sound : ∀ {i o pre} {prog : P.Code i o} {post},
    D.totalDeriv pre prog post → TotalCorrectness logic pre prog post

/-- Optional because some postcondition languages have side conditions
on weakening, such as finite support of the enlarged predicate. -/
class PostMono : Prop where
  mono : ∀ {i o pre} {prog : P.Code i o} {q r},
    PartialCorrectness logic pre prog q → q ≤ r → PartialCorrectness logic pre prog r

/-- Representability in the chosen assertion language of the largest
safe, liberal precondition. -/
class WLP where
  wlp : ∀ {i o}, P.Code i o → logic.Post i o → logic.Pre i
  spec : ∀ {i o} (pre : logic.Pre i) (prog : P.Code i o) (post : logic.Post i o),
    PartialCorrectness logic pre prog post ↔ pre ≤ wlp prog post

/-- Independently representable total weakest precondition. -/
class WP where
  wp : ∀ {i o}, P.Code i o → logic.Post i o → logic.Pre i
  spec : ∀ {i o} (pre : logic.Pre i) (prog : P.Code i o) (post : logic.Post i o),
    TotalCorrectness logic pre prog post ↔ pre ≤ wp prog post

/-- Select the logic explicitly. The representability witness is inferred. -/
abbrev wlp [WLP logic] {i o} (prog : P.Code i o) (post : logic.Post i o) : logic.Pre i :=
  WLP.wlp (logic := logic) prog post

abbrev wp [WP logic] {i o} (prog : P.Code i o) (post : logic.Post i o) : logic.Pre i :=
  WP.wp (logic := logic) prog post

/-! Unindexed code has no type arguments from which Lean could infer the
unit indices. These abbreviations supply both explicitly. -/

namespace Plain

abbrev logicFor (Prog : Type w) {K : Sort k} (key : K)
    [HasHoareLogic (Program.plain Prog) key] :=
  Typed.logicFor (Program.plain Prog) key

variable {Prog : Type w} (L : HoareLogic (Program.plain Prog))

abbrev PartialCorrectness := Typed.PartialCorrectness L (i := ()) (o := ())
abbrev TotalCorrectness := Typed.TotalCorrectness L (i := ()) (o := ())
abbrev wlp [WLP L] := Typed.wlp L (i := ()) (o := ())
abbrev wp [WP L] := Typed.wp L (i := ()) (o := ())

end Plain

end Silmaril.Logic.Hoare.Typed
