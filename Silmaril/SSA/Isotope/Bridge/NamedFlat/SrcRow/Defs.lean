module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Rows.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OpenRow.Defs
public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Captures.Defs

/-! # Source RTL row certificates

**A source row** (`SrcRow`) is written RTL block syntax for a chain of
one-request segments:
- `last β`: a one-request block body `x := f(a); β'`, where `β'` is
  call-free and ends in jumps or ordered exits;
- `cons r f a p M v rest`: the body `r := f(a); p := v; rest`. That is, one
  request, then a local move `p := v` that hands the next segment its state
  `p`. The intermediate state type `M` is stated explicitly.

`SrcRow.body` is the RTL body, and `depth` counts the `cons` segments.

**The source check** (`SrcRow.wf C param`) is a Boolean, checked on source
syntax alone. For every `cons`:
- the request result `r`, the state `p` and the current parameter are not
  captures, so capture registers are never written or shadowed;
- the rest reads only its state `p` and the captures `C`
  (`rest.body.toRegion.fv ⊆ insert p C`).

For `last`, the body is one-request (`CFG.Body.oneRequest`).
`SrcRow.EnumStates` says every intermediate state type is an enumeration.

**Typed elaboration** (`SrcRow.toORow`). This elaborates each segment with
the capture-exposing names (`captureNames`) and type-checks it with
`Body.check?`. A segment's state `p` becomes the newest variable of the next
segment. The captures stay the oldest slots: they form the register context
lifted under the binders. The result is #8104's open row certificate
`ORowChain`.

`inferD` and `Body.check?` synthesize exact derivations for the operand
fragment produced by the elaborator: variables, `unit`, pairs and
primitive applications.
-/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase
open SSA.FiniteSum (append)

section Typing

variable {α Φ : Type} [HasTy Φ (Ty α)] [DecidableEq α]

/-- Synthesize an exact derivation for variables, `unit`, pairs and primitive applications. -/
def inferD : {n : Nat} → (γ : BoundCtx (Ty α) n) → (t : LetCase.LocallyNameless.Tm Empty Φ n) →
    Option (Σ A : Ty α, LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) γ t A)
  | _, _, .bv _ => some ⟨_, .bv⟩
  | _, _, .unit => some ⟨_, .unit⟩
  | _, γ, .pair a b =>
      match inferD γ a, inferD γ b with
      | some ⟨_, da⟩, some ⟨_, db⟩ => some ⟨_, .pair da db⟩
      | _, _ => none
  | _, γ, .op f a =>
      match inferD γ a with
      | some ⟨A, da⟩ => if h : A = instrSrc f then some ⟨_, .op (h ▸ da)⟩ else none
      | none => none
  | _, _, _ => none

/-- **Type-check flat code**, producing its exact typing. -/
def Body.check? {labels : Nat} (L : Fin labels → Ty α) :
    {n : Nat} → (γ : BoundCtx (Ty α) n) → (f : LambdaSSA.Flat Φ labels n) → Option (Body Φ L γ f)
  | _, γ, .br i a =>
      match inferD γ a with
      | some ⟨A, da⟩ => if h : A = L i then some (.br i ⟨a, h ▸ da⟩) else none
      | none => none
  | _, γ, .let₁ a t =>
      match inferD γ a with
      | some ⟨A, da⟩ => (Body.check? L (γ.snoc A) t).map (.let₁ ⟨a, da⟩)
      | none => none
  | _, γ, .let₂ a t =>
      match inferD γ a with
      | some ⟨.product A B, da⟩ => (Body.check? L ((γ.snoc A).snoc B) t).map (.let₂ ⟨a, da⟩)
      | _ => none
  | _, γ, .case e l r =>
      match inferD γ e with
      | some ⟨.coprod A B, de⟩ =>
          match Body.check? L (γ.snoc A) l, Body.check? L (γ.snoc B) r with
          | some bl, some br => some (.case ⟨e, de⟩ bl br)
          | _, _ => none
      | _ => none

end Typing

universe v w

variable (V K : Type w) (F : Type v) (α : Type)

/-- **A source row**: a chain of one-request RTL segments joined by local moves. -/
inductive SrcRow : Type (max v w)
  | last (β : CFG.Body V K F)
  | cons (r : V) (f : F) (a : Val V) (p : V) (M : Ty α) (v : Val V) (rest : SrcRow)

variable {V K F α}

namespace SrcRow

/-- The RTL block body. -/
def body : SrcRow V K F α → CFG.Body V K F
  | last β => β
  | cons r f a p _ v rest => .let1 r (.app f a) (.let1 p (.val v) rest.body)

/-- The pending splits. -/
def depth : SrcRow V K F α → Nat
  | last _ => 0
  | cons _ _ _ _ _ _ rest => rest.depth + 1

/-- Every intermediate state type is an enumeration. -/
def EnumStates : SrcRow V K F α → Prop
  | last _ => True
  | cons _ _ _ _ M _ rest => IsEnum M ∧ rest.EnumStates

variable [DecidableEq V]

/-- **The source check**, on RTL syntax: one-request segments, captures never
written or shadowed, and each continuation reads only its state and the captures. -/
def wf (C : Finset V) (param : V) : SrcRow V K F α → Bool
  | last β => β.oneRequest
  | cons r _ _ p _ _ rest =>
      decide (r ∉ C) && decide (p ∉ C) && decide (param ∉ C) &&
        decide (rest.body.toRegion.fv ⊆ insert p C) && rest.wf C p

section Elab

variable {Φ : Type} [HasTy Φ (Ty α)] [DecidableEq α] {c exits blocks : Nat}

/-- **Typed elaboration** into an open row certificate (#8104). -/
def toORow (index : K → Option (Fin (blocks + exits))) (captures : Fin c → V) (β : BoundCtx (Ty α) c)
    (R : Fin blocks → Ty α) (D : Fin exits → Ty α) :
    (param : V) → (A : Ty α) → SrcRow V K Φ α → Option (ORowChain Φ β R D A)
  | param, A, last b =>
      (NamedFlat.body index (captureNames captures param) b).bind fun f =>
        (Body.check? (append R D) (β.snoc A) f).map ORowChain.last
  | param, A, cons r f a p M v rest =>
      match value (captureNames captures param) a, value (bindName (captureNames captures param) r) v with
      | some a', some v' =>
          match Body.check? (append ![M] D) (β.snoc A)
              (.let₁ (.op f a') (.br (0 : Fin (1 + exits)) v') : LambdaSSA.Flat Φ (1 + exits) (c + 1)),
            toORow index captures β R D p M rest with
          | some w, some o => some (.cons M w o)
          | _, _ => none
      | _, _ => none

end Elab

end SrcRow

end Silmaril.Isotope.Bridge.NamedFlat
