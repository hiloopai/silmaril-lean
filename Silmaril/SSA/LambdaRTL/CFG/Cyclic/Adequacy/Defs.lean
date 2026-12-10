module

public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Comparison.Defs

/-!
# Simultaneous block equations for named cyclic λRTL and λSSA

An unknown is the meaning of a block body in an environment. The right
hand side interprets the straight-line region compositionally. Its terminal
jump either returns a result or names another unknown. The chosen Elgot
solution interprets the entry. These definitions use neither the transfer
machine (`run`, `runSSA`) nor a translation to the other language.
-/

@[expose] public section
namespace Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy

open Silmaril.Elgot

universe u
variable {V K F α : Type u} {M : Type u → Type u}

/-- One unknown of the recursive system. The entry also has a body. -/
abbrev Call (V K F α : Type u) := Body V K F × (V → α)

variable [DecidableEq V] [DecidableEq K]

/-- A mutable internal jump installs the parameter in the *outgoing* store.
An external jump retains the entire store. -/
def rtlRoute (bs : List (K × Block V K F)) (t : Transfer V K α) :
    Transfer V K α ⊕ Call V K F α :=
  match bs.lookup t.1 with
  | none => .inl t
  | some b => .inr (b.body, upd t.2.2 b.param t.2.1)

/-- A lexical block starts with the *captured* input and the incoming
parameter. Both lookups use the first matching label. -/
def ssaRoute (bs : List (K × Block V K F)) (input : V → α) (t : K × α) :
    (K × α) ⊕ Call V K F α :=
  match bs.lookup t.1 with
  | none => .inl t
  | some b => .inr (b.body, upd input b.param t.2)

variable [Monad M]

def rtlSystem (m : Model F M α) (bs : List (K × Block V K F)) (a : Call V K F α) :
    M (Transfer V K α ⊕ Call V K F α) :=
  rtlRoute bs <$> a.1.toRegion.evalRTL m a.2

def ssaSystem (m : Model F M α) (bs : List (K × Block V K F)) (input : V → α)
    (a : Call V K F α) : M ((K × α) ⊕ Call V K F α) :=
  ssaRoute bs input <$> a.1.toRegion.evalSSA m a.2

variable [Iterate M]

/-- Mutable Kleisli denotation before hiding the final register file. -/
def denoteRTL (m : Model F M α) (g : CFG V K F) (σ : V → α) : M (Transfer V K α) :=
  iter (rtlSystem m g.blocks) (g.entry, σ)

/-- Lexical Kleisli denotation with the initial environment in scope at
every label. It is defined even without packet closure. -/
def denoteSSA (m : Model F M α) (g : CFG V K F) (ρ : V → α) : M (K × α) :=
  iter (ssaSystem m g.blocks ρ) (g.entry, ρ)

end Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy
