module

public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.SmallStep.Defs
public import Silmaril.Semantics.NondeterministicTrace.Interpretation.Thms

/-!
# Finite primitive paths and least block solutions

The operational interpretation collects paths in the single-request
machine. The denotation solves the simultaneous **block** equations
in a complete lattice. Neither interpretation calls the transfer machine
or the other interpretation.
-/

@[expose] public section
namespace Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Paths

open Silmaril.Elgot SmallStep Silmaril.Semantics.NondeterministicTrace

universe u
variable {V K F α W R : Type u} {M : Type u → Type u}
  [DecidableEq V] [DecidableEq K] [Monoid W] [Monad M] [Iterate M]
  (E : TraceView M W) (m : Model F M α) (g : CFG V K F)

def rtlPaths (σ : V → α) (π : Transfer V K α → R) : E.Observations R :=
  E.paths (tick m (resume (mutable g.blocks π))) (.exec (g.entry, σ))

def ssaPaths (ρ : V → α) : E.Observations (K × α) :=
  E.paths (tick m (resume (lexical g.blocks ρ))) (.exec (g.entry, ρ))

def rtlLeast (σ : V → α) (π : Transfer V K α → R) : E.Observations R :=
  E.least (rtlOutputs m g.blocks π) (g.entry, σ)

def ssaLeast (ρ : V → α) : E.Observations (K × α) :=
  E.least (ssaSystem m g.blocks ρ) (g.entry, ρ)

end Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Paths
