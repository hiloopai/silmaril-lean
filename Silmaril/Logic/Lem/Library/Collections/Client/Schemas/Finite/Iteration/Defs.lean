module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Laws.Thms
public import Silmaril.Logic.Lem.Library.Collections.Sets.Iteration.Core.Thms
public import Silmaril.Logic.Lem.Recursion.Iteration.Retained
public import Silmaril.Logic.Lem.Recursion.Iteration.Sets.Defs
public import Silmaril.Logic.Lem.Recursion.Iteration.Thms

/-! # The stopping and update operations of an installed Set iteration -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Iteration
open Core Elaboration
open Recursion.Iteration (Kind InstalledFor Kernel Loop)
open Standard.VerifiedTargets.Emitted.Comparison (Match)

variable {w : World}

abbrev State (w : World) (δ : TyEnv 1) := @Val 1 w.types δ Pred
abbrev Program (k : Kind) (w : World) := InstalledFor k w (Recursion.Iteration.Sets.key k) .bool Pred

def subsetBody (s : Symbol w .subset) : Body w.frag Op.subset.profile.lower :=
  .lam (.app (inst s) (.var 0))

abbrev Subset (s : Symbol w .subset) := Match ["Set","subset"] (subsetBody s)

def kernel {s : Symbol w .subset} (i : Subset s) (u : Symbol w .union) : Kernel w.frag .bool Pred :=
  let fx : Term w.frag (Recursion.Iteration.inputs .bool Pred) Pred := .app (.var 1) (.var 0)
  ⟨lem_app% (Term.global ⟨_, i.sym, Ty.param⟩) [.var 2, fx, .var 0],
   lem_app% (inst u) [.var 2, fx, .var 0]⟩

def closes {a : Ty 1} (x : Term w.frag (Recursion.Iteration.inputs .bool Pred) a) :
    Body w.frag ⟨1, .arr .bool (.arr (Pred.arr Pred) (Pred.arr a))⟩ :=
  .lam (.lam (.lam x))

def loop {k} (z : Program k w) (δ : TyEnv 1) (d : Bool) (f : State w δ → State w δ) :=
  @Kernel.loop _ _ .bool Pred w.types w.runtime δ d f z.kernel

/-- The curried symbol is fixed by the retained installation. Neither
law may assume a particular dictionary, type argument or transformer. -/
structure Checked (k : Kind) (h : Carriers w.types) where
  program : Program k w
  stop : ∀ δ d f x, (loop program δ d f).stop x = h.subset δ (f x) x
  next : ∀ δ d f x, (loop program δ d f).next x = Binary.union.value h δ (f x) x

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Iteration
