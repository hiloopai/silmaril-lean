module

public import Silmaril.Logic.Hoare.Fragment.Classes
public import Silmaril.Logic.Hoare.Fragment.Kernel
public import Silmaril.Logic.Hoare.Transport.Institution

@[expose] public section

namespace Silmaril.Logic.Hoare.Fragment

open Typed

open Algebra

variable {P : Program} [Algebra P]

/-- Passage to semantic classes keeps the indices and assertions,
changing only the code. -/
def quotientRefinement [Lawful P] (L : HoareLogic P) [Respects L] :
    Transport.Refinement L (quotientLogic L) where
  input := id
  output := id
  code := ofCode
  pre p := p
  post q := q
  pre_mono := fun h => h
  post_mono := fun h => h
  mapPartial h := h
  mapTotal h := h

theorem quotientRefinement_exact [Lawful P] (L : HoareLogic P) [Respects L] :
    Transport.Exact (quotientRefinement L) :=
  ⟨fun h => h, fun h => h⟩

namespace Interpretation

variable (M : Interpretation P) {i j : P.Input} {o : P.Output}

/-- Raw code denotes a kernel with the matching fallthrough interfaces.
Input and output index types can be different. -/
def denote (a : P.Code i o) : (Kernel.program M.State M.Escape).Code (out i) o :=
  ⟨M.eval a⟩

/-- Evaluation translates triples exactly, even before proving that
the evaluator respects sequencing. -/
def refinement : Transport.Refinement M.logic (Kernel.semantics M.State M.Escape).logic where
  input := out
  output := id
  code := M.denote
  pre p := p
  post q := q
  pre_mono := fun h => h
  post_mono := fun h => h
  mapPartial h := h
  mapTotal h := h

theorem refinement_exact : Transport.Exact M.refinement :=
  ⟨fun h => h, fun h => h⟩

variable [Compositional M]

@[simp] theorem denote_skip (i : P.Input) :
    M.denote (skip i) = skip (P := Kernel.program M.State M.Escape) (out i) :=
  congrArg Kernel.mk (funext (Compositional.skip (M := M)))

@[simp] theorem denote_seq (a : P.Code i (out j)) (b : P.Code j o) :
    M.denote (seq a b) = seq (M.denote a) (M.denote b) :=
  congrArg Kernel.mk (funext (Compositional.seq a b))

end Interpretation

end Silmaril.Logic.Hoare.Fragment
