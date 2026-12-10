module

public import Silmaril.Raw.SSA.Isotope.Morphism.IterSSASemantics
public import Silmaril.Raw.SSA.Isotope.Morphism.CaseIter.Operational
public import Silmaril.Raw.SSA.Isotope.Morphism.SeqCase.Operational

/-!
# Operational interface to the let-family CPS compiler

This header collects the native `Eval` judgments, the `SeqCase` and
`CaseIter` embeddings and their `embed_eval_iff` theorems, and the
`IterSSA.compile_eval` and `IterSSA.compile_return_eval` simulations.
The source terms may have both named free variables and positional binders.
-/
