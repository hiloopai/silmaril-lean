module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Run.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Packing.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Observe.Defs
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Run

/-! # The compiled LetIter loop runs exactly as the original cyclic flat graph

`runTm_graphTm`: for every raw interaction primitive `instr` (typed or not,
choice-induced or not), every runtime environment and every finite flat graph
`g` (any number of blocks, including zero; back edges, self loops and captured
variables allowed; no typing, ranking or unfolding certificate), the raw run of
the compiled LetIter program `graphTm g R` equals the run of the original
erased region `g.erase` under `Interaction.region`, which uses the actual
interaction-tree iterator, followed by packing the outward exit
(`packedExitValue label value`).

Trees are weak interaction trees, so this equality is weak bisimilarity. It
therefore preserves completed returns, pending calls, the full visible
behavior of infinite runs, and silent divergence alike. `obs_runTm_graphTm`
records the consequence for the typed finite histories `RawChoice.obs` of
choice-induced primitives (the observation convention of #6959/#6962).

Proof: one shared step lemma. For every block input `p`, the compiled loop
body at the packed state `packIn p` (block `p.1`'s code, weakened past the
dispatch binders, after the case tree on the packed state) equals the native
block step followed by packing (`Sum.map packOut packIn`). That lemma is lifted
through the actual iterators by `iterate_uniformity` with the pure state map
`packIn`, and by `iterate_naturality` for the exits. Neither loop is unrolled.

This is a preservation statement between one graph and its compilation. It is
not a criterion comparing two different programs. In particular it does not
claim that equal raw trees characterize validity; #6964 refutes that.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LambdaSSA.Semantics (Env)
open LambdaSSA.Semantics.Interaction (Primitive term region)
open LambdaSSA.Region (packedExitValue)

variable {F : Type → Type} {Φ α : Type} (instr : Primitive F Φ α)

/-- On LetCase terms, the LetIter interpreter is the λSSA term interpreter of
the erasure. -/
theorem runTm_embed {n : Nat} (env : Env α) (t : LetCase.LocallyNameless.Tm Empty Φ n) :
    runTm instr env (Morphism.CaseIter.embed t) = term instr env (Morphism.CaseSSA.erase t) :=
  Run.runTm_embed instr env t

theorem runTm_graphTm {τ : Type} [TypeFormers τ] [HasTy Φ τ] {blocks exits c : Nat}
    (g : FiniteCFG Φ blocks exits c) (R : Fin blocks → τ) (env : Env α) :
    runTm instr env (graphTm g R) =
      region instr env g.erase >>= fun out => pure (packedExitValue out.1 out.2) :=
  runTm_graphTm_proof instr g R env

open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom choicePrimitive obs) in
/-- Typed finite histories under a choice-induced primitive coincide. -/
theorem obs_runTm_graphTm {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] (pe : ε)
    (ch : LetCase.Structural.Finite.Stop.PureAtom.Choice α Φ) (A : Ty α) {blocks exits c : Nat}
    (g : FiniteCFG Φ blocks exits c) (R : Fin blocks → Ty α) (env : Env (RAtom α Φ)) :
    obs A (runTm (choicePrimitive pe ch) env (graphTm g R)) =
      obs A ((region (choicePrimitive pe ch) env g.erase >>= fun out => pure (packedExitValue out.1 out.2) :
        Silmaril.Elgot.ITree.Tree (LambdaSSA.Semantics.Interaction.Event Φ (RAtom α Φ))
          (Silmaril.Isotope.Value (RAtom α Φ)))) := by
  rw [runTm_graphTm]

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
