module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Prune.Thms

/-! # The classified and pruned graph

For a graph in #8156's forwarding form, with a spin chosen by `hspin`:
- `Witness.classifiedAny`: the typing witness of `g.classified silent spin`.
  If `spin` diverges, it is #8167's `Witness.classified`. Otherwise nothing
  diverges, and the classification is the deletion
  (`classified_eq_deleted'`).
- `FiniteCFG.pruned`: the classified graph restricted to the retained rows.
  The proofs that its targets are retained come from the classification
  (`classified_keep_entry'`, `classified_keep_block'`).
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

variable {α Φ : Type} [HasTy Φ (Ty α)] {n exits : Nat} {g : FiniteCFG Φ n exits 0} {R : Fin n → Ty α}
  {D : Fin exits → Ty α} {silent : Fin n → Bool}

/-- The classified graph's typing witness, with the spin only when needed. -/
noncomputable def Witness.classifiedAny (w : Witness g BoundCtx.nil R D) (hF : SilentFwd g R silent) (spin : Fin n)
    (hspin : ∀ c, diverges g silent c = true → diverges g silent spin = true) :
    Witness (g.classified silent spin) BoundCtx.nil R D :=
  if hs : diverges g silent spin = true then w.classified silent spin (hF.unit spin (diverges_silent' g silent hs))
  else
    cast (congrArg (fun G => Witness G BoundCtx.nil R D) (classified_eq_deleted' (spin := spin) fun c => by
        cases hc : diverges g silent c
        · rfl
        · exact absurd (hspin c hc) hs).symm)
      (w.inlineRowsAll (deletionOrder g silent))

/-- **The classified graph, pruned to its retained rows.** -/
def _root_.Silmaril.Isotope.LambdaSSA.FiniteCFG.pruned (g : FiniteCFG Φ n exits 0) (silent : Fin n → Bool) (spin : Fin n) (hF : SilentFwd g R silent)
    (hspin : ∀ c, diverges g silent c = true → diverges g silent spin = true) :
    FiniteCFG Φ (keptRows (retained g silent spin)).length exits 0 :=
  (g.classified silent spin).prune (retained g silent spin) (classified_keep_entry' hF hspin)
    fun k => classified_keep_block' hF hspin _ (keep_keptEmb _ k)

/-- The pruned graph's typing witness. -/
noncomputable def Witness.pruned (w : Witness g BoundCtx.nil R D) (hF : SilentFwd g R silent) (spin : Fin n)
    (hspin : ∀ c, diverges g silent c = true → diverges g silent spin = true) :
    Witness (g.pruned silent spin hF hspin) BoundCtx.nil (fun k => R (keptEmb (retained g silent spin) k)) D :=
  (w.classifiedAny hF spin hspin).prune (retained g silent spin) _ _

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
