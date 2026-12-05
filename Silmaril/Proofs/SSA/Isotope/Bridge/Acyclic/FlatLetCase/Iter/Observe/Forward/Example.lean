module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Forward.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Forward.Thms

/-! # Proofs: a visible reply routed through a silent row -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.ForwardExample

open LambdaSSA.Region (packedExitType)

local notation "PE" => packedExitType (List.ofFn exitD)

theorem fwdG_silent : ¬ Silent fwdG 0 ∧ Silent fwdG 1 ∧ ¬ Silent fwdG 2 := by
  unfold Silent
  decide

theorem fwdG_noSelf : (1 : Fin 3) ∉ targets (fwdG.block 1) := by decide

theorem fwdG_dead : (1 : Fin 3) ∉ targets (fwdG.inlineRowAll 1).entry ∧
    ∀ k, (1 : Fin 3) ∉ targets ((fwdG.inlineRowAll 1).block k) :=
  inlineRowAll_dead' 1 fwdG_noSelf

theorem fwdG_block (k : Fin 2) : (fwdG.inlineRowAll 1).block (keep k) = (fwdSmall.block k).reindex keep := by
  fin_cases k <;> rfl

theorem fwdG_entry : (fwdG.inlineRowAll 1).entry = fwdSmall.entry.reindex keep := rfl

/-- **The silent row is eliminated**, natively. -/
theorem fwdG_small :
    LetIter.LocallyNameless.Equiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil (graphTm fwdG fwdR)
      (graphTm fwdSmall smallR) PE :=
  (inlineRowAll_equiv' fwdW 1 fwdG_noSelf).trans
    (embed_equiv' keep (fun k => by fin_cases k <;> rfl) smallW (fwdW.inlineRowAll 1) fwdG_block fwdG_entry).symm

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.ForwardExample
