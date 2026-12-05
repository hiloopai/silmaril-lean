module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Delete.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Delete.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Classify.Example.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Expand.Example.Thms

/-! # Proofs: generic deletion on three regressions -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LambdaSSA.Region (packedExitType)
open ForwardExample (QOp exitD)

local notation "PE" => packedExitType (List.ofFn exitD)

namespace DeleteExample

theorem chain_fwd : SilentFwd chainG chainR chainSilent where
  unit _ _ := rfl
  fwd s hs := by
    fin_cases s
    · cases hs
    · exact ⟨2, .unit, rfl, rfl⟩
    · exact ⟨6, .unit, rfl, rfl⟩
    · exact ⟨3, .unit, rfl, rfl⟩
    · cases hs

theorem chain_ranks : termRank chainG chainSilent 1 = 2 ∧ termRank chainG chainSilent 2 = 1 := by decide

theorem chain_order : deletionOrder chainG chainSilent = [1, 2] := by
  have h : (List.finRange 5).filter (terminates chainG chainSilent) = [1, 2] := by decide
  rw [deletionOrder, h]
  exact List.mergeSort_of_pairwise (by decide)

theorem chain_diverges : (fun s => diverges chainG chainSilent s) = ![false, false, false, true, false] := by
  funext s
  fin_cases s <;> rfl

theorem chain_entry : (chainG.classified chainSilent 3).entry = chainCls.entry := by
  simp only [FiniteCFG.classified, FiniteCFG.deleted, chain_order]
  rfl

theorem chain_block (k : Fin 5) : (chainG.classified chainSilent 3).block k = chainCls.block k := by
  simp only [FiniteCFG.classified, FiniteCFG.deleted, chain_order]
  fin_cases k <;> rfl

theorem chain_code : deletedCode chainG chainSilent 1 = some (.let₁ .unit (.br 6 .unit)) ∧
    deletedCode chainG chainSilent 2 = some (.br 6 .unit) := by
  simp only [deletedCode, FiniteCFG.deleted, chain_order]
  exact ⟨rfl, rfl⟩

theorem chain_classified :
    LetIter.LocallyNameless.Equiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil (graphTm chainG chainR)
      (graphTm (chainG.classified chainSilent 3) chainR) PE :=
  classified_equiv' chainW chain_fwd rfl

end DeleteExample

namespace ClassifyExample

theorem cyc_order : deletionOrder cycG cycSilent = [4] := by
  have h : (List.finRange 5).filter (terminates cycG cycSilent) = [4] := by decide
  rw [deletionOrder, h, List.mergeSort_singleton]

theorem cyc_cblock (k : Fin 2) :
    (cycG.classified cycSilent 2).block (![0, 2] k) = (cycFinal.block k).reindex ![0, 2] := by
  simp only [FiniteCFG.classified, FiniteCFG.deleted, cyc_order]
  fin_cases k <;> rfl

theorem cyc_centry : (cycG.classified cycSilent 2).entry = cycFinal.entry.reindex ![0, 2] := by
  simp only [FiniteCFG.classified, FiniteCFG.deleted, cyc_order]
  rfl

/-- #8156's normal form, now by the generic classifier. -/
theorem cyc_generic :
    LetIter.LocallyNameless.Equiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil (graphTm cycG cycR)
      (graphTm cycFinal finR) PE :=
  (classified_equiv' cycW cyc_fwd' (spin := 2) rfl).trans
    (embed_equiv' ![0, 2] (fun _ => rfl) finW (cycW.classified cycSilent 2 rfl) cyc_cblock cyc_centry).symm

end ClassifyExample

namespace ExpandExample

theorem norm_fwd : SilentFwd escNorm expR normSilent where
  unit _ _ := rfl
  fwd s hs := by
    fin_cases s
    · cases hs
    · exact ⟨4, .unit, rfl, rfl⟩
    · exact ⟨2, .unit, rfl, rfl⟩

theorem norm_order : deletionOrder escNorm normSilent = [1] := by
  have h : (List.finRange 3).filter (terminates escNorm normSilent) = [1] := by decide
  rw [deletionOrder, h, List.mergeSort_singleton]

theorem norm_block0 : (escNorm.classified normSilent 2).block 0 =
    .let₁ (.op .query (.inl .unit))
      (.let₁ (.bv 0) (.case (.bv 0) (.let₁ (.bv 0) (.br 4 .unit)) (.let₁ (.bv 0) (.br 2 .unit)))) := by
  simp only [FiniteCFG.classified, FiniteCFG.deleted, norm_order]
  rfl

/-- **State expansion (#8152), then the generic classifier.** -/
theorem esc_generic :
    LetIter.LocallyNameless.Equiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil (graphTm escG escR)
      (graphTm (escNorm.classified normSilent 2) expR) PE :=
  esc_expand'.trans (esc_norm'.trans (classified_equiv' normW norm_fwd rfl))

end ExpandExample

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
