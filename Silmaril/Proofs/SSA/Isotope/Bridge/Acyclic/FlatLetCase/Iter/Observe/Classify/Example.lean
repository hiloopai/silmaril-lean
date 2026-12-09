module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Classify.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Classify.Thms

/-! # Proofs: a transient row, a two-row silent cycle, and an escape -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.ClassifyExample

open ForwardExample (QOp exitD)
open LambdaSSA.Region (packedExitType)

local notation "PE" => packedExitType (List.ofFn exitD)

theorem cyc_fwd : SilentFwd cycG cycR cycSilent where
  unit _ _ := rfl
  fwd s hs := by
    fin_cases s
    · cases hs
    · exact ⟨2, .unit, rfl, rfl⟩
    · exact ⟨3, .unit, rfl, rfl⟩
    · exact ⟨2, .unit, rfl, rfl⟩
    · exact ⟨6, .unit, rfl, rfl⟩

/-- **The classification**: rows `1, 2, 3` diverge, row `4` terminates. -/
theorem cyc_diverges : (fun s => diverges cycG cycSilent s) = ![false, true, true, true, false] := by
  funext s
  fin_cases s <;> rfl

/-- The collapsed graph, with row `2` as the canonical spin. -/
abbrev cycCollapsed : FiniteCFG QOp 5 2 0 := cycG.collapseSelf (diverges cycG cycSilent) 2

theorem cyc_collapse :
    LetIter.LocallyNameless.Equiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil (graphTm cycG cycR)
      (graphTm cycCollapsed cycR) PE :=
  classify_equiv' cycW cyc_fwd (spin := 2) rfl

theorem cyc_noSelf : (4 : Fin 5) ∉ targets (cycCollapsed.block 4) := by decide

theorem cyc_block (k : Fin 2) :
    (cycCollapsed.inlineRowAll 4).block (![0, 2] k) = (cycFinal.block k).reindex ![0, 2] := by
  fin_cases k <;> rfl

/-- **The classified program.** -/
theorem cyc_classified :
    LetIter.LocallyNameless.Equiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil (graphTm cycG cycR)
      (graphTm cycFinal finR) PE :=
  cyc_collapse.trans ((inlineRowAll_equiv' (cycW.collapseSelf _ 2 rfl) 4 cyc_noSelf).trans
    (embed_equiv' ![0, 2] (fun _ => rfl) finW ((cycW.collapseSelf _ 2 rfl).inlineRowAll 4) cyc_block rfl).symm)

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.ClassifyExample
