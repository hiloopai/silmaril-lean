module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Logical.Defs
import Silmaril.Calculi.BusyBeaver.BinaryLambda.Compiler.Unary.Thms
import Silmaril.Calculi.BusyBeaver.BinaryLambda.Search.Thms
import Silmaril.Calculi.BusyBeaver.BinaryLambda.Thms
import Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.Logical.Words
import Mathlib.Computability.Halting

public section

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.Logical.Proofs

open Nat.Partrec (Code)

theorem exists_churchDomain_code (word : List Bool) :
    ∃ c : Code, ∀ n, (c.eval n).Dom ↔ ChurchDomain word n := by
  have hApply : Computable (applyChurch word) :=
    applyChurch_computable.comp (Computable.const word) Computable.id
  have hSearch := (partrec_haltingSearch.comp hApply).map (Computable.const (0 : Nat)).to₂
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hSearch)
  exact ⟨c, fun n => by simpa [hc, ChurchDomain] using haltingSearch_dom (applyChurch word n)⟩

private theorem compileUnary_valid (c : Code) : ValidWord (encode (Compiler.compileUnary c)) :=
  ⟨_, decode_encode _, Compiler.compileUnary_closed c⟩

private theorem compileUnary_domain (c : Code) (n : Nat) :
    (c.eval n).Dom ↔ ChurchDomain (encode (Compiler.compileUnary c)) n :=
  (Compiler.compileUnary_exact c n).trans (churchDomain_encode _ _).symm

theorem rice_domain {p : List Bool → Prop} (hExt : DomainExtensional p)
    {test : List Bool → Bool} (hComp : Computable test)
    (hSpec : ∀ word, ValidWord word → (test word = true ↔ p word))
    {left right : List Bool} (hLeft : ValidWord left) (hRight : ValidWord right) :
    p left ↔ p right := by
  let codes : Set Code := {c | p (encode (Compiler.compileUnary c))}
  have hCodeComp : ComputablePred (fun c => c ∈ codes) :=
    ComputablePred.computable_iff.mpr ⟨_, hComp.comp Compiler.compileUnary_computable,
      funext fun c => propext (hSpec _ (compileUnary_valid c)).symm⟩
  have hCodeExt (c d : Code) (hEq : c.eval = d.eval) : c ∈ codes ↔ d ∈ codes := by
    refine hExt _ _ (compileUnary_valid c) (compileUnary_valid d) (fun n => ?_)
    rw [← compileUnary_domain, ← compileUnary_domain, hEq]
  have hConstant (c d : Code) : c ∈ codes ↔ d ∈ codes := by
    rcases (ComputablePred.rice₂ codes hCodeExt).mp hCodeComp with hEmpty | hAll
    · simp [hEmpty]
    · simp [hAll]
  have transfer (word : List Bool) (hWord : ValidWord word) : ∃ c : Code, p word ↔ c ∈ codes := by
    obtain ⟨c, hc⟩ := exists_churchDomain_code word
    refine ⟨c, hExt _ _ hWord (compileUnary_valid c) (fun n => ?_)⟩
    exact (hc n).symm.trans (compileUnary_domain c n)
  obtain ⟨c, hc⟩ := transfer left hLeft
  obtain ⟨d, hd⟩ := transfer right hRight
  exact hc.trans ((hConstant c d).trans hd.symm)

end Silmaril.Calculi.BusyBeaver.BinaryLambda.Logical.Proofs
