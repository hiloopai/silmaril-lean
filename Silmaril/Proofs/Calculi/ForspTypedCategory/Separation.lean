module

public import Silmaril.Calculi.ForspTypedCategory.Examples.Defs
public import Silmaril.Calculi.ForspTypedCategory.Thms

/-! # Strictness of the comparisons between observations -/

public section
namespace Silmaril.Calculi.ForspTypedCategory.Proofs

open CategoryTheory ForspTyped Examples
open Forsp.Reference (rules handler env World)

theorem partial_ne (n : Int64) :
    Partial.denote rules (Forsp.graph handler) (direct n).erase ≠
      Partial.denote rules (Forsp.graph handler) (viaPair n).erase := by
  let st : Forsp.Reference.State := ⟨env, [], {}⟩
  have first : Partial.denote rules (Forsp.graph handler) (direct n).erase st
      (.ok ⟨env, [.data n], {}⟩) := Partial.executable.mpr ⟨2, rfl⟩
  have second : Partial.denote rules (Forsp.graph handler) (viaPair n).erase st
      (.ok ⟨env, [.data n], { fresh := 2 }⟩) := Partial.executable.mpr ⟨7, rfl⟩
  intro eq
  rw [eq] at first
  cases Partial.unique first second

theorem shadow_agree (n m : Int64) :
    Agree history ((shadow n).act ((), ())) ((shadow m).act ((), ())) := by
  refine ⟨?_, rfl⟩
  intro name ty r
  cases r with
  | here => rfl
  | there ne r =>
    cases r with
    | here => exact (ne rfl).elim
    | there _ r => cases r

theorem shadow_ne {n m : Int64} (hne : n ≠ m) :
    forgetCode.map (shadow n) ≠ forgetCode.map (shadow m) := by
  intro eq
  have h := congrFun ((forgetCode_eq _ _).mp eq) ((), ())
  exact hne (congrArg (fun x : history.Space => x.1.2.1) h)

end Silmaril.Calculi.ForspTypedCategory.Proofs
