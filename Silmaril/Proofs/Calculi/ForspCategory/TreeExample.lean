module

public import Silmaril.Calculi.ForspCategory.Examples.Defs
public import Silmaril.Calculi.ForspCategory.TreeInstitution.Thms

public section
namespace Silmaril.Calculi.ForspCategory.Examples.Proofs

open Forsp

theorem open_quote_literal {A : Signature} (M : Model A) (d : A.D) :
    M.openSat (.eq (Program.quote (.data d)) (literal A d)) := by
  change M.openArrow _ = M.openArrow _
  unfold Model.openArrow
  rw [rename_quote]
  funext r
  cases r with
  | error _ => rfl
  | ok st =>
    rw [openTree_ok, openTree_ok]
    let v : Obj M.S M.D M.P := .data (M.names.map.data d)
    let next : ListResult M.S M.D M.P M.W :=
      .more ⟨.code .nil, { st with stack := v :: st.stack }, []⟩
    trans ForspITree.residual M.rules next
    · exact ForspITree.silent_step .quote
    · exact (ForspITree.silent_step (.literal rfl)).symm

end Silmaril.Calculi.ForspCategory.Examples.Proofs
