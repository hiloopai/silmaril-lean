module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Search.Defs
public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Effectiveness.Thms
import Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.Search.Basic

public section

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda

/-- Certificate search is partial recursive on BLC words. -/
theorem partrec_haltingSearch : Partrec haltingSearch :=
  Partrec.rfind primrec_checkCertificate.to_comp.partrec

/-- The semidecider terminates exactly on closed words with a full β-normal form. -/
theorem haltingSearch_dom (word : List Bool) : (haltingSearch word).Dom ↔ WordHalts word :=
  Proofs.haltingSearch_dom word

/-- Closed-word full β-normal-form halting is recursively enumerable. -/
theorem re_halts : REPred WordHalts :=
  partrec_haltingSearch.dom_re.of_eq haltingSearch_dom

namespace Search

variable {α : Type*} {left right : α → Nat → Bool}

/-- Dovetailing two computable tests is partial recursive. -/
theorem partrec_dovetail [Primcodable α] (hl : Computable₂ left) (hr : Computable₂ right) :
    Partrec (dovetail left right) :=
  Proofs.Search.partrec_dovetail hl hr

/-- Either side's success suffices for termination, even if the other side has
no successful index. -/
theorem dovetail_dom (input : α) :
    (dovetail left right input).Dom ↔ (∃ i, left input i = true) ∨ (∃ i, right input i = true) :=
  Proofs.Search.dovetail_dom input

/-- The returned index is accepted by the side indicated in the result. -/
theorem dovetail_result {input : α} {side : Bool} {index : Nat}
    (h : (side, index) ∈ dovetail left right input) :
    (if side then right else left) input index = true :=
  Proofs.Search.dovetail_result h

/-- If either test succeeds at a stage, the search returns a result by that
stage, regardless of the other side's behavior. -/
theorem dovetail_result_le {input : α} {bound : Nat}
    (h : left input bound = true ∨ right input bound = true) :
    ∃ side index, (side, index) ∈ dovetail left right input ∧ index ≤ bound :=
  Proofs.Search.dovetail_result_le h

/-- The two-word halting search is partial recursive. -/
theorem partrec_dovetailHalting : Partrec dovetailHalting :=
  partrec_dovetail
    (primrec_checkCertificate.to_comp.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂
    (primrec_checkCertificate.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd).to₂

/-- The two-word search terminates precisely when at least one input halts. -/
theorem dovetailHalting_dom (words : List Bool × List Bool) :
    (dovetailHalting words).Dom ↔ WordHalts words.1 ∨ WordHalts words.2 := by
  rw [dovetailHalting, dovetail_dom]
  exact or_congr ⟨fun ⟨_, h⟩ => checkCertificate_sound h, checkCertificate_complete⟩
    ⟨fun ⟨_, h⟩ => checkCertificate_sound h, checkCertificate_complete⟩

end Search
end Silmaril.Calculi.BusyBeaver.BinaryLambda
