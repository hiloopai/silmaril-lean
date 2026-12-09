module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi95Supplement.Defs
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Thms

public section
namespace Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Pnvi95Supplement

open Silmaril.Logic.Smt (SE)
open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr
open Replay
open Scoped.Pnvi95Supplement

private theorem exactEval {ns : Array Node} {m : Model} {n : Nat} {t : SE}
    (term : meaning ns n = some t) (h : Holds ns m n) : eval m t := by
  obtain ⟨u,hu,v⟩ := h
  rw [term] at hu
  cases hu
  exact v

private theorem addressCongr (m : Model) (x y : SE) (h : pnviDenote m x = pnviDenote m y) :
    pnviAddrDenote m (pnviGetAddrTerm x) = pnviAddrDenote m (pnviGetAddrTerm y) := by
  change (match pnviDenote m x with
    | .allocated _ a => a | .null => m.pnviNullAddress | .fn => m.pnviFnAddress) =
    (match pnviDenote m y with
    | .allocated _ a => a | .null => m.pnviNullAddress | .fn => m.pnviFnAddress)
  rw [h]

theorem reconstruct103 (m : Model) {r : Scoped.Result} {checkedWire full sidecar : ByteArray}
    (l : Attached r checkedWire full sidecar) (h : InputsOn r.packet m [.slot 172]) : Holds r.terms m 8099 := by
  have e := h (.slot 172) (by simp) 633 input172 l.slot172 l.input633
  change pnviDenote m namedPointer = pnviDenote m constructed at e
  refine ⟨_,l.term103,?_⟩
  change (pnviAddrDenote m eventAddress = pnviAddrDenote m (pnviGetAddrTerm constructed)) ↔
    (pnviAddrDenote m eventAddress = pnviAddrDenote m (pnviGetAddrTerm namedPointer))
  rw [addressCongr m namedPointer constructed e]

theorem reconstruct104 (m : Model) {r : Scoped.Result} {checkedWire full sidecar : ByteArray}
    (l : Attached r checkedWire full sidecar) (h : InputsOn r.packet m [.slot 173]) : Holds r.terms m 8101 := by
  have e := h (.slot 173) (by simp) 634 input173 l.slot173 l.input634
  change pnviDenote m Scoped.Pnvi94.aliasTerm = pnviDenote m namedPointer at e
  refine ⟨_,l.term104,?_⟩
  change (pnviAddrDenote m eventAddress = pnviAddrDenote m (pnviGetAddrTerm namedPointer)) ↔
    (pnviAddrDenote m eventAddress = pnviAddrDenote m pivot)
  rw [show pivot = pnviGetAddrTerm Scoped.Pnvi94.aliasTerm from rfl, addressCongr m _ _ e]

theorem computed97 {r : Scoped.Result} {checkedWire full sidecar : ByteArray}
    (l : Attached r checkedWire full sidecar) : sources97 r = some [.slot 406,.slot 172,.slot 173] := by
  unfold sources97
  rw [l.row102,l.earlier.row105,l.earlier.row106]
  rfl

theorem computed95 {r : Scoped.Result} {checkedWire full sidecar : ByteArray}
    (l : Attached r checkedWire full sidecar) : sources95 r = some [.slot 406,.slot 172,.slot 173] := by
  unfold sources95
  rw [l.earlier.row96,computed97 l]
  rfl

theorem reconstruct97 {dag asserted checkedWire full sidecar : ByteArray} {r : Scoped.Result} {m : Model}
    (h : Scoped.validate dag asserted checkedWire = some r) (l : Attached r checkedWire full sidecar)
    {support : List Asserted.Source} (hs : sources97 r = some support)
    (inputs : InputsOn r.packet m support) : Holds r.terms m 8090 := by
  rw [computed97 l] at hs
  obtain rfl := Option.some.inj hs.symm
  have input102 : InputsOn r.packet m [.slot 406] := fun s hs =>
    inputs s (by rw [List.mem_singleton.mp hs]; simp)
  have input103 : InputsOn r.packet m [.slot 172] := fun s hs =>
    inputs s (by rw [List.mem_singleton.mp hs]; simp)
  have input104 : InputsOn r.packet m [.slot 173] := fun s hs =>
    inputs s (by rw [List.mem_singleton.mp hs]; simp)
  have h102 := exactEval l.term102 (Scoped.validate_row h l.row102 (fun _ e => nomatch e) input102)
  have h103 := exactEval l.term103 (reconstruct103 m l input103)
  have h104 := exactEval l.term104 (reconstruct104 m l input104)
  have h105 := exactEval l.term105 (Scoped.validate_row (m := m) h l.earlier.row105 (fun _ e => nomatch e)
    (fun _ e => nomatch e))
  have h106 := exactEval l.term106 (Scoped.validate_row (m := m) h l.earlier.row106 (fun _ e => nomatch e)
    (fun _ e => nomatch e))
  change eval m (compares constructed) ↔ eval m (compares namedPointer) at h103
  change eval m (compares namedPointer) ↔ eval m (compares Scoped.Pnvi94.aliasTerm) at h104
  have h101 := h103.mp h102
  have h100 := h104.mp h101
  change pnviAddrDenote m eventAddress = pnviAddrDenote m pivot at h100
  change pnviAddrDenote m pivot = pnviAddrDenote m (pnviAddrTerm (pnviIndexTerm pivot)) at h105
  have h99 := h100.trans h105
  have h98 : intDenote m (pnviIndexTerm eventAddress) =
      intDenote m (pnviIndexTerm (pnviAddrTerm (pnviIndexTerm pivot))) := h99
  change intDenote m (pnviIndexTerm (pnviAddrTerm (pnviIndexTerm pivot))) = intDenote m (pnviIndexTerm pivot) at h106
  exact ⟨_,l.term97,h98.trans h106⟩

theorem reconstruct95 {dag asserted checkedWire full sidecar : ByteArray} {r : Scoped.Result} {m : Model}
    (h : Scoped.validate dag asserted checkedWire = some r) (l : Attached r checkedWire full sidecar)
    {support : List Asserted.Source} (hs : sources95 r = some support)
    (inputs : InputsOn r.packet m support) : Holds r.terms m 8087 := by
  rw [computed95 l] at hs
  obtain rfl := Option.some.inj hs.symm
  have h97 := exactEval l.term97 (reconstruct97 h l (computed97 l) inputs)
  have h96 := exactEval l.term96 (Scoped.validate_row (m := m) h l.earlier.row96 (fun _ e => nomatch e)
    (fun _ e => nomatch e))
  change ¬ eval m step97 ∨ eval m step95 ∨ False at h96
  refine ⟨_,l.term95,?_⟩
  rcases h96 with n | y | f
  · exact False.elim (n h97)
  · exact y
  · exact False.elim f

end Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Pnvi95Supplement
