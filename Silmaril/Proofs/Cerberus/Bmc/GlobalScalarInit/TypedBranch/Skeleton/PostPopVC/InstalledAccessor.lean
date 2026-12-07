module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Installed.Defs

public section

namespace Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.InstalledAccessor

open Silmaril.Logic.Smt (SE)
open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch
open Skeleton.PostPopVC.TypedOr
open Installed
open Replay (loadedSort loadedDenote intDenote)
open GuardBinding.Semantics (Valuation Loaded Value)

private theorem loaded_scalar (v : Valuation) (m : Replay.Model) (n : String) (h : symbol n = true) :
    loadedDenote (scalarModel v m) (scalar loadedSort n) = v.loaded (smtName n) := by
  simp [loadedDenote, scalarModel, scalar, fromScalar, scalarName, h]

private theorem realized_loaded (v : Valuation) (m : Replay.Model) (n : String) (h : symbol n = true) :
    loadedDenote (realize v m) (scalar loadedSort n) = v.loaded (smtName n) :=
  loaded_scalar v m n h

private theorem realized_integer (v : Valuation) (m : Replay.Model) (n : String) (h : symbol n = true) :
    intDenote (realize v m) (scalar intSort n) = v.int (smtName n) := by
  simp [intDenote,realize,projectInt,scalarModel,scalar,fromScalar,scalarName,h]

private theorem realized_ctor (v : Valuation) (m : Replay.Model) (z : Int) :
    loadedDenote (realize v m) (specified z) = .specified z := by
  simp [specified,loadedDenote,intDenote,integerLiteral,intSort]

private theorem getInt_eval (v : Valuation) (m : Replay.Model) (x : SE) :
    intDenote (realize v m) (getInt x) = v.field (loadedDenote (scalarModel v m) x) := by
  simp [intDenote,realize,getInt,projectInt,intSort]

theorem accessor_agrees (v : Valuation) (m : Replay.Model) (s : Slice)
    (name : symbol s.loaded = true) :
    GuardBinding.Semantics.observe v (lowerGet s) =
      some (.int (intDenote (realize v m) (getInt (scalar loadedSort s.loaded)))) := by
  rw [getInt_eval, loaded_scalar v m _ name]
  simp [GuardBinding.Semantics.observe,GuardBinding.Semantics.eval,GuardBinding.parseSort,
    Valuation.constant,lowerGet,lowerLoaded,smtLoaded]

theorem read_agrees (v : Valuation) (m : Replay.Model) (s : Slice)
    (names : symbol s.loaded = true ∧ symbol s.read = true) :
    Replay.eval (realize v m) (readTerm s) ↔ GuardBinding.Semantics.observe v (lowerReadTerm s) = some (.bool true) := by
  let l := v.loaded (smtName s.loaded)
  let n := v.int (smtName s.read)
  have projection : intDenote (realize v m) (getInt (scalar loadedSort s.loaded)) = v.field l :=
    (getInt_eval v m _).trans (congrArg v.field (loaded_scalar v m _ names.1))
  let r := realize v m
  have lr : Replay.eval r (readTerm s) ↔ ¬ l.isSpecified = true ∨ (l.isSpecified = true ∧ n = v.field l) := by
    change ((¬ (loadedDenote r (scalar loadedSort s.loaded)).isSpecified = true) ∨
      ((((loadedDenote r (scalar loadedSort s.loaded)).isSpecified = true) ∧
       ((intDenote r (scalar intSort s.read) = intDenote r (getInt (scalar loadedSort s.loaded))) ∧ True)) ∨ False)) ↔ _
    rw [realized_loaded v m _ names.1, realized_integer v m _ names.2, projection]
    simp [l,n]
  rw [lr]
  simp [GuardBinding.Semantics.observe,GuardBinding.Semantics.eval,GuardBinding.parseSort,
    Valuation.constant, Value.asBool,lowerReadTerm, lowerTest, lowerGet, lowerRead, lowerLoaded,smtLoaded,l,n]

theorem binding_agrees (v : Valuation) (m : Replay.Model) (s : Slice) (name : symbol s.loaded = true) :
    Replay.eval (realize v m) (bindingTerm s) ↔
      GuardBinding.Semantics.observe v (lowerBindingTerm s) = some (.bool true) := by
  change loadedDenote (realize v m) (scalar loadedSort s.loaded) = loadedDenote (realize v m) (specified s.payload) ↔ _
  rw [realized_loaded v m _ name, realized_ctor v m _]
  simp [GuardBinding.Semantics.observe,GuardBinding.Semantics.eval,GuardBinding.parseSort,
    Valuation.constant, GuardBinding.Semantics.evalCtor,lowerBindingTerm,lowerLoaded,lowerInt,smtLoaded]

theorem slice_inputs {p : LinkedPacket} (b : Binding p) (v : Valuation) (m : Replay.Model)
    (read : GuardBinding.Semantics.observe v (lowerReadTerm b.slice) = some (.bool true))
    (binding : GuardBinding.Semantics.observe v (lowerBindingTerm b.slice) = some (.bool true)) :
    SliceInputs p (realize v m) := by
  intro i k t slot hk ht
  rcases slot with rfl | rfl
  · change p.roots[167]? = some k at hk
    rw [b.readRoot] at hk
    cases hk
    rw [b.readMeaning] at ht
    cases ht
    exact (read_agrees v m b.slice b.names).mpr read
  · change p.roots[169]? = some k at hk
    rw [b.bindingRoot] at hk
    cases hk
    rw [b.bindingMeaning] at ht
    cases ht
    exact (binding_agrees v m b.slice b.names.1).mpr binding

theorem slice_agrees {p : LinkedPacket} (b : Binding p) (v : Valuation) (m : Replay.Model) :
    SliceInputs p (realize v m) ↔
      GuardBinding.Semantics.observe v (lowerReadTerm b.slice) = some (.bool true) ∧
      GuardBinding.Semantics.observe v (lowerBindingTerm b.slice) = some (.bool true) := by
  constructor
  · intro h
    exact ⟨(read_agrees v m b.slice b.names).mp
      (h 167 b.readRef _ (.inl rfl) b.readRoot b.readMeaning),
      (binding_agrees v m b.slice b.names.1).mp
      (h 169 b.bindingRef _ (.inr rfl) b.bindingRoot b.bindingMeaning)⟩
  · rintro ⟨hr,hb⟩
    exact slice_inputs b v m hr hb

theorem read_payload {p : LinkedPacket} (b : Binding p) (v : Valuation) (m : Replay.Model)
    (inputs : SliceInputs p (realize v m)) :
    v.int (smtName b.slice.read) = b.slice.payload ∧
    intDenote (realize v m) (getInt (scalar loadedSort b.slice.loaded)) = b.slice.payload ∧
    intDenote (realize v m) (getInt (specified b.slice.payload)) = b.slice.payload := by
  have hb := inputs 169 b.bindingRef (bindingTerm b.slice) (.inr rfl) b.bindingRoot b.bindingMeaning
  change loadedDenote (realize v m) (scalar loadedSort b.slice.loaded) =
    loadedDenote (realize v m) (specified b.slice.payload) at hb
  rw [realized_loaded v m _ b.names.1, realized_ctor] at hb
  have hr := (read_agrees v m b.slice b.names).mp
    (inputs 167 b.readRef (readTerm b.slice) (.inl rfl) b.readRoot b.readMeaning)
  refine ⟨?_,?_,?_⟩
  · simpa [GuardBinding.Semantics.observe,GuardBinding.Semantics.eval,GuardBinding.parseSort,
      Valuation.constant, Valuation.field, Value.asBool,lowerReadTerm,lowerTest,lowerGet,
      lowerRead,lowerLoaded,smtLoaded,hb,Loaded.isSpecified] using hr
  · rw [getInt_eval, loaded_scalar v m _ b.names.1, hb]
    rfl
  · rw [getInt_eval]
    simp [specified,loadedDenote,intDenote,integerLiteral,intSort,Valuation.field]

end Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.InstalledAccessor
