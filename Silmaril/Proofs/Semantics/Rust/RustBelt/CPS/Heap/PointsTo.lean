module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Heap.Defs
public import Iris.BI.Lib.Fractional

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Heap

open Silmaril.Semantics.Rust.RustBelt.CPS
open Silmaril.Semantics.Rust.RustBelt.Operational (Location LockState)
open Iris Iris.BI Iris.Algebra Iris.ORA Iris.Std Iris.Std.PartialMap Auth
open scoped Silmaril.Semantics.Rust.RustBelt.CPS

variable {GF : BundledGFunctors} [LRustG GF]
local bi (IProp GF)

theorem mapstoState_timeless (l : Location) (q : Qp) (lock : LockState) (v : Value) :
    Timeless (mapstoState (GF := GF) l q lock v) := by
  unfold mapstoState
  infer_instance

theorem mapstoVec_timeless (l : Location) (q : Qp) (vs : List Value) :
    Timeless (mapstoVec (GF := GF) l q vs) := by
  induction vs generalizing l with
  | nil => change Timeless (iprop(True) : IProp GF); infer_instance
  | cons v vs ih =>
    letI : Timeless (mapsto (GF := GF) l q v) := mapstoState_timeless l q (.rst 0) v
    letI := ih (l.shift 1)
    change Timeless (iprop(mapsto l q v ∗ mapstoVec (l.shift 1) q vs) : IProp GF)
    infer_instance

theorem freeable_timeless (l : Location) (q : Qp) (n : Nat) :
    Timeless (freeable (GF := GF) l q n) := by
  unfold freeable
  infer_instance

theorem mapsto_fractional (l : Location) (v : Value) :
    Fractional (fun q => mapsto (GF := GF) l q v) where
  fractional p q := by
    unfold mapsto mapstoState
    rw [← iOwn_op.to_eq, ← frag_op, Heap.singleton_op_singleton]
    have combine : cellResource p ⟨.rst 0, v⟩ • cellResource q ⟨.rst 0, v⟩ =
        cellResource (p + q) ⟨.rst 0, v⟩ := by
      change (((p + q, Csum.inr 0), toAgree (DiscreteO.mk v) • toAgree (DiscreteO.mk v)) :
        CellResource) = _
      rw [Agree.idemp]
      rfl
    rw [combine]
    exact .rfl

theorem mapstoVec_fractional (l : Location) (vs : List Value) :
    Fractional (fun q => mapstoVec (GF := GF) l q vs) where
  fractional p q := by
    induction vs generalizing l with
    | nil =>
      change (iprop(True) : IProp GF) ⊣⊢ True ∗ True
      constructor
      · itrivial
      · itrivial
    | cons v vs ih =>
      simp only [mapstoVec]
      exact (sep_congr ((mapsto_fractional l v).fractional p q) (ih (l.shift 1))).trans
        sep_sep_sep_comm

theorem mapsto_agree (l : Location) (p q : Qp) (v w : Value) :
    mapsto (GF := GF) l p v ∗ mapsto l q w ⊢ ⌜v = w⌝ := by
  unfold mapsto mapstoState
  iintro ⟨Hv, Hw⟩
  icases iOwn_cmraValid_op $$ [$Hv $Hw] with %valid
  rw [← frag_op, frag_valid, Heap.singleton_op_singleton, Heap.singleton_valid_iff] at valid
  have agree : ✓ (toAgree (DiscreteO.mk v) • toAgree (DiscreteO.mk w)) := valid.2
  ipureintro
  exact DiscreteO.eqv_inj (Agree.toAgree_inj (Agree.op_inv agree))

theorem mapstoVec_op (l : Location) (p q : Qp) {vs ws : List Value}
    (length_eq : vs.length = ws.length) :
    mapstoVec (GF := GF) l p vs ∗ mapstoVec l q ws ⊣⊢
      ⌜vs = ws⌝ ∧ mapstoVec l (p + q) vs := by
  constructor
  · induction vs generalizing l ws with
    | nil =>
      have h : ws = [] := List.length_eq_zero_iff.mp length_eq.symm
      subst ws
      iintro -
      isplit
      · ipureintro; rfl
      · simp only [mapstoVec]
        itrivial
    | cons v vs ih =>
      cases ws with
      | nil => simp at length_eq
      | cons w ws =>
        simp only [List.length_cons, Nat.succ.injEq] at length_eq
        simp only [mapstoVec]
        iintro ⟨⟨Hv, Hvs⟩, ⟨Hw, Hws⟩⟩
        ihave %heq := mapsto_agree l p q v w $$ [$Hv $Hw]
        subst w
        icases ih (l.shift 1) length_eq $$ [$Hvs $Hws] with ⟨%heq, Hvs⟩
        subst ws
        isplit
        · ipureintro; rfl
        · iframe Hvs
          iapply ((mapsto_fractional l v).fractional p q).mpr
          iframe
  · iintro ⟨%heq, H⟩
    subst ws
    iapply ((mapstoVec_fractional l vs).fractional p q).mp $$ H

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Heap
