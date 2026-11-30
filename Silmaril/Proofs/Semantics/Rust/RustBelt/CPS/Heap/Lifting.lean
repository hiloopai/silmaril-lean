module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Heap.Thms

import Iris.ProgramLogic.Lifting

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Heap

open Silmaril.Semantics.Rust.RustBelt.CPS
open Silmaril.Semantics.Rust.RustBelt.Operational (Location)
open Iris Iris.BI Iris.ProgramLogic

variable {GF : BundledGFunctors} [LRustG GF]
local bi (IProp GF)

theorem wp_alloc (E : CoPset) {size : Int} (positive : 0 < size) :
    ⊢ WP (Expr.alloc (.lit (.int size))) @ E {{ w,
      ∃ l : Location, ⌜w = .lit (.loc l)⌝ ∗
        freeable l 1 size.toNat ∗ mapstoVec l 1 (List.replicate size.toNat (.lit .poison)) }} := by
  iapply wp_lift_atomic_step (show (Expr.alloc (.lit (.int size))).toValue = none from rfl)
  iintro %σ %_ %_ %_ %_ Hσ
  ihave %finite := Silmaril.Semantics.Rust.RustBelt.CPS.heapCtx_finite σ $$ Hσ
  imodintro
  isplit
  · ipureintro
    obtain ⟨l, step⟩ := alloc_fresh finite positive
    exact ⟨[], .lit (.loc l), σ.initMem l size, [],
      EctxLanguage.primStep_of_baseStep ⟨rfl, step⟩⟩
  inext
  iintro %_ %_ %_ %step -
  have subredex : EctxLanguage.SubredexesAreValues (Expr.alloc (.lit (.int size))) := by
    apply EctxItemLanguage.subredexes_are_values
    intro frame expr he
    change Expr.alloc (.lit (.int size)) = frame.fill expr at he
    cases frame <;> simp [ContextItem.fill] at he
    subst expr
    rfl
  obtain ⟨_, head⟩ := EctxLanguage.baseStep_of_primStep step subredex
  cases head with
  | control h => cases h
  | alloc hsize fresh =>
    have npos : 0 < size.toNat := by omega
    have hcast : (size.toNat : Int) = size := by omega
    have update := Silmaril.Semantics.Rust.RustBelt.CPS.heap_alloc (GF := GF) npos fresh
    rw [hcast] at update
    imod update $$ Hσ with ⟨Hσ, Hf, Hvec⟩
    imodintro
    isplitl [Hσ]
    · isimp only [stateInterp, irisGS]
      iunfold Heap.initMem at Hσ
      iexact Hσ
    · isplitl [Hf Hvec]
      · rename_i l
        iexists (Value.lit (.loc l))
        isplit
        · ipureintro; rfl
        iexists l
        isplit
        · ipureintro; rfl
        iframe
      · simp only [Iris.Algebra.BigOpL.bigOpL_nil]
        itrivial

theorem wp_free (E : CoPset) (l : Location) (vs : List Value) :
    mapstoVec (GF := GF) l 1 vs ∗ freeable l 1 vs.length ⊢
      WP (Expr.free (.lit (.int vs.length)) (.lit (.loc l))) @ E {{ w, ⌜w = .lit .poison⌝ }} := by
  iintro ⟨Hvec, Hfree⟩
  iapply wp_lift_atomic_step (show (Expr.free (.lit (.int vs.length)) (.lit (.loc l))).toValue = none from rfl)
  iintro %σ %_ %_ %_ %_ Hσ
  imod Silmaril.Semantics.Rust.RustBelt.CPS.heap_free vs $$ [$Hσ $Hvec $Hfree] with ⟨%hpos, %hdom, Hσ⟩
  imodintro
  isplit
  · ipureintro
    refine ⟨[], .lit .poison, σ.freeMem l vs.length, [], EctxLanguage.primStep_of_baseStep ⟨rfl, ?_⟩⟩
    exact .free (by omega) hdom
  inext
  iintro %_ %_ %_ %step -
  have subredex : EctxLanguage.SubredexesAreValues
      (Expr.free (.lit (.int vs.length)) (.lit (.loc l))) := by
    apply EctxItemLanguage.subredexes_are_values
    intro frame expr he
    change Expr.free (.lit (.int vs.length)) (.lit (.loc l)) = frame.fill expr at he
    cases frame <;> simp [ContextItem.fill] at he
    · rw [← he.1]
      rfl
    · rw [← he.2]
      rfl
  obtain ⟨_, head⟩ := EctxLanguage.baseStep_of_primStep step subredex
  cases head with
  | control h => cases h
  | free =>
    imodintro
    isplitl [Hσ]
    · isimp only [stateInterp, irisGS]
      iunfold Heap.freeMem at Hσ
      iexact Hσ
    · isplit
      · iexists (Value.lit .poison)
        ipureintro
        exact ⟨rfl, rfl⟩
      · simp only [Iris.Algebra.BigOpL.bigOpL_nil]
        itrivial

theorem wp_free_later (E : CoPset) (l : Location) (vs : List Value) :
    (▷ mapstoVec (GF := GF) l 1 vs) ∗ (▷ freeable l 1 vs.length) ⊢
      WP (Expr.free (.lit (.int vs.length)) (.lit (.loc l))) @ E {{ w, ⌜w = .lit .poison⌝ }} := by
  iintro ⟨Hvec, Hfree⟩
  iapply fupd_wp
  imod Hvec with Hvec
  imod Hfree with Hfree
  imodintro
  iapply wp_free E l vs $$ [$Hvec $Hfree]

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Heap
