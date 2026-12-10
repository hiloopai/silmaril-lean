module

public import Silmaril.Logic.Isabelle.Logics.FOL.Comparison.Thms
public import Silmaril.Logic.Isabelle.Logics.LK0.Completeness.Thms
public import Silmaril.Logic.Isabelle.Logics.LK.Defs

/-! # LK is conservative over LK0 on description-free first-order end sequents -/

public section

namespace Silmaril.Logic.Isabelle.Logics.LK

open Consequence.FirstOrder
open LK0.FirstOrder (seq)

/-- Any native context, parameter scope, function symbols, equality and quantifiers. -/
theorem nd_derives_iff (j : ND.Seq LK0.signature) :
    (ND.system LK0.signature).derives [] j ↔ system.derives [] (LK0.Native.judgment j) :=
  ⟨fun d => of_lk0 (LK0.of_nd d), fun d => ND.complete j fun M => (LK0.Native.validIn M j).mp
    (Consequence.DerivationSystem.derives_soundFor locallySound _ _ d M (by simp [Consequence.listSat]))⟩

theorem nd_iff_pure (j : ND.Seq LK0.signature) :
    (ND.system LK0.signature).derives [] j ↔
      (logic.{0} axioms).Derives Ground.signature ∅ (sentence (LK0.Native.judgment j)) :=
  (nd_derives_iff j).trans (Ground.derives_empty_iff system code _)

theorem fol_iff_pure (j : ND.Seq LK0.signature) :
    (logic.{0} FOL.axioms).Derives Ground.signature ∅ (FOL.sentence (FOL.Seq.ofUFOL j)) ↔
      (logic.{0} axioms).Derives Ground.signature ∅ (sentence (LK0.Native.judgment j)) :=
  (Ground.derives_empty_iff FOL.system FOL.code _).symm.trans
    ((FOL.derives_ofUFOL_iff [] j).trans (nd_iff_pure j))

variable {k : ℕ} (h e : List (LK0.Formula k)) (ho : LK0.Native.ordinary (LK0.Native.assertion h e))

include ho in
/-- Only the end sequent is restricted. Neither intermediate calculus is restricted. -/
theorem lk0_iff : LK0.proves [] h e ↔ system.derives [] (seq [] h e) :=
  ⟨of_lk0, fun d => (LK0.proves_iff_valid h e ho).mpr (fun M =>
    Consequence.DerivationSystem.derives_soundFor locallySound _ _ d M (by simp [Consequence.listSat]))⟩

include ho in
theorem lk0_iff_pure :
    (logic.{0} LK0.axioms).Derives Ground.signature ∅ (sentence (seq [] h e)) ↔
      (logic.{0} axioms).Derives Ground.signature ∅ (sentence (seq [] h e)) :=
  (Ground.derives_empty_iff LK0.FirstOrder.system code _).symm.trans
    ((lk0_iff h e ho).trans (Ground.derives_empty_iff system code _))

include ho in
theorem pure_iff_valid :
    (logic.{0} axioms).Derives Ground.signature ∅ (sentence (seq [] h e)) ↔
      ∀ M, sat M (seq [] h e) :=
  (Ground.derives_empty_iff system code _).symm.trans
    ((lk0_iff h e ho).symm.trans (LK0.proves_iff_valid h e ho))

theorem pure_iff_readSequent :
    (logic.{0} axioms).Derives Ground.signature ∅ (sentence (seq [] h e)) ↔
      (ND.system LK0.signature).derives [] (LK0.Native.readSequent h e ho) :=
  (lk0_iff_pure h e ho).symm.trans (LK0.pure_iff_readSequent h e ho)

end Silmaril.Logic.Isabelle.Logics.LK
