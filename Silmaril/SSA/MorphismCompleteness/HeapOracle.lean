module

public import Silmaril.SSA.MorphismCompleteness.Thms
public import Silmaril.SSA.AllocationFreshness.Thms
public import Silmaril.SSA.RestrictiveExits.Sequential.Thms

import Silmaril.Proofs.SSA.MorphismCompleteness.HeapOracle

/-!
# The typing premise of Neel Krishnaswami's (Ext) on the standard heap

New consequences of the allocation bound and the sequential S8 theorem.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace Silmaril.SSA.MorphismCompleteness

open _root_.SSA Ref Std AllocationFreshness
open AssertionCompleteness (realize)
open HeapTypicality (effects)
open Conservativity.Sequential (embed)
open RestrictiveExits.Sequential (Admits)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}
    {E : EffAlg (model N)} {sg : Specs (model N)} {L : LTyR (model N) Γ l}
    {P : Assn (model N) Γ} {r s : Reg sig Γ l}

/-- S8's specification-based backwards calculation, applied independently to
both programs, gives the exact extra conditions on a valid real equation. -/
theorem standard_iff :
    ExtReg (specs N) (effects N) L (embed (model N) r) (embed (model N) s) P ↔
      (∃ B, Admits (specs N) B L (embed (model N) r) P) ∧
      (∃ B, Admits (specs N) B L (embed (model N) s) P) ∧
      EqReg L (embed (model N) r) (embed (model N) s) P :=
  Proofs.standard_iff

/-- A single typing suffices if there is already an unrefined equation.
Here S8 even gives the original derivation without (Ext). -/
theorem standard_of_LEqv (eq : LEqv r s) (d : Typed (specs N) E L (embed (model N) r) P) :
    ExtReg (specs N) (effects N) L (embed (model N) r) (embed (model N) s) P :=
  Proofs.standard_of_LEqv eq d

/-- Identity substitution on the port's refined syntax, including ghost operations. -/
theorem subst_id {W : Type} [NomSepAlg N W] {S : Sig} {I : Model N S W}
    {Δ : Ctx S} {k : S.LTy} {p : S.CTy} (t : RTm I Δ k p) :
    t.subst (Subst.id Δ) = t :=
  Proofs.subst_id t

/-- The proof invariant survives arbitrary value substitutions, even when
support shrinks and the effect algebra has no substitution operation. -/
theorem typing_bound_subst (hs : sg.sp .alloc = allocSpec) (sound : ∀ {j}, Der sg E j → j.Valid)
    {m : Mode} {ε : E.E Γ} {t : RTm (model N) Γ l .reg} (d : Der sg E (.reg m L t P ε))
    {Δ} (σ : Subst Γ Δ) : Bounded (L.substS σ) (t.subst σ) (P.substS σ) :=
  Proofs.typing_bound_subst hs sound d σ

/-- Unlike the bound on *equations*, the bound on *typings* survives any
sound equation table. In particular entries need no exception bound. -/
theorem typing_bound (hs : sg.sp .alloc = allocSpec) (sound : ∀ {j}, Der sg E j → j.Valid)
    {m : Mode} {ε : E.E Γ} {t : RTm (model N) Γ l .reg} (d : Der sg E (.reg m L t P ε)) :
    Bounded L t P :=
  Proofs.typing_bound hs sound d

/-- Even access to any sound region equations during typing cannot give
the missing typing at this exit. The allocation specification is fixed. -/
theorem no_final_ext (hs : sg.sp .alloc = allocSpec) (sound : ∀ {j}, Der sg E j → j.Valid)
    (γ : (model N).env Γ) {φ : Fx} {t : RTm (model N) Γ (.arr (.base .loc)) .reg} :
    ¬ ExtReg sg E (.arr _ unreferenced φ) (realize (model N) direct) t .top :=
  Proofs.no_final_ext hs sound γ

/-- For the original specifications neither an original proof nor a final
application of (Ext) suffices, even with the full semantic oracle. -/
theorem standard_gap (E : EffAlg (model N)) :
    let L := LTyR.arr _ (unreferenced (N := N) (Γ := [])) Fx.one
    let r := realize (model N) (direct (Γ := []))
    let s := realize (model N) (indirect (Γ := []))
    EqReg L r s .top ∧ ¬ (Der (specs N) E (.eqReg L r s .top) ∨ ExtReg (specs N) E L r s .top) :=
  Proofs.standard_gap E

end Silmaril.SSA.MorphismCompleteness
