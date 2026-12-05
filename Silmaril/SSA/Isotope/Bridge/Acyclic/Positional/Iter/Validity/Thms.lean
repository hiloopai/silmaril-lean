module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Iter.Validity.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Iter.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Unfold.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Syntactic.AbortSequence.Category.Model.LocallySmallValidity.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.Positional.Iter.Validity

/-! # Native agreement of cyclic positional tables

For all positional tables, cycles included and no certificate needed:
- `Table.iter_valid_iff_native`: repaired validity of the two compiled LetIter
  loops (`Table.iterD`) is exactly native agreement of the original tables'
  dispatcher arrows (`Table.NativeAgree`);
- `Table.nativeAgree_iff_iterAbortEquiv`: native agreement is exactly LetIter
  abort equivalence of the compiled loops, whose rules include `iter`
  congruence, fixpoint unfolding and uniformity
  (`abortEquiv_iff_repairedLocallySmallValidity`). This is an equational
  characterization, not a decision procedure.

Finite certificates (`Table.nativeAgree_iff_abortEquiv`): if each compiled
loop has a native LetIter equation `ua`, `ub` to the embedding of a finite
LetCase term `t`, `u` (as in `ANF.Unfold.unfold_validAt_iff`), native
agreement is repaired LetCase equivalence of `t` and `u`, given
`PureInhabited`. Positional blocks branch only on primitive results, so such
a certificate exists essentially when every path from the entry is acyclic
(cycles may still be present elsewhere in the table). Reachable cycles need
the LetIter characterization above.

`Table.NativeAgree` is categorical. Relating it to the operational ITree runs
of cyclic tables is a separate adequacy statement, not proved here.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Positional

open LambdaSSA.Region (packedExitType)
open LetIter.Semantics.Categorical.Syntactic (RepairedLocallySmallValidity)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer

section General

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)
  {L : LCtx τ} {np nq : Nat} {m : Nat} {β : BoundCtx τ m} {a b : ITm Empty Φ m}

theorem Table.iter_valid_iff_native (p : Table Φ L np) (i : Fin np) (q : Table Φ L nq) (j : Fin nq)
    (da : IDer Φ (Ctx.nil : Ctx Empty τ) β a (p.types i))
    (db : IDer Φ (Ctx.nil : Ctx Empty τ) β b (q.types j)) :
    RepairedLocallySmallValidity pe (p.iterD i da) (q.iterD j db) ↔ p.NativeAgree pe i q j da db :=
  iter_valid_iff_native_proof pe p i q j da db

theorem Table.nativeAgree_iff_iterAbortEquiv (p : Table Φ L np) (i : Fin np) (q : Table Φ L nq)
    (j : Fin nq) (da : IDer Φ (Ctx.nil : Ctx Empty τ) β a (p.types i))
    (db : IDer Φ (Ctx.nil : Ctx Empty τ) β b (q.types j)) :
    p.NativeAgree pe i q j da db ↔
      LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty τ) β (p.iterTm i a) (q.iterTm j b)
        (packedExitType L) :=
  (p.iter_valid_iff_native pe i q j da db).symm.trans
    (LetIter.Semantics.Categorical.Syntactic.abortEquiv_iff_repairedLocallySmallValidity pe
      (p.iterD i da) (q.iterD j db)).symm

end General

section Certified

open LetCase.Structural.Finite.Stop.PureAtom (PureInhabited unfold_validAt_iff)
open LetCase.LocallyNameless (AbortEquiv)
open LetCase.Structural.Reply (Γ₀)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
  {L : LCtx (Ty α)} {np nq : Nat} {m : Nat} {β : BoundCtx (Ty α) m} {a b : ITm Empty Φ m}

theorem Table.nativeAgree_iff_abortEquiv (hpi : PureInhabited (α := α) (Φ := Φ) pe)
    (p : Table Φ L np) (i : Fin np) (q : Table Φ L nq) (j : Fin nq)
    (da : IDer Φ (Ctx.nil : Ctx Empty (Ty α)) β a (p.types i))
    (db : IDer Φ (Ctx.nil : Ctx Empty (Ty α)) β b (q.types j))
    {t u : LetCase.LocallyNameless.Tm Empty Φ m}
    (dt : LetCase.LocallyNameless.Derivation Φ Γ₀ β t (packedExitType L))
    (du : LetCase.LocallyNameless.Derivation Φ Γ₀ β u (packedExitType L))
    (ua : LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) β (p.iterTm i a)
      (Morphism.CaseIter.embed t) (packedExitType L))
    (ub : LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) β (q.iterTm j b)
      (Morphism.CaseIter.embed u) (packedExitType L)) :
    p.NativeAgree pe i q j da db ↔ AbortEquiv pe Γ₀ β t u (packedExitType L) :=
  (p.iter_valid_iff_native pe i q j da db).symm.trans
    (unfold_validAt_iff hpi (p.iterD i da) (q.iterD j db) dt du ua ub)

end Certified

end Silmaril.Isotope.LambdaSSA.Acyclic.Positional
