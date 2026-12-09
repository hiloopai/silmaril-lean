module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Iter.Validity.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Iter.Thms

/-! # Proofs: validity of compiled loops is native agreement -/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Positional

open CategoryTheory CategoryTheory.Limits
open LetIter.Semantics.Categorical.Syntactic (RepairedLocallySmallValidity)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)
  {L : LCtx τ} {np nq : Nat} {m : Nat} {β : BoundCtx τ m} {a b : ITm Empty Φ m}

theorem iter_valid_iff_native_proof (p : Table Φ L np) (i : Fin np) (q : Table Φ L nq) (j : Fin nq)
    (da : IDer Φ (Ctx.nil : Ctx Empty τ) β a (p.types i))
    (db : IDer Φ (Ctx.nil : Ctx Empty τ) β b (q.types j)) :
    RepairedLocallySmallValidity pe (p.iterD i da) (q.iterD j db) ↔ p.NativeAgree pe i q j da db := by
  constructor
  · intro h V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ coh shared pure
    have e := h J M coh shared pure
    rw [← p.iter_denote_unpack J M i da (shared _ _), ← q.iter_denote_unpack J M j db (shared _ _), e]
  · intro h V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ coh shared pure
    rw [p.iter_denote J M i da (shared _ _), q.iter_denote J M j db (shared _ _), ← Category.assoc,
      h J M coh shared pure, Category.assoc]

end Silmaril.Isotope.LambdaSSA.Acyclic.Positional
