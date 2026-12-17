module

public import Silmaril.SSA.BasePreservation.WitnessPrograms.Defs
import Silmaril.Proofs.SSA.BasePreservation.WitnessPrograms.Producer

/-! # Witness-dependent implementations for the visible SSA weakening test

Independent proofs for **Neel Krishnaswami**'s standard base calculus.
See `NOTICES/KrishnaswamiSSA`. A logical witness can be used throughout
the implementation, including in the equation and its intermediate terms. -/

public section
namespace SSA.BasePreservation.WitnessPrograms
open Ref SSA.Std SepAlg BaseStructure Standard Escape

section

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {B : sig.Ty} {l : sig.LTy}
  {R : Assn (model N) Γ} {H : Assn (model N) (B :: Γ)} {L : LTyR (model N) Γ l}
  {r : RTm (model N) Γ l .reg} {s t : RTm (model N) (B :: Γ) l .reg} {m : Mode} {ε : Fx}

/-- Exactly the witnesses that work for every input heap are offered. -/
theorem offered (γ : (model N).env Γ) (a : (model N).ty B) (w : Heap N) :
    w ∈ (offer R H).sat (γ, a) ↔ w = emp ∧ R.sat γ ⊆ H.sat (γ, a) :=
  Proofs.offered γ a w

/-- One witness for each heap suffices when there is at most one heap per environment. -/
theorem exact_cover (hp : HeapTypicality.Exact R) (h : R.Entails H.ex) : Covers R H :=
  Proofs.exact_cover hp h

/-- Keep the exit and the mode when binding the witness. The two ghost commands
can lose effect promises. -/
theorem typed (h : Covers R H) (d : Proven (.reg m L.wk t H ε)) :
    Proven (.reg m L (run R H t) R Fx.none) :=
  Proofs.typed h d

/-- Compare two implementations which both use the witness. -/
theorem congruence (e : Proven (.eqReg L.wk s t H)) :
    Proven (.eqReg L (run R H s) (run R H t) R) :=
  Proofs.congruence e

/-- Remove a witness binder from the equation. The left implementation is independent
of the witness. On the right, bind it in code. No restriction on the derivation. -/
theorem close (h : Covers R H) (e : Proven (.eqReg L.wk r.wk t H)) :
    Proven (.eqReg L r (run R H t) R) :=
  Proofs.close h e

end

/-! ## One-name replacement -/

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A B : sig.Ty}
  {R : Assn (model N) Δ} {H : Assn (model N) (B :: Δ)} {Q : Assn (model N) (A :: Addr :: Γ)}
  {r : RTm (model N) Δ (.arr A) .reg} {t : RTm (model N) (B :: Δ) (.arr A) .reg}
  {J : LTyR (model N) (B :: Δ) (.arr A)} {ε η : Fx} (σ : Subst Γ Δ)

/-- Recover the original grade and total mode at the stronger exit. The partial
implementation and the comparison exit can depend on the witness. Freshness need
only hold relative to Δ. No weakened typing of the original at its old exit is needed. -/
theorem promote (q : NoChoice Q) (ok : ∀ δ, (R.sat δ).Nonempty → ¬ IsolatedCell.Hidden Q ((model N).substEnv σ δ))
    (h : Covers R H)
    (d : Proven (.reg .tot (.arr A ((freshExit Q).substS σ.lift) .one) r R ε))
    (b : Proven (.reg .part (LTyR.arr A (freshExit (Q.substS σ.lift.lift)) .one).wk t H η))
    (e : Proven (.eqReg J r.wk t H)) :
    ∃ u, Proven (.reg .tot (.arr A (freshExit (Q.substS σ.lift.lift)) .one) u R ε) ∧
      Proven (.eqReg (.arr A ((freshExit Q).substS σ.lift) .one) r u R) :=
  Proofs.promote σ q ok h d b e

variable {p : Parameters.Code N Γ}

/-- Compare a producer to the specification after any substitution. Exactness of the
producer input makes the ordinary existential entailment sufficient. -/
theorem equation {v : RTm (model N) (B :: Δ) (.arr p.A) .reg} {K : LTyR (model N) (B :: Δ) (.arr p.A)}
    (ok : ∀ γ, (p.P.sat γ).Nonempty → ¬ IsolatedCell.Hidden p.Q γ)
    (d : Proven (subst (heapSubst N) p.typing σ)) (inc : (p.P.substS σ).Entails H.ex)
    (b : Proven (.reg .part (LTyR.arr p.A (freshExit (p.Q.substS σ.lift.lift)) .one).wk v H η))
    (e : Proven (.eqReg K (p.c.subst σ).wk v H)) :
    Proven (subst (heapSubst N) (ProducerTest.equation p) σ) :=
  Proofs.equation σ ok d inc b e

/-- Solve the fresh-address comparison using partial code in a witness context.
The reply and the heap may reveal the witness. The code need not be checked by syntax. -/
theorem fresh {H : Assn (model N) (B :: Addr :: Γ)} {v : RTm (model N) (B :: Addr :: Γ) (.arr p.A) .reg}
    {K : LTyR (model N) (B :: Addr :: Γ) (.arr p.A)}
    (ok : ∀ γ, (p.P.sat γ).Nonempty → ¬ IsolatedCell.Hidden p.Q γ)
    (d : Proven (ProtectedNames.trial p)) (inc : (p.P.wk.and .fresh).Entails H.ex)
    (b : Proven (.reg .part (LTyR.arr p.A (freshExit (p.Q.substS (Subst.ofRen Ren.wk).lift.lift)) .one).wk v H η))
    (e : Proven (.eqReg K p.c.wk.wk v H)) : Proven (ProducerTest.fresh p) :=
  Proofs.fresh ok d inc b e

end SSA.BasePreservation.WitnessPrograms
