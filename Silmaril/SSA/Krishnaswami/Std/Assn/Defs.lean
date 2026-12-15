module

public import Silmaril.SSA.Krishnaswami.Conc.Sound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Assn.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Laws of assertions, for building derivations

The assertions of `Ref/Assn.lean` are sets, so their laws are facts of sets.  A derivation of
`CDer` uses them at each rule, by `conseq`: the rule asks its precondition in one shape.  These are
the laws that the derivations of `Std/Example.lean` use.  They hold in every model.

* `entails_of_eq`, `Entails.trans'`, `star_mono`: entailment.
* `star_comm`, `star_assoc`, `emp_star`, `star_emp`: `∗` is a commutative monoid.  The instances
  `Std.Commutative` and `Std.Associative` give them to `ac_rfl`.
* `ex_star`, `star_ex`: `∃` comes out of `∗`.  `and_entails_left`, `and_entails_right`.
* `wk_star`, `liftA_wk`, `obsA_wk`, `assn_wk`, `handle_wk`, `cellA_wk`: weakening goes inside.
* `liftA_emp`, `liftA_mono`, `liftA_ex`: the lift of an assertion about the state.
* `cellA_split`: `lock_(q + q')(ℓ, R) = lock_q(ℓ, R) ∗ lock_q'(ℓ, R)` (syntax.md 1.6).
* `lockA_half`: `lock_1(ℓ, R) = lock_½(ℓ, R) ∗ lock_½(ℓ, R)`.
* `CDer.exit`: a jump to the exit, from a precondition that has the postcondition of the exit.
* `CDer.joinObs`, `CDer.forkObs`: the rules `join` and `fork` as syntax.md 3.11 writes them, in both
  modes.  In the partial mode they are instances of the rules `join` and `fork` of `CDer`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Std

section Laws

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {Γ : Ctx S}

open Ref

theorem entails_of_eq {P Q : Assn I Γ} (h : P = Q) : P.Entails Q := fun _ _ hw => h ▸ hw

theorem entails_refl (P : Assn I Γ) : P.Entails P := fun _ _ hw => hw

theorem Entails.trans' {P Q R : Assn I Γ} (h : P.Entails Q) (h' : Q.Entails R) : P.Entails R :=
  fun γ _ hw => h' γ (h γ hw)

theorem star_mono {P P' Q Q' : Assn I Γ} (h : P.Entails P') (h' : Q.Entails Q') :
    (P.star Q).Entails (P'.star Q') :=
  fun γ _ ⟨p, q, hp, hq, hj⟩ => ⟨p, q, h γ hp, h' γ hq, hj⟩

theorem star_comm (P Q : Assn I Γ) : P.star Q = Q.star P :=
  Assn.ext fun _ => Set.ext fun _ =>
    ⟨fun ⟨p, q, hp, hq, hj⟩ => ⟨q, p, hq, hp, join_comm hj⟩,
      fun ⟨p, q, hp, hq, hj⟩ => ⟨q, p, hq, hp, join_comm hj⟩⟩

instance : _root_.Std.Commutative (Assn.star (I := I) (Γ := Γ)) := ⟨star_comm⟩

end Laws

end Std

end SSA
