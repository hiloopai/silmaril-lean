module

public import Silmaril.SSA.BasePreservation.Abstraction.Defs
import Silmaril.Proofs.SSA.BasePreservation.Abstraction.Reduction
import Silmaril.Proofs.SSA.BasePreservation.Abstraction.Example

/-!
# Base weakening and inversion of lambda judgments

New results for Neel Krishnaswami's *ssa-v2*. See
`docs/projects/compilers/ssa-v2/comparisons/base-abstraction.md`.
-/

public section

namespace SSA.BasePreservation.Abstraction

open Ref Nom SSA.Std Escape BaseStructure
open BaseStructure.Standard (statement)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}
  {L : LTyR (model N) Γ l} {A : sig.Ty} {φ ε : Fx} {m : Mode}

/-! ## Arbitrary action contracts, standard effects -/

section
variable {S : Specs (model N)}
local notation "D" => Der S (HeapTypicality.effects N)

/-- Retain the mode, input and stoup when opening a lambda. Forget entry effects. -/
theorem body {r : RTm (model N) (A :: Γ) l .reg} {P : Assn (model N) (A :: Γ)}
    (d : D (.lab m L (.lam r) (.arr A P φ))) : D (.reg m L.wk r P Fx.none) :=
  Proofs.body d

variable {P : Assn (model N) Γ} {r t : RTm (model N) Γ l .reg}

/-- Introduce a discarded parameter outside the original region using a unit label. -/
theorem delayed (A : sig.Ty) (d : D (.reg m L r P ε)) :
    D (.lab m L (delay A r) (.arr A P.wk ε)) :=
  Proofs.delayed A d

/-- Use the same construction on an arbitrary region equation. -/
theorem delayed_eq (A : sig.Ty) (d : D (.eqReg L r t P)) :
    D (.eqLab L (delay A r) (delay A t) (.arr A P.wk φ)) :=
  Proofs.delayed_eq A d

/-- A partial typing of the weakened body suffices to inline the delayed label. -/
theorem inline (d : D (.reg .part L r P Fx.none)) (h : D (.reg .part (L.wk (A := A)) r.wk P.wk Fx.none)) :
    D (.eqLab L (delay A r) (.lam r.wk) (.arr A P.wk .none)) :=
  Proofs.inline d h

/-- Under a constant lambda the original grade is attainable precisely when
the weakened body admits some typing in the original mode. -/
theorem constant (d : D (.reg m L r P ε)) :
    D (.lab m L (.lam r.wk) (.arr A P.wk ε)) ↔ D (.reg m (L.wk (A := A)) r.wk P.wk Fx.none) :=
  Proofs.constant d

/-- The original equation lifts under a constant lambda iff both weakened bodies
have partial typings. The axiom table must be empty. -/
theorem constant_eq (ha : ∀ {Δ k} X (x y : RTm (model N) Δ k .reg) Q, ¬ S.ax X x y Q)
    (d : D (.eqReg L r t P)) :
    D (.eqLab L (.lam r.wk) (.lam t.wk) (.arr A P.wk φ)) ↔
      D (.reg .part (L.wk (A := A)) r.wk P.wk Fx.none) ∧
      D (.reg .part (L.wk (A := A)) t.wk P.wk Fx.none) :=
  Proofs.constant_eq ha d

end

/-! ## The original five contracts and empty equation table -/

section
variable {P Q : Assn (model N) (A :: Γ)} {r t : RTm (model N) (A :: Γ) l .reg}

/-- Specialize a lambda equation at any pure value in the current context. -/
theorem specialize (e : Proven (.eqLab L (.lam r) (.lam t) (.arr A P φ))) (v : Tm sig .pure Γ A) :
    Proven (.eqReg L (r.subst₁ v) (t.subst₁ v) (P.subst v)) :=
  Proofs.specialize e v

/-- One weakening of the lambda equation by its domain suffices for reflection. -/
theorem reflect (h : Proven (wk A (.eqLab L (.lam r) (.lam t) (.arr A P φ)))) :
    Proven (.eqReg L.wk r t P) :=
  Proofs.reflect h

/-- Recover even the full grade when the label typing admits that weakening. -/
theorem reflect_type (h : Proven (wk A (.lab m L (.lam r) (.arr A P φ)))) :
    Proven (.reg m L.wk r P φ) :=
  Proofs.reflect_type h

/-- Reflect on inputs where the argument carries only names from the environment. -/
theorem visible (e : Proven (.eqLab L (.lam r) (.lam t) (.arr A P φ))) (he : Q.Entails P)
    (vis : ∀ γ a, (Q.sat (γ, a)).Nonempty → supp (𝔸 := N) a ⊆ supp γ) :
    Proven (.eqReg L.wk r t Q) :=
  Proofs.visible e he vis

/-- The same input-local condition preserves the mode and grade. -/
theorem visible_type (d : Proven (.lab m L (.lam r) (.arr A P φ))) (he : Q.Entails P)
    (vis : ∀ γ a, (Q.sat (γ, a)).Nonempty → supp (𝔸 := N) a ⊆ supp γ) :
    Proven (.reg m L.wk r Q φ) :=
  Proofs.visible_type d he vis

end

/-- The lambda equation holds at every candidate replacement site, unconditionally
given the three ordinary weakened typings. -/
theorem at_site (s : Site N) (c : Proven (wk Addr s.produce)) (a : Proven (wk Addr s.left))
    (b : Proven (wk Addr s.right)) (φ : Fx) :
    Proven (.eqLab s.L (.lam (RTm.slet (.lam s.r) s.c).wk) (.lam (statement s.P s.Q s.r).wk)
      (.arr Addr (s.P.star s.F).wk φ)) :=
  Proofs.at_site s c a b φ

/-- Test all four judgments with a single converse to lambda congruence. -/
theorem weakening_iff :
    (∀ (j : Site.J N) A, Proven j → Proven (wk A j)) ↔ ReflectsConstants N :=
  Proofs.weakening_iff (N := N)

/-- It suffices to assume reflection only at entries fresh for the old environment. -/
theorem fresh_iff :
    (∀ (j : Site.J N) A, Proven j → Proven (wk A j)) ↔
    (∀ {Γ l} {L : LTyR (model N) Γ l} {P : Assn (model N) Γ} {r t : RTm (model N) Γ l .reg},
      Proven (.eqLab L (.lam r.wk) (.lam t.wk) (.arr Addr (P.wk.and Assn.fresh) .none)) →
      Proven (.eqReg (L.wk (A := Addr)) r.wk t.wk (P.wk.and Assn.fresh))) :=
  Proofs.fresh_iff (N := N)

/-- Any failure has a witness with an inhabited fresh input, an original region equation
and constant label equations at every entry grade. -/
theorem failure {j : Site.J N} {A : sig.Ty} (d : Proven j) (hn : ¬ Proven (wk A j)) :
    ∃ (Γ : Ctx sig) (l : sig.LTy) (L : LTyR (model N) Γ l) (P : Assn (model N) Γ)
      (r t : RTm (model N) Γ l .reg), Proven (.eqReg L r t P) ∧
      (∀ φ, Proven (.eqLab L (.lam r.wk) (.lam t.wk) (.arr Addr P.wk φ))) ∧
      (∃ γ w, w ∈ ((P.wk (A := Addr)).and Assn.fresh).sat γ) ∧
      ¬ Proven (.eqReg (L.wk (A := Addr)) r.wk t.wk (P.wk.and Assn.fresh)) :=
  Proofs.failure d hn

/-! ## What changes when allocation forgets which pointer was stored -/

open Weakening (code result forward)

/-- A total label can promise determinism without any deterministic body typing. -/
theorem Imprecise.scheduler (N : Type) [DecidableEq N] [Infinite N] :
    Der (Weakening.specs N) (HeapTypicality.effects N)
      (.lab .tot (.arr (.base SBase.val) .top .one) (.lam (Weakening.program N).wk) (.arr Addr .emp .detNb)) ∧
    ∀ (m : Mode) (φ : Fx), φ.det →
      ¬ Der (Weakening.specs N) (HeapTypicality.effects N) (wk Addr (Weakening.regionTyping N m φ)) :=
  Proofs.scheduler N

/-- The constant labels are provably equal but their typed bodies are not. -/
theorem Imprecise.counterexample (N : Type) [DecidableEq N] [Infinite N] (φ : Fx) :
    Der (Weakening.specs N) (HeapTypicality.effects N)
      (.eqLab (.arr (.base SBase.val) .top .one) (.lam (forward (code N)).wk)
        (.lam (RTm.specTm .emp (result N)).wk) (.arr Addr .emp φ)) ∧
      ¬ Der (Weakening.specs N) (HeapTypicality.effects N) (wk Addr (Weakening.equation N)) :=
  Proofs.counterexample N φ

end SSA.BasePreservation.Abstraction
