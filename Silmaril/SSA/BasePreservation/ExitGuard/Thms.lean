module

public import Silmaril.SSA.BasePreservation.ExitGuard.Defs
import Silmaril.Proofs.SSA.BasePreservation.ExitGuard.Grades

/-! # Recover base typing effects after restricting exits

New proofs for Neel Krishnaswami's *ssa-v2*. See `NOTICES/KrishnaswamiSSA`
and `docs/ssa/ssa-v2/comparisons/base-exit-guard.md`.
-/

public section

namespace SSA.BasePreservation.ExitGuard
open Ref SSA.Std BaseStructure Escape

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
  {K L : LTyR (model N) Γ l} {X Y : LTyR (model N) Γ k}
  {m n : Mode} {P : Assn (model N) Γ} {ε δ : Fx}
  {r : RTm (model N) Γ l .reg} {t : RTm (model N) Γ l (.lab k)}

/-- A test on the exit argument and the environment always separates the two domains. -/
theorem separates_pure (V : Assn (model N) Γ) (b : (model N).env Γ → Prop)
    (he : ∀ (π : Nom.FinPerm N) γ, b γ → b (π • γ)) : Separates (V.and (.pure b he)) V :=
  fun _ _ _ _ _ _ hx hy _ _ => ⟨hy, hx.2⟩

/-- Dispatch can accept all the old inputs and be the identity on the restricted ones. -/
theorem adapter (h : Restricts K L) :
    ∃ u, Proven (.lab .part K u L) ∧ Proven (.eqLab K u .stoup K) :=
  Proofs.adapter h

/-- Keep the mode from the restricted typing and the grade from the broader one. -/
theorem region (h : Restricts K L) (d : Proven (.reg m K r P δ)) (e : Proven (.reg n L r P ε)) :
    Proven (.reg m K r P ε) :=
  Proofs.region h d e

/-- Grade recovery uses no action contracts or region axioms in the adapter. -/
theorem region_of {S : Specs (model N)} (h : Restricts K L)
    (d : Der S (HeapTypicality.effects N) (.reg m K r P δ))
    (e : Der S (HeapTypicality.effects N) (.reg n L r P ε)) :
    Der S (HeapTypicality.effects N) (.reg m K r P ε) :=
  Proofs.region h d e

/-- At unchanged entry assertions, recover all the entry grades of the broader typing. -/
theorem label (h : Restricts K L) (d : Proven (.lab m K t X)) (e : Proven (.lab n L t Y))
    (same : X.set .none = Y.set .none) : Proven (.lab m K t Y) :=
  Proofs.label h d e same

open Nom Standard Parameters
variable {Δ : Ctx sig} {A : sig.Ty} {Q : Assn (model N) (A :: Addr :: Γ)} {p : Code N Γ}
  (σ : Subst Γ Δ)

/-- Visibility of the fresh witness in the returned value is sufficient at any substitution. -/
theorem returned (hq : NoChoice Q)
    (hv : ∀ (γ : (model N).env Γ) (y : N) (a : (model N).ty A) w, y ∉ supp γ →
      w ∈ Q.sat ((γ, y), a) → y ∈ supp (𝔸 := N) a) :
    Separates (freshExit (Q.substS σ.lift.lift)) ((freshExit Q).substS σ.lift) :=
  Proofs.returned σ hq hv

/-- At distinguishable exits any equivalent total implementation suffices, even at grade `Fx.none`. -/
theorem alternative {v : RTm (model N) Δ (.arr p.A) .reg} {J : LTyR (model N) Δ (.arr p.A)}
    (h : Separates (freshExit (p.Q.substS σ.lift.lift)) ((freshExit p.Q).substS σ.lift))
    (c : Proven (subst (heapSubst N) p.typing σ))
    (d : Proven (.reg .tot (.arr p.A (freshExit (p.Q.substS σ.lift.lift)) .one) v (p.P.substS σ) δ))
    (e : Proven (.eqReg J (p.c.subst σ) v (p.P.substS σ))) :
    Proven (subst (heapSubst N) (ProducerTest.equation p) σ) :=
  Proofs.alternative σ h c d e

/-- At separated exits test the last replacement using totality alone, without a grade search. -/
theorem last_iff (s : Site N) (τ : Subst s.Γ Δ)
    (h : Separates (freshExit (s.Q.substS τ.lift.lift)) ((freshExit s.Q).substS τ.lift))
    (c : Proven (subst (heapSubst N) s.produce τ))
    (a : Proven (subst (heapSubst N) s.left τ)) (b : Proven (subst (heapSubst N) s.right τ)) :
    Step (specs N) (HeapTypicality.effects N) Proven .replace (subst (heapSubst N) s.equation τ) ↔
      Proven (s.target τ .none) :=
  Proofs.last_iff s τ h c a b

end SSA.BasePreservation.ExitGuard
