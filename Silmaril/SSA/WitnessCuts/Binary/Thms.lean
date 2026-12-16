module

public import Silmaril.SSA.WitnessCuts.Binary.Defs
import Silmaril.Proofs.SSA.WitnessCuts.Binary.Traces
import Silmaril.Proofs.SSA.WitnessCuts.Binary.Rank
import Silmaril.Proofs.SSA.WitnessCuts.Binary.Simulation

/-! # Binary record meet across independent stoup and loop equations

New proofs for **Neel Krishnaswami**'s *ssa-v2*, base §1.9.
The [guide](README.md) describes which inferences can be combined.
-/

public section
namespace SSA.WitnessCuts.Binary
open Ref SSA.Std RecordDerivations BasePreservation.Escape
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
    {L K : LTyR (model N) Γ l} {M V : LTyR (model N) Γ k}
    {t u : RTm (model N) Γ l (.lab k)} {p q : Spine}

/-- Erase the index, including each use of the original simulation rule. -/
theorem Chain.derive (d : Chain p L t u M) : Proven (.eqLab L t u M) :=
  Proofs.deriveChain d

theorem Match.flip (h : Match p q t u) : Match p q u t :=
  Proofs.match_flip h

/-- Meet two independently derived label equations, even at different
stoups. No shared intermediate program or recursive invariant is needed. -/
theorem Chain.join (d : Chain p L t u M) (e : Chain q K t u V) (h : Match p q t u) :
    Proven (.eqLab (L.meet K) t u (M.meet V)) :=
  Proofs.combine d e h (Proofs.bound_left L K) (Proofs.bound_right L K)

/-- Original §1.9 conclusion. Projections, products, stoup lets, fix
congruence and identity simulations can be interleaved with transitivity. -/
theorem Chain.meet (d : Chain p L t u M) (e : Chain q L t u V) (h : Match p q t u) :
    Proven (.eqLab L t u (M.meet V)) :=
  Proofs.combine d e h (.id _) (.id _)

/-- Two existing paths can even stop decomposing at different depths. -/
theorem meet_paths (d : Path p L t u M) (e : Path q L t u V) (h : Match p q t u) :
    Proven (.eqLab L t u (M.meet V)) :=
  (Chain.path d).meet (.path e) h

/-- The structural and congruence inferences in the two proofs align
automatically. The client test on either single endpoint suffices. -/
theorem meet (d : Outer Congruence (.eqLab L t u M)) (e : Outer Congruence (.eqLab L t u V))
    (h : (spine t).clients t ∨ (spine u).clients u) : Proven (.eqLab L t u (M.meet V)) :=
  Proofs.automatic d e h

/-- One ordinary nonallocating endpoint, with no termination or
determinism restriction. The other endpoint can use any instructions. -/
theorem meet_nonallocating (d : Outer Congruence (.eqLab L t u M)) (e : Outer Congruence (.eqLab L t u V))
    (h : Nonallocating t ∨ Nonallocating u) : Proven (.eqLab L t u (M.meet V)) :=
  meet d e (h.imp (fun a => a.clients _) (fun b => b.clients _))

section Uniqueness
open Nom
variable {A B : sig.Ty} {j : sig.LTy} {D E : LTyR (model N) Γ j}
    {X : LTyR (model N) (A :: Γ) k} {Y : LTyR (model N) (B :: Γ) k}
    {s : RTm (model N) Γ l (.lab j)} {r : RTm (model N) Γ (.prod j k) (.lab k)}
    {ρ : (model N).ty A → (model N).ty A → Prop} {τ : (model N).ty B → (model N).ty B → Prop}
    {hρ : ∀ (π : FinPerm N) x y, ρ x y → ρ (π • x) (π • y)}
    {hτ : ∀ (π : FinPerm N) x y, τ x y → τ (π • x) (π • y)}

/-- Apply uniqueness with two unrelated well-founded ranks to a
solution at the union of their domains. No restriction on the body,
the candidate, the rank sorts or the proofs of decrease. -/
theorem unique_union (wf : WellFounded ρ) (wg : WellFounded τ)
    (a : Proven (.lab .part (.prod D.wk (X.lower ρ hρ)) r.wk X))
    (b : Proven (.lab .part (.prod E.wk (Y.lower τ hτ)) r.wk Y))
    (c : Proven (.lab .part L (.fix s r) X.ex)) (d : Proven (.lab .part L (.fix s r) Y.ex))
    (e : Proven (.eqLab L u (r.ssubst (.pair s u)) (X.ex.meet Y.ex))) :
    Proven (.eqLab L u (.fix s r) (X.ex.meet Y.ex)) :=
  Proofs.Rank.unique wf wg a b c d e

/-- Combine two original uniqueness inferences on the same loop.
Only the two candidate equations require a match. -/
theorem meet_unique (wf : WellFounded ρ) (wg : WellFounded τ)
    (a : Proven (.lab .part (.prod D.wk (X.lower ρ hρ)) r.wk X))
    (b : Proven (.lab .part (.prod E.wk (Y.lower τ hτ)) r.wk Y))
    (c : Proven (.lab .part L (.fix s r) X.ex)) (d : Proven (.lab .part L (.fix s r) Y.ex))
    (e : Chain p L u (r.ssubst (.pair s u)) X.ex) (f : Chain q L u (r.ssubst (.pair s u)) Y.ex)
    (h : Match p q u (r.ssubst (.pair s u))) :
    Proven (.eqLab L u (.fix s r) (X.ex.meet Y.ex)) :=
  unique_union wf wg a b c d (e.meet f h)

end Uniqueness

section Simulation
variable {j j' : sig.LTy}
    {D E : LTyR (model N) Γ j} {X Y : LTyR (model N) Γ j'}
    {s : RTm (model N) Γ l (.lab j)} {r : RTm (model N) Γ (.prod j k) (.lab k)}
    {v : RTm (model N) Γ (.prod j j') (.lab j')} {h : RTm (model N) Γ j' (.lab k)}
    {a b c d : Mode} {φ φ' φh ψ ψ' ψh : Fx}

/-- Combine two uses of the original simulation rule with the same
programs and mediator. Each use may have its own stoup, invariant,
modes and grades. The two uses must justify the same disjunct of
the effect test. Only the square equations need a match. -/
theorem meet_simulation
    (side : (φh.det ∧ ψh.det) ∨ ((φ.det ∧ ψ.det) ∧ (φ'.nb ∧ ψ'.nb)))
    (r₁ : Proven (.lab a ((D.prod M).set .one) r (M.set φ)))
    (r₂ : Proven (.lab b ((E.prod V).set .one) r (V.set ψ)))
    (v₁ : Proven (.lab c ((D.prod X).set .one) v (X.set φ')))
    (v₂ : Proven (.lab d ((E.prod Y).set .one) v (Y.set ψ')))
    (h₁ : Proven (.lab .tot (X.set .one) h (M.set φh)))
    (h₂ : Proven (.lab .tot (Y.set .one) h (V.set ψh)))
    (f₁ : Proven (.lab .part L (.fix s r) M)) (f₂ : Proven (.lab .part L (.fix s r) V))
    (g₁ : Proven (.lab .part L (h.ssubst (.fix s v)) M)) (g₂ : Proven (.lab .part L (h.ssubst (.fix s v)) V))
    (e : Chain p (.prod D X)
      (r.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst v) M)
    (f : Chain q (.prod E Y)
      (r.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst v) V)
    (square : Match p q (r.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst v)) :
    Proven (.eqLab L (.fix s r) (h.ssubst (.fix s v)) (M.meet V)) :=
  Proofs.simulation side r₁ r₂ v₁ v₂ h₁ h₂ f₁ f₂ g₁ g₂ (e.join f square)

end Simulation
end SSA.WitnessCuts.Binary
