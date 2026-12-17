module

public import Silmaril.SSA.BasePreservation.ProtectedNames.Visibility.Defs
public import Silmaril.SSA.BasePreservation.IsolatedCell.Thms
import Silmaril.Proofs.SSA.BasePreservation.ProtectedNames.Visibility.Promotion
import Silmaril.Proofs.SSA.BasePreservation.ProtectedNames.Visibility.Heap

/-! # Visible fresh outputs and total representatives

Independent proofs for **Neel Krishnaswami**'s *ssa-v2*, base §§4.10–4.11.
See `NOTICES/KrishnaswamiSSA`.
-/

public section
namespace SSA.BasePreservation.Visibility
open Nom Ref SSA.Std SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {D : Finset N} {w u v : Heap N}
  {Γ : Ctx sig} {A : sig.Ty} {P : Assn (model N) (A :: Γ)}
  {γ : (model N).env Γ} {a : (model N).ty A}

/-- Disjointness of the entire heap support implies the weaker pointer condition. -/
theorem NoIncoming.of_disjoint (h : Disjoint (supp (𝔸 := N) w) D) : NoIncoming D w :=
  Proofs.of_disjoint h

/-- Rename the protected addresses and the heap together. -/
theorem NoIncoming.smul (π : FinPerm N) (h : NoIncoming D w) : NoIncoming (D.map π.toEmbedding) (π • w) :=
  Proofs.smul π h

/-- The condition is preserved by joining and taking separated parts. -/
theorem NoIncoming.join (h : Join u v w) : NoIncoming D w ↔ NoIncoming D u ∧ NoIncoming D v :=
  Proofs.join h

/-- A functional witness cannot identify any address in a component without incoming pointers
or parameter names, even if the component contains a cycle. -/
theorem functional (hf : (P.fam γ).Functional) (hp : w ∈ P.sat (γ, a))
    (hg : Disjoint (supp (𝔸 := N) γ) D) (hw : NoIncoming D w) :
    Disjoint (supp (𝔸 := N) a) D :=
  Proofs.functional hf hp hg hw

/-- Every name in the witness is a parameter name or reachable from one by stored pointers. -/
theorem reachable (hf : (P.fam γ).Functional) (hp : w ∈ P.sat (γ, a)) {b : N}
    (hb : b ∈ supp (𝔸 := N) a) : Reachable (supp γ) w b :=
  Proofs.reachable hf hp hb

/-! ## Restricting an exit by redirecting collisions -/

open BaseStructure Standard Escape IsolatedCell CallDomain

variable {Δ : Ctx sig} {Q : Assn (model N) (A :: Addr :: Γ)} {f g t : Heap N}

/-- At a fixed return value, two admissible footprints in one whole are equal.
The private name need not be allocated or even live. -/
theorem precise (q : NoChoice Q) (vis : ¬ Hidden Q γ)
    (x : w ∈ (freshExit Q).sat (γ, a)) (y : v ∈ (freshExit Q).sat (γ, a))
    (i : Join f w t) (j : Join g v t) : w = v :=
  Proofs.precise q vis x y i j

variable (σ : Subst Γ Δ) {R : Assn (model N) Δ} {z : N}

/-- Reserve one fresh key. The old output can then be moved inside the available keys,
without any uniqueness or visibility premise. -/
theorem relocate (δ : (model N).env Δ) (h : w ∈ ((freshExit Q).substS σ.lift).sat (δ, a))
    (hz : z ∉ supp δ) (unused : z ∉ w.dom) :
    ∃ (b : (model N).ty A) (u : Heap N),
      u ∈ (freshExit (Q.substS σ.lift.lift)).sat (δ, b) ∧ u.dom ⊆ insert z w.dom :=
  Proofs.relocate σ δ h hz unused

/-- A total label accepts the old exits on enabled inputs, returns at the stronger exit,
and equals the stoup there. The broad entry has no effect promises. -/
theorem adapter (q : NoChoice Q)
    (ok : ∀ δ, (R.sat δ).Nonempty → ¬ IsolatedCell.Hidden Q ((model N).substEnv σ δ)) :
    let L := LTyR.arr A (freshExit (Q.substS σ.lift.lift)) .one
    ∃ s, Proven (.lab .tot L s (.arr A (((freshExit Q).substS σ.lift).and (enabled R).wk) .none)) ∧
      Proven (.eqLab L s .stoup L) :=
  Proofs.adapter σ q ok

variable {r t : RTm (model N) Δ (.arr A) .reg} {J : LTyR (model N) Δ (.arr A)} {ε η : Fx}

/-- Promote a merely partial representative to a total representative with the original grade.
Neither input code needs to be totally typable at the restricted exit. -/
theorem promote (q : NoChoice Q)
    (ok : ∀ δ, (R.sat δ).Nonempty → ¬ IsolatedCell.Hidden Q ((model N).substEnv σ δ))
    (d : Proven (.reg .tot (.arr A ((freshExit Q).substS σ.lift) .one) r R ε))
    (b : Proven (.reg .part (.arr A (freshExit (Q.substS σ.lift.lift)) .one) t R η))
    (e : Proven (.eqReg J r t R)) :
    ∃ u, Proven (.reg .tot (.arr A (freshExit (Q.substS σ.lift.lift)) .one) u R ε) ∧
      Proven (.eqReg (.arr A ((freshExit Q).substS σ.lift) .one) r u R) :=
  Proofs.promote σ q ok d b e

variable {p : Parameters.Code N Γ} {v : RTm (model N) Δ (.arr p.A) .reg} {K : LTyR (model N) Δ (.arr p.A)}

/-- Compare a producer with its specification under simultaneous substitution.
Only the alternate implementation needs a restricted exit, in partial mode at any grade. -/
theorem equation (ok : ∀ γ, (p.P.sat γ).Nonempty → ¬ IsolatedCell.Hidden p.Q γ)
    (d : Proven (subst (heapSubst N) p.typing σ))
    (b : Proven (.reg .part (.arr p.A (freshExit (p.Q.substS σ.lift.lift)) .one) v (p.P.substS σ) η))
    (e : Proven (.eqReg K (p.c.subst σ) v (p.P.substS σ))) :
    Proven (subst (heapSubst N) (ProducerTest.equation p) σ) :=
  Proofs.equation σ ok d b e

variable {v : RTm (model N) (Addr :: Γ) (.arr p.A) .reg} {K : LTyR (model N) (Addr :: Γ) (.arr p.A)}

/-- In the single-address test the alternate typing and the equation are needed only
on the fresh inputs. Recover the original specification including its original exhale. -/
theorem fresh (ok : ∀ γ, (p.P.sat γ).Nonempty → ¬ IsolatedCell.Hidden p.Q γ)
    (d : Proven (ProtectedNames.trial p))
    (b : Proven (.reg .part (.arr p.A (freshExit (p.Q.substS (Subst.ofRen Ren.wk).lift.lift)) .one)
      v (p.P.wk.and .fresh) η))
    (e : Proven (.eqReg K p.c.wk v (p.P.wk.and .fresh))) : Proven (ProducerTest.fresh p) :=
  Proofs.fresh ok d b e

end SSA.BasePreservation.Visibility
