module

public import Silmaril.SSA.Krishnaswami.Par.ChRace.Thms
public import Silmaril.SSA.Krishnaswami.Par.ChSound.Thms
public import Silmaril.SSA.Krishnaswami.Par.SafeSpawn.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/ChSpawn.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Regions that spawn, up to the choices of the scheduler (lab-assertions-par.md 10.10)

* `Le.join2`, `join2_assoc_le`, `join2_assoc_ge`: threads beside each other.
* `race_join2_le`, `race_join2_ge`: a race of `t₁ ∥ t₂` with `d`, and a race of `t₁` with the race of `t₂` with `d`,
  simulate each other.  The threads that they return are compared by the simulation.
* `RLe`, `REq`: the order and the equivalence of regions.  Two results are related if their
  values are equal and the thread of one simulates the thread of the other.
* `RLe.seqS`, `RLe.lift`, `RLe.close`, `RLe.spawnR`: the formers are monotone.
* `seqS_assoc`: `(c ;; k) ;; k'` and `c ;; (x ↦ k x ;; k')` are equivalent.
* `RLe.safe`, `REq.safe_iff`: equivalent regions have the same triples (10.9).
-/

@[expose] public section

universe u

namespace SSA

open Nom

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y Z : Type u}

attribute [local instance] instNominalPUnit

namespace Sched

variable {𝒮 : M.Sched}

/-- `J` is `e₁ ∥ e₂` as a thread, or one of its two branches. -/
def JForm (𝒮 : M.Sched) (e₁ e₂ J : Tree S.R PUnit.{u + 1}) : Prop :=
  ∃ T, 𝒮.IForm e₁ e₂ T ∧ J = T.bind fun _ => Tree.ret PUnit.unit

/-! ## The order and the equivalence of regions -/

variable (𝒮) in
/-- Two results of regions: the same value, and the second thread simulates the first. -/
def resLe (p p' : X × Th 𝔸 S) : Prop := p.1 = p'.1 ∧ 𝒮.Le Eq p.2.1 p'.2.1

variable (𝒮) in
/-- The order of regions: `c'` simulates `c`, and the threads they return are compared by the
simulation. -/
abbrev RLe (c c' : Tree S.R (X × Th 𝔸 S)) : Prop := 𝒮.Le 𝒮.resLe c c'

variable (𝒮) in
/-- The equivalence of regions: each simulates the other. -/
def REq (c c' : Tree S.R (X × Th 𝔸 S)) : Prop := 𝒮.RLe c c' ∧ 𝒮.RLe c' c

/-! ## Associativity of `;;` -/

section Assoc

variable (c : Tree S.R (X × Th 𝔸 S)) (k : X → Tree S.R (Y × Th 𝔸 S))
  (k' : Y → Tree S.R (Z × Th 𝔸 S))

variable (𝒮) in
/-- What `;; k'` does after a region that returns `q`. -/
noncomputable def thenS (q : Y × Th 𝔸 S) : Tree S.R (Z × Th 𝔸 S) :=
  (𝒮.race q.2.1 (k' q.1)).bind 𝒮.after

end Assoc

end Sched

end Machine

end SSA
