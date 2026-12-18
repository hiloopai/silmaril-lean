module

public import Silmaril.SSA.KrishnaswamiLiberalSound.Thread.PoolLiberalSound.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolInv.Thms
import Silmaril.Proofs.SSA.StageValid.Liberal

/-! Faults on the two sides of Neel Krishnaswami's liberal simulation.
See `docs/ssa/ssa-v2/comparisons/stage-valid.md`. -/

public section

universe u

namespace SSA.Pool.StageValid

open Nom SepAlg
open SSA.Ve4af7af9.SC.Pool (LibJoinF libJoinF_reach)
open SSA.SC.Pool (LibSt)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  {W Fml X : Type u} [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
  {π : FinPerm 𝔸} {m : Cfg 𝔸 S W Fml X}
  {v : Finset 𝔸 × Cfg 𝔸 S W Fml X × LibSt 𝔸 S W Fml X E.Q}
  {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}

/-- At a related state a local fault in the real, merged pool is exactly
a fault of an outside or old thread. The reservations may differ. Token
separation ensures each thread is read with its own run token. -/
theorem joined_fault_iff (w1 : NomSepAlg.W1 𝔸 W) (eqv : M.Equivariant)
    (semEq : ∀ (θ : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → θ • p ∈ sem (θ • φ))
    (rel : LibJoinF M sem E G π v u m) :
    LFault M sem u.1 u.2.1 ↔ LFault M sem v.1 v.2.1 ∨ LFault M sem v.1 v.2.2.pool :=
  Proofs.joined_fault_iff w1 eqv semEq rel

/-- Real soundness implies soundness of the outside pool beside the
liberal observer and excludes faults of its old threads at *every*
reachable liberal state. This direction uses the author's run simulation
and does not require an equivariant marking. -/
theorem liberal_sound (w1 : NomSepAlg.W1 𝔸 W) (eqv : M.Equivariant) (noInv : M.NoInvent)
    (pers : ∀ a, M.PersAct a) (loc : ∀ a, M.LocalAct a)
    (semEq : ∀ (θ : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → θ • p ∈ sem (θ • φ))
    (tok : TokNamed sem) (named : E.Named G) (F : E.Q → Prop)
    (rel : LibJoinF M sem E G π v u m) (sound : Sound M sem E u) :
    let L := SSA.SC.Pool.Env.liberal M sem E F
    Sound M sem L v ∧ ∀ w, (sys M sem L).Reach v w → ¬ LFault M sem w.1 w.2.2.pool :=
  Proofs.liberal_sound w1 eqv noInv pers loc semEq tok named F rel sound

end SSA.Pool.StageValid
