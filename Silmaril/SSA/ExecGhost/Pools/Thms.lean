module

public import Silmaril.SSA.ExecGhost.Pools.Defs
import Silmaril.Proofs.SSA.ExecGhost.Pools

/-! # Observation steps and lock-preserving erasure in Krishnaswami's pool -/

public section

namespace SSA.ExecGhost

open Nom Machine

variable {𝔸 W X : Type} {S : ActSig} [DecidableEq 𝔸]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {p : S.Kind → Kind} {R : Thread 𝔸 S X → Thread 𝔸 S X → Prop}
  {σ σ' τ τ' : St 𝔸 S X} {i : Thr 𝔸} {t u : Thread 𝔸 S X}

theorem done_of_erases (L : Link (Erases p) σ τ) (x : X) : σ.Done x → τ.Done x :=
  Proofs.done_of_erases L x

theorem bottom_of_erases (L : Link (Erases p) σ τ) (h : σ.tree i = some ⊥) :
    τ.tree i = some ⊥ :=
  Proofs.bottom_of_erases L h

theorem done_of_aligned (L : Link (Head p R) σ τ) (x : X) : τ.Done x → σ.Done x :=
  Proofs.done_of_aligned L x

theorem bottom_of_aligned (L : Link (Head p R) σ τ) (h : τ.tree i = some ⊥) :
    σ.tree i = some ⊥ :=
  Proofs.bottom_of_aligned L h

variable [Infinite 𝔸] [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W}
  {w w' : W} {B : Finset 𝔸}

theorem lift_aligned (L : Link R σ τ) (F : Link (Head p R) σ τ)
    (hs : M.PoolStep τ w B τ' w') (hd : Disjoint B (supp σ)) :
    ∃ σ', M.PoolStep σ w B σ' w' ∧ Link R σ' τ' :=
  Proofs.lift_aligned L F hs hd

theorem silent_step (hs : Silent p M w σ σ') : M.PoolStep σ w ∅ σ' w :=
  Proofs.silent_step hs

/-- Every observation strictly decreases the sum, regardless of scheduling. -/
theorem erase_silent (L : Link (Erases p) σ τ) (hs : Silent p M w σ σ') :
    Link (Erases p) σ' τ ∧ weight p σ' τ < weight p σ τ :=
  Proofs.erase_silent L hs

theorem valid_step (hv : Valid p M σ w) (hs : M.PoolStep σ w B σ' w') :
    Valid p M σ' w' :=
  fun τ v h => hv τ v (.step hs h)

/-- With names fresh for both states a step is copied or is one observation. -/
theorem erase_step (L : Link (Erases p) σ τ) (hv : Valid p M σ w)
    (hs : M.PoolStep σ w B σ' w') (hd : Disjoint B (supp τ)) :
    (∃ τ', M.PoolStep τ w B τ' w' ∧ Link (Erases p) σ' τ') ∨
      (B = ∅ ∧ w' = w ∧ Silent p M w σ σ') :=
  Proofs.erase_step L hv hs hd

/-- Exhaust the pending observations, including those of children about to stop. -/
theorem normalize (L : Link (Erases p) σ τ) (hv : Valid p M σ w) :
    ∃ σ', Relation.ReflTransGen (Silent p M w) σ σ' ∧ Valid p M σ' w ∧
      Link (Erases p) σ' τ ∧ Link (Head p (Erases p)) σ' τ :=
  Proofs.normalize L hv

theorem erase_fault (L : Link (Erases p) σ τ) (hv : Valid p M σ w) (hf : M.PoolFault σ w) :
    M.PoolFault τ w :=
  Proofs.erase_fault L hv hf

theorem lift_fault (F : Link (Head p R) σ τ) (hf : M.PoolFault τ w) : M.PoolFault σ w :=
  Proofs.lift_fault F hf

theorem erase_stuck (L : Link (Erases p) σ τ) (hv : Valid p M σ w) (hs : M.PoolStuck σ w) :
    M.PoolStuck τ w :=
  Proofs.erase_stuck L hv hs

theorem lift_stuck (F : Link (Head p R) σ τ) (hs : M.PoolStuck τ w) :
    M.PoolStuck σ w :=
  Proofs.lift_stuck F hs

omit [Infinite 𝔸] in
theorem link_init (ht : HasSupp t) (hu : HasSupp u) (h : R t u) :
    Link R (St.init t) (St.init u) :=
  Proofs.link_init ht hu h

/-- Even before the source catches up, every erased head is runnable. -/
theorem erased_kind (L : Link (Erases p) σ τ) (hv : Valid p M σ w)
    {a : (thrSig 𝔸 S).Act} {f : (thrSig 𝔸 S).R a → Thread 𝔸 S X}
    (ht : τ.tree i = some (Tree.node a f)) : classify p a.kind = .run :=
  Proofs.erased_kind L hv ht

end SSA.ExecGhost
