module

public import Silmaril.SSA.StageObservers.Defs
import Silmaril.Proofs.SSA.StageObservers.Restriction

/-! Restrict the observer or scheduler of Neel Krishnaswami's SC pools. -/

public section

universe u

namespace SSA.Pool.StageObservers
open Nom SepAlg
open scoped Pointwise ProdAlg
open StageForward (Full Active)

/-- The restricted observer excludes every collection label. -/
theorem noncollecting_withoutCollection {𝔸 W Fml Y : Type u} {E : Env 𝔸 W Fml Y} :
    Noncollecting (withoutCollection E) :=
  fun _ _ _ _ _ _ _ _ _ edge => edge.2 _ _ _ _ rfl

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Y : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml Y} {t : 𝔸} {s : Full S E}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Y] in
/-- Any permitted pool step needs an active peer. -/
theorem PeerStep.has_peer {v : Full S E} (step : PeerStep M sem E t s v) :
    ∃ i, i ≠ t ∧ i ∈ s.2.1.pool.dom := by
  cases step with
  | mk other _ act _ => exact ⟨_, other, act.mem_pool⟩

variable [MulAction (FinPerm 𝔸) E.Q]
  {Q : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

/-- Removing all collections commutes with permutations fixing the reserved names. -/
theorem named_withoutCollection {G : Finset 𝔸} (h : E.Named G) : (withoutCollection E).Named G :=
  Proofs.named_withoutCollection h

omit [MulAction (FinPerm 𝔸) E.Q] in
/-- On an infinite marked suffix, a valid active principal rules out any pending result. -/
theorem inf_withoutCollection
    (valid : Valid M sem E Q Sp t s) (inf : (sys M sem E).Inf s) (active : Active M sem E t s) :
    (sys M sem (withoutCollection E)).Inf s :=
  Proofs.inf_withoutCollection valid inf active

omit [MulAction (FinPerm 𝔸) E.Q] [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Y] in
/-- Restore the original observer without changing any state of the restricted system. -/
theorem sim_withoutCollection :
    Sys.Sim (sys M sem (withoutCollection E)) (sys M sem E) Eq :=
  Proofs.sim_withoutCollection

omit [MulAction (FinPerm 𝔸) E.Q] [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Y] in
/-- Restore the principal's steps. Observer moves, including their marks, are unchanged. -/
theorem sim_peers : Sys.Sim (peers M sem E t) (sys M sem E) Eq :=
  Proofs.sim_peers

omit [MulAction (FinPerm 𝔸) E.Q] [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Y] in
/-- As long as the ID is reserved, an absent principal cannot reappear.
Pending results are allowed. -/
theorem peers_of_absent (res : t ∈ s.1) (absent : t ∉ s.2.1.pool.dom) (inf : (sys M sem E).Inf s) :
    (peers M sem E t).Inf s :=
  Proofs.peers_of_absent res absent inf

omit [MulAction (FinPerm 𝔸) E.Q] [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Y] in
/-- A reserved principal needed on every marked suffix must remain active there. -/
theorem active_of_needed (res : t ∈ s.1) (needed : NeedsPrincipal M sem E t s) :
    Active M sem E t s :=
  Proofs.active_of_needed res needed

end SSA.Pool.StageObservers
