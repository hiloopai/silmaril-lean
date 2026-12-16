module

public import Silmaril.SSA.Refinement.SchedulerAdequacy.Prefixes
import Silmaril.Proofs.SSA.Refinement.SchedulerAdequacy.Prefixes
import Silmaril.Proofs.SSA.Refinement.SchedulerAdequacy.Lift
import Silmaril.Proofs.SSA.Refinement.SchedulerAdequacy.Erase

/-! Step correspondence for Neel Krishnaswami’s SC scheduler and annotated pool.
See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Refinement.SchedulerAdequacy

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 W Fml X : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D D' : Finset 𝔸} {σs σs' : St 𝔸 S X} {w w' : W} {σ σ' : Cfg 𝔸 S W Fml X}

/-- Any fitting whole has the scheduler state as its first projection. -/
theorem Match.whole_eq (hR : Match M sem t₀ g D σs w σ) {z : Part 𝔸 W Fml} (hF : FitsAt sem σ g z) :
    ∃ τ : Tok 𝔸 Fml, z = (w, τ) :=
  Proofs.whole_eq hR hF

/-- Retire a return or stop with no observable scheduler step or fresh name. -/
theorem Match.leave (hR : Match M sem t₀ g D σs w σ) {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (ht : σ.pool.val t = some (c, p)) (he : Ended (Tree.forget c)) :
    ∃ D' σ', GStep M sem g D σ ∅ D' σ' ∧ Match M sem t₀ g D' σs w σ' ∧
      σ'.pool = σ.pool.erase t :=
  Proofs.leave hR ht he

/-- Lift a particular fresh scheduler choice. Joining may require retiring the child first. -/
theorem Match.forward {B : Finset 𝔸} (hR : Match M sem t₀ g D σs w σ)
    (hs : M.PoolStep σs w B σs' w') (hd : Disjoint B D) :
    ∃ D₁ σ₁ D' σ', RunG M sem g D σ ∅ D₁ σ₁ ∧ GStep M sem g D₁ σ₁ B D' σ' ∧
      Match M sem t₀ g D' σs' w' σ' :=
  Proofs.forward hR hs hd

/-- A pool step erases to a scheduler step with the same bound names,
or a silent retirement which strictly decreases the number of live threads. -/
theorem Match.backward {B : Finset 𝔸} (hR : Match M sem t₀ g D σs w σ)
    (h : GStep M sem g D σ B D' σ') :
    (B = ∅ ∧ Match M sem t₀ g D' σs w σ' ∧ σ'.pool.dom.card < σ.pool.dom.card) ∨
      ∃ σs' w', M.PoolStep σs w B σs' w' ∧ Match M sem t₀ g D' σs' w' σ' :=
  Proofs.backward hR h

end SSA.Refinement.SchedulerAdequacy
