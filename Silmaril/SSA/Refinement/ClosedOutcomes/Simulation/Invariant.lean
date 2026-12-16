module

public import Silmaril.SSA.Refinement.ClosedOutcomes.Simulation.Defs
import Silmaril.Proofs.SSA.Refinement.ClosedOutcomes.Invariant

/-!
**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §§4.6, 4.12
at `865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`. See `NOTICES/KrishnaswamiSSA`.
Silmaril adapts his SC `Thread/PoolClosed3–6` simulation to validity on runs.
-/

public section

namespace SSA.Refinement.ClosedOutcomes

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

universe u

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
  {D D' : Finset 𝔸} {σs σs' : St 𝔸 S X} {w w' : W} {σ σ' : Cfg 𝔸 S W Fml X}

namespace Related

theorem whole_eq (hR : Related M sem Post t₀ g D σs w σ) {z : Part 𝔸 W Fml} (hF : FitsAt sem σ g z) :
    ∃ τ : Tok 𝔸 Fml, z = (w, τ) := by
  obtain ⟨τ, fit⟩ := hR.whole
  exact ⟨τ, hF.prod.func fit.prod⟩

/-- The current pool satisfies the original indexed postcondition. -/
theorem ok (hR : Related M sem Post t₀ g D σs w σ) : OkAt M sem Post (fun _ => ∅) t₀ D σ :=
  (hR.future (.refl D σ)).1

/-- The outbox condition at the next step already rules out a live child return. -/
theorem ret_only (hR : Related M sem Post t₀ g D σs w σ) {t : 𝔸} {x : X}
    {p : Part 𝔸 W Fml} (ht : σ.pool.val t = some (Tree.ret x, p)) : t = t₀ :=
  Proofs.ret_only hR ht

/-- Initial scheduler correspondence needs only tree support and the main id. -/
theorem init_corr {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml}
    (hc : Supports (↑D : Set 𝔸) c) (ht₀ : t₀ ∈ D) :
    Corr t₀ D (St.init (Tree.forget c)) (Cfg.closed t₀ c k) :=
  Proofs.init_corr hc ht₀

/-- Start the simulation in a named fitting closed pool. -/
theorem init (hW : NomSepAlg.W1 𝔸 W) {s : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml} {τ : Tok 𝔸 Fml}
    (hv : ValidRuns M sem Post (fun _ => ∅) s c k) (hsub : s ⊆ D)
    (hstart : Start (Pool.Env.still X g) D Tbl.nil t₀ k none .unit)
    (hfit : FitsAt sem (Cfg.closed t₀ c k) g (w, τ)) :
    Related M sem Post t₀ g D (St.init (Tree.forget c)) w (Cfg.closed t₀ c k) :=
  Proofs.init hW hv hsub hstart hfit

/-- Advance on a supplied step, including silent retirement, given the successor correspondence. -/
theorem of_step {t : 𝔸} {B N : Finset 𝔸} (hR : Related M sem Post t₀ g D σs w σ)
    (hst : Step M sem σ g t B N σ') (hd : Disjoint B (D ∪ supp w))
    (hw : ∃ τ' : Tok 𝔸 Fml, FitsAt sem σ' g (w', τ'))
    (hc : Corr t₀ (D ∪ N ∪ supp w) σs' σ') :
    Related M sem Post t₀ g (D ∪ N ∪ supp w) σs' w' σ' :=
  Proofs.of_step hR hst hd hw hc

/-- Local node permission is available without continuation safety. -/
theorem noFault (hR : Related M sem Post t₀ g D σs w σ) {t c p} (h : σ.pool.val t = some (c, p)) :
    ¬ ThrFault M sem D c p (σ.tok.val t) :=
  fun bad => hR.ok.nofault ⟨t, c, p, h, bad⟩

end Related
end SSA.Refinement.ClosedOutcomes
