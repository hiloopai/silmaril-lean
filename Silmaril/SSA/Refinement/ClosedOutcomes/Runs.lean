module

public import Silmaril.SSA.Refinement.ClosedOutcomes.Simulation.Thms
import Silmaril.Proofs.SSA.Refinement.ClosedOutcomes.Runs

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

/-- Reflect a closed run, keeping its binders on exit. -/
theorem run_back {B : Finset 𝔸} (hrun : RunG M sem g D σ B D' σ') :
    ∀ (σs : St 𝔸 S X) (w : W), Related M sem Post t₀ g D σs w σ →
      ∃ σs' w', Related M sem Post t₀ g D' σs' w' σ' ∧ M.PoolReaches σs w σs' w' ∧
      ∀ x, σs'.Done x → M.PoolExits σs w B x w' :=
  Proofs.run_back hrun

/-- Match scheduler reachability up to renaming, keeping Post on the pool side. -/
theorem reach_forward (hE : M.Equivariant) (hr : M.PoolReaches σs w σs' w')
    (π : FinPerm 𝔸) (hR : Related M sem Post t₀ g D (π • σs) (π • w) σ) :
    ∃ ρ : FinPerm 𝔸, ∃ B D' σ', RunG M sem g D σ B D' σ' ∧
      Related M sem Post t₀ g D' (ρ • σs') (ρ • w') σ' :=
  Proofs.reach_forward hE hr π hR

/-- No instantaneous scheduler fault. -/
theorem no_fault (hR : Related M sem Post t₀ g D σs w σ) : ¬ M.PoolFault σs w :=
  Proofs.no_fault hR

/-- No scheduler run can fault. -/
theorem excludes_faults (hE : M.Equivariant) (hR : Related M sem Post t₀ g D σs w σ) :
    ¬ M.withSched.Faults (run σs) w :=
  Proofs.excludes_faults hE hR

/-- Exact exits with the run binders. No name-invention law is needed. -/
theorem exits (hE : M.Equivariant) (hR : Related M sem Post t₀ g D σs w σ) {o : Res 𝔸 (X × W)} :
    M.withSched.ExitsTo (run σs) w o ↔
      ∃ (B D' : Finset 𝔸) (σ' : Cfg 𝔸 S W Fml X) (x : X) (p : Part 𝔸 W Fml) (w' : W)
        (τ' : Tok 𝔸 Fml), RunG M sem g D σ B D' σ' ∧ σ'.pool.dom = ∅ ∧
          σ'.out.val t₀ = some (x, p) ∧ FitsAt sem σ' g (w', τ') ∧ o = Res.mk B (x, w') :=
  Proofs.exits hE hR

/-- Normalize exit binders using NoInvent. -/
theorem ends (hE : M.Equivariant) (hI : M.NoInvent) (hR : Related M sem Post t₀ g D σs w σ)
    (hw : supp w ⊆ D) {o : Res 𝔸 (X × W)} :
    M.withSched.ExitsTo (run σs) w o ↔
      ∃ (σ' : Cfg 𝔸 S W Fml X) (x : X) (p : Part 𝔸 W Fml) (w' : W) (τ' : Tok 𝔸 Fml),
        Ends M sem (Pool.Env.still X g) D σ .unit σ' .unit ∧
        σ'.out.val t₀ = some (x, p) ∧ FitsAt sem σ' g (w', τ') ∧
        o = Res.mk (supp (x, w') \ D) (x, w') :=
  Proofs.ends hE hI hR hw

/-- Divergence includes bottom and infinite steps. Silent retirement cannot diverge. -/
theorem divergence (hE : M.Equivariant) (hR : Related M sem Post t₀ g D σs w σ) :
    M.withSched.Diverges (run σs) w ↔ DivAt M sem (Pool.Env.still X g) D σ .unit .unit :=
  Proofs.divergence hE hR

end Related

variable {s : Finset 𝔸} {c d : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml}
  {h f : W} {τ : Tok 𝔸 Fml}

/-- Choose enough known names for an arbitrary token-free frame. -/
theorem Related.joined (hW : NomSepAlg.W1 𝔸 W) (hv : ValidRuns M sem Post (fun _ => ∅) s c (h, emp))
    (hj : Join h f w) (t : 𝔸) :
    ∃ D, s ⊆ D ∧ supp w ⊆ D ∧ Start (Pool.Env.still X ((f, emp) : Part 𝔸 W Fml)) D Tbl.nil t (h, emp) none .unit ∧
      Related M sem Post t (f, emp) D (St.init (Tree.forget c)) w (Cfg.closed t c (h, emp)) :=
  Proofs.joined hW hv hj t

/-- Run validity suffices to exclude scheduler faults in every frame. -/
theorem not_faults (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    (hv : ValidRuns M sem Post (fun _ => ∅) s c (h, emp)) (hj : Join h f w) :
    ¬ M.withSched.Faults (run (St.init (Tree.forget c))) w := by
  obtain ⟨_, _, _, _, hr⟩ := Related.joined hW hv hj (Classical.arbitrary 𝔸)
  exact Related.excludes_faults hE hr

end SSA.Refinement.ClosedOutcomes
