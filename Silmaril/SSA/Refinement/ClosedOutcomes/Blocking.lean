module

public import Silmaril.SSA.Refinement.ClosedOutcomes.Defs
public import Silmaril.SSA.Refinement.ClosedOutcomes.Runs
import Silmaril.Proofs.SSA.Refinement.ClosedOutcomes.Blocking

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

open DeadlockOutcomes

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- With a still observer the older open blocking test splits into two may-events. -/
theorem blockedAt_iff (fit : Fits sem σ g)
    (nf : ∀ {B K τ}, RunG M sem g D σ B K τ → ¬ LFault M sem K τ) :
    BlockedAt M sem (Pool.Env.still X g) D σ .unit .unit ↔
      StuckAt M sem (Pool.Env.still X g) D σ .unit .unit ∨ ReachesEmpty M sem g D σ :=
  Proofs.blockedAt_iff fit nf

/-- The scheduler sees both ways of blocking. This version needs no I0. -/
theorem Related.blocking (hE : M.Equivariant) {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml}
    (hinit : Related M sem Post t₀ g D (St.init (Tree.forget c)) w (Cfg.closed t₀ c k)) :
    M.withSched.Blocked (run (St.init (Tree.forget c))) w ↔
      BlockedAt M sem (Pool.Env.still X g) D (Cfg.closed t₀ c k) .unit .unit :=
  Proofs.blocking hE hinit

variable {s : Finset 𝔸} {c d : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml}
  {h f : W} {τ : Tok 𝔸 Fml}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- I0 rules out a reachable defined action with zero outcomes. Faulting actions are distinct. -/
theorem not_reachesEmpty (h0 : ∀ a w, M.step a w ≠ some ∅) : ¬ ReachesEmpty M sem g D σ := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, he⟩
  exact h0 _ _ he

/-- P5 without I0. The two events can overlap and can have different witnesses. -/
theorem Related.blocked_iff (hE : M.Equivariant)
    (hr : Related M sem Post t₀ g D (St.init (Tree.forget c)) w (Cfg.closed t₀ c k)) :
    M.withSched.Blocked (run (St.init (Tree.forget c))) w ↔
      StuckAt M sem (Pool.Env.still X g) D (Cfg.closed t₀ c k) .unit .unit ∨
      ReachesEmpty M sem g D (Cfg.closed t₀ c k) :=
  (Related.blocking hE hr).trans
    (blockedAt_iff ⟨_, hr.whole.choose_spec⟩ fun path => (hr.future path).1.nofault)

/-- P5 for the joint deadlock observation of the proposed order. -/
theorem blocked_iff_stuckAt (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    (h0 : ∀ a w, M.step a w ≠ some ∅) (hv : ValidRuns M sem Post (fun _ => ∅) s c k)
    (hd : s ⊆ D) (he : Start (Pool.Env.still X g) D Tbl.nil t₀ k none .unit)
    (hf : FitsAt sem (Cfg.closed t₀ c k) g (w, τ)) :
    M.withSched.Blocked (run (St.init (Tree.forget c))) w ↔
      StuckAt M sem (Pool.Env.still X g) D (Cfg.closed t₀ c k) .unit .unit :=
  (Related.blocked_iff hE (Related.init hW hv hd he hf)).trans (or_iff_left (not_reachesEmpty h0))

end SSA.Refinement.ClosedOutcomes
