module

public import Silmaril.SSA.Refinement.ClosedOver.Defs
public import Silmaril.SSA.KrishnaswamiDec16.Compatibility.Total.Thms
import Silmaril.Proofs.SSA.Refinement.ClosedOver.Safety

/-!
# From local SC validity to safety of the non-atomic RA scheduler

New proofs of Neel Krishnaswami's proposal in *ssa-v2*, `notes/concurrent/ra/later.md` §8.
The return post may depend on the known names. No currency is needed for the idle frame.
-/

public section

namespace SSA.Refinement.ClosedOver

open Nom SepAlg Pool RAV
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem W Fml X : Type}
  [NomSepAlg 𝔸 Mem] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {R : Over M Mem} {sem : Fml → Set (Part 𝔸 W Fml)} {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
  {t₀ : 𝔸} {g : Part 𝔸 W Fml} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}

namespace Linked

/-- Start the simulation beside a specified idle frame at a named SC cut. -/
theorem init {s : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {k : Part 𝔸 W Fml}
    {τ : Tok 𝔸 Fml} {m : Mem} {V : RA.View 𝔸}
    (hv : ValidRuns M sem Post (fun _ => ∅) s c k) (hsub : s ⊆ D)
    (hs : Start (Pool.Env.still X g) D Tbl.nil t₀ k none .unit)
    (hf : FitsAt sem (Cfg.closed t₀ c k) g (R.erase m, τ)) (hc : R.CurAt V k.1 m) :
    Linked R sem Post t₀ g D (St.init (Tree.forget c), Views.init V) m (Cfg.closed t₀ c k) :=
  Proofs.init hv hsub hs hf hc

variable {c c' : St 𝔸 S X × Views 𝔸} {m m' : Mem} {B : Finset 𝔸}

/-- Match an actual step with the same binders, including any silent child retirement. -/
theorem forward (inv : Linked R sem Post t₀ g D c m σ) (hs : RPoolStep R.MR c m B c' m')
    (hd : Disjoint B D) :
    ∃ D' σ', RunG M sem g D σ B D' σ' ∧ Linked R sem Post t₀ g D' c' m' σ' :=
  Proofs.forward inv hs hd

/-- A step keeps the RA submemory of the idle frame, even when its binders meet D. -/
theorem step_frame (inv : Linked R sem Post t₀ g D c m σ) (hs : RPoolStep R.MR c m B c' m')
    {q : Mem} (hq : Sub q m) (hg : Sub (R.erase q) g.1) : Sub q m' :=
  Proofs.step_frame inv hs hq hg

/-- No finite prefix of the actual RA scheduler reaches a fault. Binders are unrestricted. -/
theorem excludes_faults (inv : Linked R sem Post t₀ g D c m σ) : ¬ RPoolFaults R.MR c m :=
  Proofs.excludes_faults inv

end Linked

variable {c : Tree (thrSigF 𝔸 Fml S).R X} {s : Finset 𝔸} {h : W} {m : Mem} {V : RA.View 𝔸}

/-- Closed adequacy for an SC main thread with no initial tokens and empty stop guarantee.
Its view must be current on the owned memory only. The rest of the memory is framed. -/
theorem not_faults (hv : ValidRuns M sem Post (fun _ => ∅) s c (h, emp)) (hc : R.CurAt V h m) :
    ¬ RPoolFaults R.MR (St.init (Tree.forget c), Views.init V) m :=
  Proofs.not_faults hv hc

/-- The entire legacy outcome set, with nominal returns and possible divergence. -/
theorem outR_erase (hv : ValidRuns M sem Post (fun _ => ∅) s c (h, emp)) (hc : R.CurAt V h m) :
    (outR R.MR (St.init (Tree.forget c), Views.init V) m).map
      (fun O => Option.map R.eraseRun '' O) =
        M.withSched.out (run (St.init (Tree.forget c))) (R.erase m) :=
  outR_erase_of_not_faults R (not_faults hv hc)

/-- Legacy outcomes omit deadlock. Compare it separately at the same start. -/
theorem deadlocks_iff (hv : ValidRuns M sem Post (fun _ => ∅) s c (h, emp)) (hc : R.CurAt V h m) :
    RPoolDeadlocks9BA R.MR (St.init (Tree.forget c), Views.init V) m ↔
      M.withSched.Blocked (run (St.init (Tree.forget c))) (R.erase m) :=
  rpoolDeadlocks_iff_blocked R (not_faults hv hc)

end SSA.Refinement.ClosedOver
