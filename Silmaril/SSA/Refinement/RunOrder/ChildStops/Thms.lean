module

public import Silmaril.SSA.Refinement.Reorder.Principal.Thms
public import Silmaril.SSA.Refinement.RunValidityBridge.Posts
public import Silmaril.SSA.Refinement.SchedulerAdequacy.Prefixes
public import Silmaril.SSA.KrishnaswamiGuarded.Conc.ChildStops.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Conc.Mach.Thms

/-!
# The domain of SC refinement on regions

Neel Krishnaswami, *ssa-v2*, concurrent refinement §§4.11–13.
Combine his child-stop theorem at `899e2461` with Silmaril's principal
stop and outbox tests. See `docs/ssa/ssa-v2/comparisons/run-domain.md`.
-/

public section

namespace SSA.Refinement.RunOrder

open Nom Pool
open scoped ProdAlg

universe u

section Trees

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D : Finset A} {p : Part A W F} {c : Tree (thrSigF A F S).R X}

variable (hw : NomSepAlg.W1 A W)
  (hs : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))

include hw hs in
/-- With no principal stops allowed, the outbox test is the only additional
obligation on the fault-free domain. The return post may depend on known names. -/
theorem valid_iff_returns {Q : Finset A → Set (X × Part A W F)} :
    ValidRuns M sem Q (fun _ => ∅) D c p ↔
      NoFault.Domain M sem (fun _ => ∅) D c p ∧ Outbox.Returns M sem Q (fun _ => ∅) D c p := by
  rw [RunValidity.Bridge.monotone_iff_outbox monotone_const, NoFault.valid_iff]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, Reorder.no_principal_stop hw hs h.1⟩⟩

include hw hs in
/-- If no child can return, fault freedom gives validity for unrestricted
returns. Children may block or diverge. -/
theorem childStops_iff (hc : Tree.ChildStops c) :
    ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D c p ↔
      NoFault.Domain M sem (fun _ => ∅) D c p := by
  rw [valid_iff_returns hw hs]
  exact ⟨And.left, fun h => ⟨h, SchedulerAdequacy.childStops_returns hc⟩⟩

end Trees

/-- At a region denotation the domains agree without any typing premise. -/
theorem region_iff {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
    {S : Sig} {I : Guarded.Ref.Model A S W} {T : Guarded.Ref.ThrModel I.toInterpretation}
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (hw : NomSepAlg.W1 A W)
    (r : Guarded.Ref.CTm T Γ ξ l .reg) (γ : I.env Γ) (D : Finset A) (p : Part A W T.Fml) :
    ValidRuns I.Mt T.sem (fun _ => Set.univ) (fun _ => ∅) D (r.den γ) p ↔
      NoFault.Domain I.Mt T.sem (fun _ => ∅) D (r.den γ) p :=
  childStops_iff hw T.sem_smul (r.den_childStops γ)

end SSA.Refinement.RunOrder
