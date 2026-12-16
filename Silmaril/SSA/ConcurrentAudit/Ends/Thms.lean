module

public import Silmaril.SSA.ConcurrentAudit.Ends.Defs
import Silmaril.Proofs.SSA.ConcurrentAudit.Ends

/-! New proofs of Neel Krishnaswami's T4 objection to allowing
deterministic forks. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.ConcurrentAudit.Ends

open Machine

theorem precise : Precise sem () := Proofs.precise

theorem equivariant : M.Equivariant := ExecGhost.choice_equivariant heap_equivariant

theorem noInvent : M.NoInvent := Proofs.noInvent

theorem localAct : ∀ a, M.LocalAct a := Proofs.localAct

/-- Only fresh fork replies matter. The trees can disagree at zero. -/
theorem typed :
    M.TEq sem (fun _ => Set.univ) (fun _ => ∅) {0} (pick true) (pick false) input :=
  Proofs.typed

/-- The first segment ends at two distinct forks, even up to bound names. -/
theorem two_ends : ¬ M.OneOut (Tree.cut (pick true)) input.1 := Proofs.two_ends

/-- With the hypothetical generators, the constant choice is det-safe. -/
theorem det :
    M.PiSafe sem M.psiDet gen (fun _ => Set.univ) (fun _ => ∅) {0} (pick false) input :=
  Proofs.det

/-- Changing one continuation invalidates the effect at the same type. -/
theorem not_det :
    ¬ M.PiSafe sem M.psiDet gen (fun _ => Set.univ) (fun _ => ∅) {0} (pick true) input :=
  Proofs.not_det

/-- Thus the generator premise of the pinned `keepsSeg_det` cannot be dropped. -/
theorem not_keepsSeg : ¬ M.KeepsSeg sem M.psiDet gen := Proofs.not_keepsSeg

end SSA.ConcurrentAudit.Ends
