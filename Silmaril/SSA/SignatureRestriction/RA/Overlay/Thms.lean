module

public import Silmaril.SSA.SignatureRestriction.Action.Thms
public import Silmaril.SSA.KrishnaswamiRuns.RA.RelabelPool.Thms
import Silmaril.Proofs.SSA.SignatureRestriction.RA.Overlay

/-! Restrict both machines of Krishnaswami's RA overlay, preserving the memory algebra. -/

@[expose] public section

namespace SSA.SignatureRestriction.Viewed

open Nom RAV SepAlg Machine

variable {𝔸 W Mem : Type} [DecidableEq 𝔸] [Infinite 𝔸]
  [NomSepAlg 𝔸 W] [NomSepAlg 𝔸 Mem] {S U : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (U.Arg k)] [∀ k, Nominal 𝔸 (U.Ret k)]
  {M : Machine 𝔸 U W} {f : ActSig.Hom 𝔸 S U} (hf : f.RetBij) (R : Over M Mem)

/-- Pull back an RA overlay. Only the viewed and unviewed machines change.
The equation allows a designated reduct as the unviewed machine. -/
noncomputable def overlay {L : Machine 𝔸 S W} (e : L = M.restrict f) : Over L Mem where
  w1 := R.w1
  erase := R.erase
  erase_smul := R.erase_smul
  erase_join := R.erase_join
  join_of_erase := R.join_of_erase
  erase_split := R.erase_split
  erase_split_unique := R.erase_split_unique
  supp_erase := R.supp_erase
  lift := R.lift
  vlift := R.vlift
  erase_lift := R.erase_lift
  supp_lift := R.supp_lift
  supp_vlift := R.supp_vlift
  MR := R.MR.restrict f.withView
  equivariant := restrict_equivariant R.equivariant f.withView
  noInvent := restrict_noInvent R.noInvent f.withView
  localAct _ := localAct hf.withView (R.localAct _)
  Cur := R.Cur
  cur_mono := R.cur_mono
  cur_smul := R.cur_smul
  cur_emp := R.cur_emp
  cur_join := R.cur_join
  cur_lift := R.cur_lift
  act_fault k a V m h := (R.MR.restrict_step_eq_none f.withView _ m).mpr
    (R.act_fault _ _ V m ((M.restrict_step_eq_none f ⟨k, a⟩ _).mp (e ▸ h)))
  act_erase k a _ _ _ _ _ _ h := by
    subst L
    exact Proofs.erase_step hf R k a h
  act_lift k a _ _ ok _ _ _ hs ha hv hm := by
    exact Proofs.lift_step hf R k a ok (e ▸ hs) ha hv hm
  act_safe k a _ _ _ _ hc hj ok := mt (R.MR.restrict_step_eq_none f.withView _ _).mp
    (R.act_safe _ _ hc hj (mt (M.restrict_step_eq_none f ⟨k, a⟩ _).mpr (e ▸ ok)))
  act_cur k a _ _ _ _ hc hj ok _ _ _ _ hs := by
    exact Proofs.current_step hf R k a hc hj (e ▸ ok) hs

end SSA.SignatureRestriction.Viewed
