module

public import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.CatSource.Semantics.Projection
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf.Semantics.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PointerSupport.Semantics.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.TargetBounds.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardBinding.Semantics.Decision.Thms

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.CatSource.Semantics

open ExactRf.Semantics (Event Read ReadResult src primitive)
open GuardBinding.Semantics (observe)

variable {t : TypedBranch.Capture} {o : Observations} {first : Nat} {u : Upstream} {es : List Emission}
  {k : Certificate t o first u es} {d : Dependencies.Capture} {g : GuardBinding.Capture}
  {s : Dependencies.StaticActivity k d g} {m : MemoryAssertions.Capture} {r : ExactRf.Capture}
  {l : ExactRf.Linked s m r} {c : Capture}
  {loc : SameLocation.Capture} {p : PointerSupport.Capture} {w : WritePayload.Capture} {bnd : TargetBounds.Capture}

private theorem candidates (v : Valuation) (read : Read) (facts : ReadResult v.rf read) :
    (src v.rf read).val = 0 ∨ (src v.rf read).val = 1 ∨
      (src v.rf read).val = 3 ∨ (src v.rf read).val = 4 := by
  rcases facts.payload with h|⟨i,h,_⟩
  · exact Or.inl h.1
  · rw [h]
    exact (by decide : ∀ i : WritePayload.Semantics.Ordinary,
      (WritePayload.Semantics.row i).val = 0 ∨ (WritePayload.Semantics.row i).val = 1 ∨
      (WritePayload.Semantics.row i).val = 3 ∨ (WritePayload.Semantics.row i).val = 4) i

private theorem ordinaryValue (v : Valuation) (r : Read) (facts : ReadResult v.rf r)
    (i : WritePayload.Semantics.Ordinary) (source : src v.rf r = WritePayload.Semantics.row i) :
    primitive v.rf r = .specified (ExactRf.Semantics.literal i) := by
  rcases facts.payload with h|⟨j,h,payload⟩
  · have nz := (by decide : ∀ i : WritePayload.Semantics.Ordinary, (WritePayload.Semantics.row i).val ≠ 0) i
    exact False.elim (nz ((congrArg Fin.val source).symm.trans h.1))
  · have inj : ∀ i j : WritePayload.Semantics.Ordinary,
        WritePayload.Semantics.row i = WritePayload.Semantics.row j → i = j := by decide
    have same := inj i j (source.symm.trans h)
    subst j
    exact payload

/-- Exclude an initial/stale source using one concrete intermediate of the
actual `fr` and coherence compositions, not a CAT closure assumption. -/
private theorem noOldSource (ln : Linked l c) (v : Valuation) (cat : Holds v c)
    (read w newer : Nat) (readBound : read < 6) (wBound : w < 6)
    (readAct : v.rf.act read = true) (sourceAct : v.rf.act w = true) (newAct : v.rf.act newer = true)
    (rt : v.rf.ty read = .load) (picked : (v.rf.inverse read).val = w)
    (order : v.relation "mo!176" w newer = true)
    (p1 : (newer,read) ∈ seqPairs) (p2 : (newer,read) ∈ hbPairs)
    (p3 : (read,newer) ∈ frPairs) (p4 : (read,newer) ∈ ecoPairs)
    (p5 : (newer,newer) ∈ coherencePairs) : False := by
  have fr := fr_step ln v cat read newer p3 readAct newAct w wBound sourceAct rt picked order
  have eco := eco_step ln v cat read newer p4 readAct newAct (Or.inr fr)
  have sb := po_sb ln v cat newer read p1 newAct readAct
  have hb := hb_step ln v cat newer read p2 newAct readAct sb
  exact coh_step ln v cat newer newer p5 newAct read readBound readAct hb eco

set_option maxHeartbeats 2000000 in
theorem selectedProof (ln : Linked l c) (rf : ExactRf.Semantics.Attributed l)
    (ptr : PointerSupport.Semantics.Attributed s m loc p)
    (write : WritePayload.Semantics.Attributed k.shape m p w) (target : TargetBounds.Linked s m bnd)
    (v : Valuation) (cat : Holds v c) (rs : ExactRf.Semantics.Holds v.rf r)
    (ps : PointerSupport.Semantics.Holds v.rf.pnvi p) (ws : WritePayload.Semantics.Holds v.rf.write w)
    (ls : SameLocation.Holds v.rf.pnvi.location loc) (setup : TargetBounds.Holds bnd v.rf.guard)
    (bind : GuardBinding.Semantics.Holds v.rf.guard g) (compare : k.shape.body.compare = 17) : Selected v := by
  have gAct := rf.guards v.rf rs 2
  have rAct := rf.guards v.rf rs 5
  have zeroAct := rf.guards v.rf rs 0
  have prefixAct := rf.guards v.rf rs 1
  have yesAct := rf.guards v.rf rs 3
  have noAct := rf.guards v.rf rs 4
  change v.rf.act 2 = true at gAct
  change v.rf.act 5 = true at rAct
  change v.rf.act 0 = true at zeroAct
  change v.rf.act 1 = true at prefixAct
  change v.rf.act 3 = v.rf.pnvi.decision at yesAct
  change v.rf.act 4 = !v.rf.pnvi.decision at noAct
  have guardTy : v.rf.ty 2 = .load := rf.types v.rf rs 2
  have resultTy : v.rf.ty 5 = .load := rf.types v.rf rs 5
  have zeroTy : v.rf.ty 0 = .store := rf.types v.rf rs 0
  have prefixTy : v.rf.ty 1 = .store := rf.types v.rf rs 1
  have yesTy : v.rf.ty 3 = .store := rf.types v.rf rs 3
  have sl (i j : Event) (ai : v.rf.act i.val = true) (aj : v.rf.act j.val = true) :=
    ptr.activeSameLoc v.rf.pnvi ps ls i j
      ((rf.guards v.rf rs i).symm.trans ai ▸ PointerSupport.Semantics.observedActive s v.rf.pnvi i)
      ((rf.guards v.rf rs j).symm.trans aj ▸ PointerSupport.Semantics.observedActive s v.rf.pnvi j)
  have bound := initialClock ln v cat
  have z1 : v.coClock 0 < v.coClock 1 := by rw [bound]; exact positiveClock ln v cat 1 (by simp)
  have z3 : v.coClock 0 < v.coClock 3 := by rw [bound]; exact positiveClock ln v cat 3 (by simp)
  have m01 := mo_step ln v cat 0 1 (by decide) zeroAct prefixAct zeroTy prefixTy (sl 0 1 zeroAct prefixAct) z1
  have gd := rf.reads ptr write target v.rf rs ps ws setup 0
  have rd := rf.reads ptr write target v.rf rs ps ws setup 1
  have guardSource : src v.rf 0 = 1 := by
    apply Fin.ext
    rcases candidates v 0 gd with hg|hg|hg|hg
    · exact False.elim (noOldSource ln v cat 2 0 1 (by decide) (by decide) gAct zeroAct prefixAct
        guardTy hg m01 (by decide) (by decide) (by decide) (by decide) (by decide))
    · exact hg
    · have x := gd.sourceActive
      change (v.rf.inverse 2).val = 3 at hg
      rw [show src v.rf 0 = 3 from Fin.ext hg] at x
      have active : v.rf.act 3 = true := (rf.guards v.rf rs 3).trans x
      have s23 := po_sb ln v cat 2 3 (by decide) gAct active
      have c23 := sb_rf_step ln v cat 2 3 (by decide) gAct active (Or.inl s23)
      have c32 := sb_rf_step ln v cat 3 2 (by decide) active gAct (Or.inr ⟨guardTy,hg⟩)
      exact False.elim (lt_asymm c23 c32)
    · have x := gd.sourceActive
      change (v.rf.inverse 2).val = 4 at hg
      rw [show src v.rf 0 = 4 from Fin.ext hg] at x
      have active : v.rf.act 4 = true := (rf.guards v.rf rs 4).trans x
      have s24 := po_sb ln v cat 2 4 (by decide) gAct active
      have c24 := sb_rf_step ln v cat 2 4 (by decide) gAct active (Or.inl s24)
      have c42 := sb_rf_step ln v cat 4 2 (by decide) active gAct (Or.inr ⟨guardTy,hg⟩)
      exact False.elim (lt_asymm c24 c42)
  have gv : primitive v.rf 0 = .specified 17 := ordinaryValue v 0 gd 0 guardSource
  have signed : Branch.signed k.shape.global 17 := by
    unfold Branch.signed
    rw [target.minShape, target.maxShape]
    decide
  have load : observe v.rf.guard s.link.guardLoad = some (.loaded (.specified 17)) := by
    rw [s.decision.1]
    change some (GuardBinding.Semantics.Value.loaded (primitive v.rf 0)) = _
    rw [gv]
  have range := target.forces v.rf.guard setup
  have takeYes := TypedBranch.GuardBinding.Semantics.Decision.linkedDecisionValue s.link s.decision
    v.rf.guard bind range.1 range.2.1 range.2.2 signed load
  rw [compare,s.decision.2.1] at takeYes
  change some (GuardBinding.Semantics.Value.bool v.rf.pnvi.decision) =
    some (GuardBinding.Semantics.Value.bool true) at takeYes
  have choice : v.rf.pnvi.decision = true := by simpa only [Option.some.injEq,GuardBinding.Semantics.Value.bool.injEq] using takeYes
  have ay : v.rf.act 3 = true := yesAct.trans choice
  have an : v.rf.act 4 = false := by simp [noAct,choice]
  have l13 := sl 1 3 prefixAct ay
  have l31 := sl 3 1 ay prefixAct
  have diff := apart_step ln v cat 1 3 (by decide) prefixAct ay l13
  have forward : v.coClock 1 < v.coClock 3 := by
    rcases lt_or_gt_of_ne diff with f|rev
    · exact f
    · have m31 := mo_step ln v cat 3 1 (by decide) ay prefixAct yesTy prefixTy l31 rev
      have e31 := eco_step ln v cat 3 1 (by decide) ay prefixAct (Or.inl m31)
      have h13 := hb_step ln v cat 1 3 (by decide) prefixAct ay (po_sb ln v cat 1 3 (by decide) prefixAct ay)
      exact False.elim (coh_step ln v cat 1 1 (by decide) prefixAct 3 (by decide) ay h13 e31)
  have m03 := mo_step ln v cat 0 3 (by decide) zeroAct ay zeroTy yesTy (sl 0 3 zeroAct ay) z3
  have m13 := mo_step ln v cat 1 3 (by decide) prefixAct ay prefixTy yesTy l13 forward
  have resultSource : src v.rf 1 = 3 := by
    apply Fin.ext
    rcases candidates v 1 rd with hg|hg|hg|hg
    · exact False.elim (noOldSource ln v cat 5 0 3 (by decide) (by decide) rAct zeroAct ay
        resultTy hg m03 (by decide) (by decide) (by decide) (by decide) (by decide))
    · exact False.elim (noOldSource ln v cat 5 1 3 (by decide) (by decide) rAct prefixAct ay
        resultTy hg m13 (by decide) (by decide) (by decide) (by decide) (by decide))
    · exact hg
    · have active := rd.sourceActive
      rw [show src v.rf 1 = 4 from Fin.ext hg] at active
      exact False.elim (Bool.false_ne_true (an.symm.trans ((rf.guards v.rf rs 4).trans active)))
  exact ⟨guardSource, gv, ay, an, resultSource, ordinaryValue v 1 rd 1 resultSource, forward, m13⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.CatSource.Semantics
