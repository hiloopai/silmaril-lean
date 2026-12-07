module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Complete.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Thms
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdictComplete

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse

open Cat

theorem selector_of_check {n : Nat} {η : Env n} {inv : Fin n → Fin n} (ok : checkSelector η inv = true) :
    SelectorAgreement η inv := checkedSelector ok

theorem sbRfLeaves_of_check {c : CatSource.Capture} (ok : checkSbRfLeaves c = true) : SbRfLeaves c :=
  checkedSbRfLeaves ok

theorem remainingLeaves_of_check {c : CatSource.Capture} (ok : checkRemainingLeaves c = true) : RemainingLeaves c :=
  checkedRemaining ok

/-- The actual `sb_rf` template follows from the selected RF map and the
constructed strict clock, not a check of that root's truth. -/
theorem sbRf_template_of_source {n : Nat} {η : Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (source : RC11.OrdinaryChecks η) (selector : SelectorAgreement η inv)
    (c : CatSource.Capture) (leaves : SbRfLeaves c) (a b : V) :
    (template c "sb_rf" a.val b.val).any (fun tree =>
      ExactRf.Semantics.evalTreeWith (algebra x) c.rf.ast 56 tree == some (.bool true)) = true :=
  sbRfSource built source selector c leaves a b

/-- Completeness for the five ordinary families and the three PSC definition
families on this load/store, empty-active-SC/fence cut. Coverage and leaf
shapes are syntactic premises; no template or root truth is assumed. -/
theorem templates_of_source {n : Nat} {η : Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (source : RC11.OrdinaryChecks η) (selector : SelectorAgreement η inv)
    (c : CatSource.Capture) (cover : coverage c = true) (sb : SbRfLeaves c) (leaves : RemainingLeaves c) :
    proveTemplates c x = true :=
  templatesSource built source selector c cover sb leaves

/-- Attach the composed source result to the actual indexed installed roots.
No other definition, base batch, flag, or full solver-model claim follows. -/
theorem holds_of_source {n : Nat} {η : Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (source : RC11.OrdinaryChecks η) (selector : SelectorAgreement η inv)
    (c : CatSource.Capture) (en : Enumerator.Capture) (link : indexed c en = true)
    (sb : SbRfLeaves c) (leaves : RemainingLeaves c) : Holds c x :=
  holds_of_checks c en x link (templates_of_source built source selector c
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp link).1).2 sb leaves)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse
