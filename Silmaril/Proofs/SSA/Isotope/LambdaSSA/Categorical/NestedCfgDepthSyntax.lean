module

public import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Coherence.NestedCfg.Admission.Finite.MultiNested.Depth.Defs
import Silmaril.Proofs.SSA.Isotope.LambdaSSA.Categorical.NestedCfgAdmissionSyntax
import Silmaril.SSA.Isotope.LambdaSSA.Categorical.Coherence.NestedCfg.Trim.Check.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.LabelRenaming.Restriction.Check.Thms

/-! # Successful bounded checks recover a recursive table certificate -/

public section

universe v

namespace Silmaril.Proofs.SSA.Isotope.LambdaSSA.Categorical.NestedCfgDepthSyntax

open Silmaril.Isotope.LambdaSSA Silmaril.Isotope.LambdaSSA.Semantics.Categorical
open Silmaril.Isotope.LambdaSSA.NestedAdmission.Finite.MultiNested.Depth

variable {Φ : Type v} [HasTy Φ (Ty Empty)]

theorem checked {d : Nat} (shape : Shape d) {Γ : VCtx (Ty Empty)} {out : RouteLayout Empty}
    {r s : Region Φ} (ok : check? shape Γ out r = some s) : TableCheck Γ out r s := by
  induction d generalizing Γ out r s with
  | zero => cases shape
  | succ d ih =>
      cases shape with
      | table mask children =>
          simp only [check?, Option.bind_eq_some_iff] at ok
          obtain ⟨table, restricted, ok⟩ := ok
          split at ok <;> try contradiction
          rename_i written
          simp only [Option.bind_eq_some_iff] at ok
          obtain ⟨entry, entryRoute, rows, rowRoutes, ok⟩ := ok
          split at ok <;> try contradiction
          rename_i paths
          cases Option.some.inj ok
          refine .table mask (fun i => (children i).tag) table (CfgRestriction.check?_sound restricted)
            written entryRoute (fun i => ?_) (fun i => by simpa using List.all_eq_true.mp paths i (List.mem_finRange _))
          have row := Region.checkFamily_some rowRoutes i
          cases tag : children i with
          | ordinary =>
              rw [tag] at row
              exact .ordinary row
          | selected tag' child =>
              rw [tag] at row
              obtain ⟨body, chosen, done⟩ := Option.bind_eq_some_iff.mp row
              exact .selected (NestedCfgAdmissionSyntax.selected_tag chosen) (ih child done)

end Silmaril.Proofs.SSA.Isotope.LambdaSSA.Categorical.NestedCfgDepthSyntax
