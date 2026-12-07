module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Bounds.Realization.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.BoundsRealization

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Bounds.Realization

open Silmaril.Logic.Smt.Uflia (Model)
open Decl
open GuardBinding.Semantics (Valuation)

/-- The null recognizer and both total selector paths use the *same* typed
model and exact site. Off-constructor fields come from that model. -/
theorem ingredients (M : Model Signature) (h : Datatype M)
    (name : String) (i : Site) (found : site? name = some i) :
    ((project M h).pointer name).isNull = unary M testerDecl (const M i) ∧
    ((project M h).pointer name).provenance (project M h).offProvenance = unary M provDecl (const M i) ∧
    ((project M h).pointer name).address (project M h).offAddress =
      unary M indexDecl (unary M addressDecl (const M i)) :=
  Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.BoundsRealization.ingredients M h name i found

/-- Interpretation of an exact comparison in `Bounds.realize` agrees with
its fixed typed term under constructor/accessor coherence. This neither
supplies `M` from a native solver model nor asserts that the comparison holds. -/
theorem checked_ref {p : LinkedPacket} {s : Side} {i : Nat} {q : Bounds.Linked p s i}
    (link : LinkedSite q) (M : Model Signature) (h : Datatype M)
    (v : Valuation) (other : Replay.Model) :
    Replay.Holds p.nodes (Bounds.realize v (project M h) other) i ↔ M.Holds (bound s link.site) :=
  Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.BoundsRealization.checked_ref link M h v other

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Bounds.Realization
