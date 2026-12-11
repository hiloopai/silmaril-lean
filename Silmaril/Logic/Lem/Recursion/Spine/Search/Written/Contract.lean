module

public import Silmaril.Logic.Lem.Recursion.Spine.Search.Written.Thms
public import Silmaril.Logic.Lem.Recursion.Targets.Closed
import Silmaril.Proofs.Logic.Lem.Recursion.Spine.Search.Written.Targets

/-! # The selected completion at the linked symbol -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Search.Written
open Core Elaboration Reconstruction
open Recursion.Clauses.Written (Assumptions)
open Recursion.Source.Written.Curried (singleton singletonTrees)
open Lem.Standard.Denotation.Whole (inputLaw input_iff)
variable {w v : World} {s : Scope} {t : Surface.Target} {e : Extension w v} {b : Source.Binding}
    {loc : Surface.Span} {ts : Surface.Targets}

inductive Contract (t : Surface.Target) : Whole.Contract where
  | search {w v : World} {e : Extension w v} {s loc ts b}
      (g : Reading t e s b) (active : selected t ts) :
      Contract t e s (Source.Written.decl loc ts [b]) (publication b) (singleton b g.context)

def Reading.installation (g : Reading t e s b) (active : selected t ts) :
    Whole.Installation (Contract t) e s (Source.Written.decl loc ts [b]) (publication b) :=
  ⟨_, .search g active, singletonTrees g.tree⟩

/-- At the actual symbol, the induced target equations constrain exactly
the nonempty cases. This equivalence does not assume a saved-body equation. -/
theorem Reading.targets_iff (g : Reading t e s b) {I : TypeModel} (N : @Model I v.frag)
    {m : Recursion.Clauses.Written.Meanings g.lex s [] I}
    (h : Views g.origin.plan (N.reduct e.hom)) (ok : Assumptions g.lex s [] (N.reduct e.hom) m) :
    ClosedTargets g.sides N ↔ ∀ δ, ∃ miss, g.Equation δ miss (N.reduct e.hom) m (N _ g.exported.symbol δ) :=
  Proofs.targets_iff g N h ok

def Reading.Solves (g : Reading t e s b) (N : Interpretation v.frag) : Prop :=
  letI := N.types
  let M := N.terms.reduct e.hom
  N.terms _ g.exported.symbol = g.origin.plan.body.value M ∧
    ∀ m, Assumptions g.lex s [] M m → Views g.origin.plan M →
      (∀ δ f, g.Equation δ (fun _ => (g.origin.v.denote δ).point) M m f ↔ f = N.terms _ g.exported.symbol δ) ∧
      ClosedTargets g.sides N.terms

inductive Aligned (t : Surface.Target) {w v : World} {e : Extension w v} {s : Scope} (N : Interpretation v.frag) :
    {d : Surface.Decl} → {p : Publication} → Whole.Installation (Contract t) e s d p → Prop where
  | search {loc : Surface.Span} {ts : Surface.Targets} {b}
      (g : Reading t e s b) (active : selected t ts) :
      g.Solves N → Aligned t N (g.installation (loc := loc) active)

def meaning (t : Surface.Target) : Lem.Standard.Denotation.Whole.Meaning (Contract t) :=
  fun x N => Aligned t N x

theorem Reading.solves (g : Reading t e s b) {A C N} (ok : N ∈ (Development.follow A e C).admitted) :
    g.Solves N :=
  ⟨g.exported.equation ok, fun _ a h =>
    let law := fun δ f => (g.point_iff δ h a f).trans
      (Iff.of_eq (congrArg (f = ·) (congrFun (g.exported.equation ok).symm δ)))
    ⟨law, (g.targets_iff _ h a).mpr (fun δ => ⟨_, (law δ _).mpr rfl⟩)⟩⟩

theorem Reading.valid (g : Reading t e s b) (active : selected t ts) (A : Development.InstallPolicy) :
    inputLaw A (meaning t) (g.installation (loc := loc) active) :=
  (input_iff _).mpr fun _ _ ok => .search g active (g.solves ok)

end Silmaril.Logic.Lem.Recursion.Spine.Search.Written
