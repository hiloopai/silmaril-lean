module

public import Silmaril.Logic.Lem.Datatype.Nested.Mutual.Whole
public import Silmaril.Logic.Lem.Shallow.Notation
import all Silmaril.Logic.Lem.Datatype.Nested.Mutual.Source
import all Silmaril.Logic.Lem.Datatype.Positive.Branching.Whole
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # A mutual substitution across two distinct heads -/

namespace Silmaril.Logic.Lem.Datatype.Nested.Mutual.Example
open Shallow Positive.Branching
set_option maxRecDepth 80000

@[expose] public section
def src := lem_files% ["pair.lem" => "type upper 'a = U of 'a | Across of lower (upper 'a)
and lower 'a = L of 'a | Back of upper (lower 'a)
let tip : upper bool = Across (L (U true))
assert yes : match tip with | Across (L (U b)) -> b | _ -> false end
assert no : match tip with | Across (L (Across _)) -> true | _ -> false end"]

def decls := (src.val.flatMap Source.typeGroups).head?.getD []
def batch := (success (Mutual.elaborate ["Pair"] .initial decls) (by lem_rfl)).val
def plan := prepare batch .unit
def target (hol : Bool) := if hol then Surface.Target.hol else .isabelle

def linked (hol : Bool) :=
  src.link _ _ (plan.withPatterns (target hol)).hooks (by cases hol <;> lem_rfl)

def claim (hol b : Bool) :=
  namedClaim (linked hol).development ["Pair", if b then "yes" else "no"]
    (by cases hol <;> cases b <;> lem_rfl)

theorem observed (hol b : Bool) : (claim hol b).claim.run = b := by
  cases hol <;> cases b <;> lem_rfl

private theorem covered (hol : Bool) :
    ((plan.reader (target hol)).files? (linked hol).development.files rfl rfl).isSome := by
  cases hol <;> lem_rfl

private theorem occurrence : Elaboration.InSources src.val ["Pair"] (.types decls) :=
  ⟨_, .head _, "Pair", by lem_rfl, .head⟩

theorem declared (hol : Bool) :
    ∃ s l p w, s.path = ["Pair"] ∧ p.valid s ∧ plan.Declaration w s
      ⟨l, .types decls⟩ p (linked hol).development.world.frame :=
  Prepared.declaredIn (linked hol).development occurrence

/-- All four installed constructors witness the induction rule in the final world. -/
theorem induction (hol : Bool) :
    let v := (linked hol).development.world.frame
    ∃ h : plan.schema.labels.Realizes v.types, ∀ δ P, LinkedClosed (v := v) h δ P ↔ ∀ e x, P e x := by
  obtain ⟨_, _, _, _, _, _, ok⟩ := declared hol
  obtain ⟨h, all⟩ := installed ok
  exact ⟨h, linked_iff h all⟩

attribute [local irreducible] linked
open Reconstruction.Whole

set_option maxHeartbeats 900000 in
/-- Both target rooms reflect each original assertion of either
selection. There is one matched source history per selection. -/
theorem whole (hol : Bool) :
    let dev := (linked hol).development
    let S := Development.adapted dev
    ∃ (x : BatchTree (plan.source (target hol)) (target hol) (linked hol).inputs (Reconstruction.eraseBuild dev))
      (ok : x.Matches (plan.alignment (target hol))),
      ∀ b, ∃ u ∈ goals dev x ok, u.claim = (claim hol b).claim.obligation ∧
        (u.Holds (Development.runtime u.claim.origin) (Prepared.direct dev u) ↔ b = true) ∧
        (∀ V, ((Development.hol4 V).I.obj S).Entails ∅ (HOL4.FromLem.Family.sentence V u.claim.sentence) ↔ b = true) ∧
        ((Development.isabelle.I.obj S).Entails ∅ (ToIsabelle.translate u.claim.sentence) ↔ b = true) := by
  let dev := (linked hol).development
  obtain ⟨x, ok⟩ := (plan.reader (target hol)).covers dev rfl rfl (covered hol)
  exact ⟨x, ok, fun b => observation dev x ok (claim hol b) b (observed hol b)⟩

end
end Silmaril.Logic.Lem.Datatype.Nested.Mutual.Example
