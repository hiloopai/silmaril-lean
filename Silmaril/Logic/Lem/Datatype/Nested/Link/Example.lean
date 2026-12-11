module

public import Silmaril.Logic.Lem.Datatype.Nested.Link.Goals
public import Silmaril.Logic.Lem.Development.Targets.Instances
public import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Datatype.Nested.Link.Goals
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Two original matches at different instantiations of the same unary type -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Nested.Link.Example
open Core Elaboration Shallow
set_option maxRecDepth 100000

def src := lem_files% ["client.lem" =>
  "type nest 'a = Stop | More of 'a * nest (nest 'a)
   let tip = More true (More Stop Stop)
   assert yes : match tip with | More b (More _ _) -> b | _ -> false end
   assert no : match tip with | More b Stop -> b | _ -> false end"]

def chosen : Option Family := do
  let f ← src.val.head?
  let ⟨_, .types [d]⟩ ← f.decls.head? | none
  return (← (check ["Client"] .initial d).toOption).val.family

def S := chosen.get (by lem_rfl)
def xs : S.Tag → String := fun c => if c.val = 0 then "Stop" else "More"
def target (hol : Bool) := if hol then Surface.Target.hol else .isabelle
def link (hol : Bool) :=
  linkFilesWith _ _ (Matching.withPatterns (S.realizes .unit) xs .initial (target hol)).hooks src.val

def linked (hol : Bool) := (link hol).toOption.get (by cases hol <;> lem_rfl)
def claim (hol b : Bool) := Shallow.namedClaim (linked hol) ["Client", if b then "yes" else "no"]
  (by cases hol <;> cases b <;> lem_rfl)

theorem observed (hol b : Bool) : (claim hol b).claim.run = b := by
  cases hol <;> cases b <;> lem_rfl

open Reconstruction.Whole

private theorem covered (hol : Bool) :
    ((Matching.reader (S.realizes .unit) xs .initial (target hol)).files? (linked hol).files rfl rfl).isSome := by
  cases hol <;> lem_rfl

theorem swapped (hol : Bool) :
    (linkFilesWith _ _ (Matching.withPatterns (S.realizes .unit)
      (fun c => if c.val = 0 then "More" else "Stop") .initial (target hol)).hooks src.val).toOption.isNone := by
  cases hol <;> lem_rfl

attribute [local irreducible] linked

/-- Both observations occur in one matching tree of the entire parsed file. -/
theorem whole (hol : Bool) :
    ∃ (x : BatchTree (Matching.profile (S.realizes .unit) xs .initial (target hol)) (target hol)
        src.val (Reconstruction.eraseBuild (linked hol)))
      (ok : x.Matches (Matching.alignment (S.realizes .unit) xs .initial (target hol))),
      ∀ b, ∃ u ∈ goals (linked hol) x ok, u.claim = (claim hol b).claim.obligation ∧
        (u.Holds (Development.runtime u.claim.origin) (Matching.direct (linked hol) u) ↔ b = true) := by
  obtain ⟨x, ok⟩ :=
    (Matching.reader (S.realizes .unit) xs .initial (target hol)).covers (linked hol) rfl rfl (covered hol)
  refine ⟨x, ok, fun b => ?_⟩
  obtain ⟨u, mem, eq⟩ := Matching.member (linked hol) (claim hol b) x ok
  exact ⟨u, mem, eq, (Matching.truth (linked hol) u eq).trans (by rw [observed])⟩

open Development

/-- The transfer is from the selected source tree. Both directions
use the model contract of the linked development. -/
theorem targets (hol b : Bool) :
    (∀ V, ((hol4 V).I.obj (adapted (linked hol))).Entails ∅
      (HOL4.FromLem.Family.sentence V (assertion (claim hol b).claim)) ↔ b = true) ∧
    ((isabelle.I.obj (adapted (linked hol))).Entails ∅
      (ToIsabelle.translate (assertion (claim hol b).claim)) ↔ b = true) :=
  (whole hol).elim fun _ covered => covered.elim fun _ both => (both b).elim fun u v =>
    Matching.targets (linked hol) u (congrArg Obligation.sentence v.2.1) v.2.2

end Silmaril.Logic.Lem.Datatype.Nested.Link.Example
