module

import Silmaril.Logic.Lem.Sugar.Standard.Logical.Thms
import Silmaril.Logic.Lem.Sugar.Source.Meaning.Standard
import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Mixed.Thms
import Silmaril.Logic.Lem.Classes.Reconstruction.Linked.Thms
import all Silmaril.Logic.Lem.CrossTarget.Scheduled.Thms
import all Silmaril.Logic.Lem.Sugar.Source.Meaning.Read
import all Silmaril.Logic.Lem.Shallow.Standard
import all Init.Data.List.Sort.Basic

/-! # Reading the mixed set image at its original dictionary telescope

The unsigned declaration is from tests/ident_backend/basic_exprs.lem
at 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd (NOTICES/Lem/LICENSE).
The local prelude selects the same inactive class and pair prerequisites.
-/

namespace Silmaril.Logic.Lem.Tests.SugarImage
open Sugar.Source.Meaning (kit standard standard_licensed valueAt realizesAt)
open Core Elaboration Reconstruction.Expression
open Classes.Reconstruction.Linked
open scoped Shallow
set_option maxRecDepth 60000

private def inputs := lem_files% ["basic_classes.lem" =>
  "class (SetType 'a) val {ocaml} cmp : 'a -> bool end
   instance forall 'a 'b. SetType 'a, SetType 'b => (SetType ('a * 'b))
     let cmp x = true
   end",
  "basic_exprs.lem" =>
  "open import Basic_classes
   let test51 s1 s2 = { ( x,y ) | forall ( x IN s1 ) ( y MEM s2 ) | true }"]

example : inputs.val.getLast?.map Surface.File.source =
    (Sugar.Standard.Logical.Basic.query .test51).2.val.getLast?.map
      (fun f => "open import Basic_classes\n   " ++ f.source) := by lem_rfl

variable (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle)
    (q : (D : TypeModel) → Lem.Standard.Predicates D)
private def project := inputs.standardWith t (some q) (by rcases ok with rfl | rfl <;> lem_rfl)
private abbrev link := CrossTarget.Spine.standard (project t ok q)
private abbrev sig : Elaboration.Signature :=
  ⟨["#0","#1"], Sugar.Standard.Logical.Basic.cross.body⟩
private def cls := Classes.Adapter.emptyClass Library.Collections.setType
private def needs : List (Classes.Requirement 2) := [⟨cls,0⟩, ⟨cls,1⟩]
private def path := ["Basic_exprs","test51"]

private def src := (source? (link t ok q) path sig needs 32).get (by rcases ok with rfl | rfl <;> lem_rfl)

-- Both prefixes lower to the same two Boolean arguments.
example : (source? (link t ok q) path sig needs.reverse 32).isNone := by
  rcases ok with rfl | rfl <;> lem_rfl

private def reading :=
  let u := src t ok q
  let p := (project t ok q).prepared
  let reader := standard p (.refl _) u.world u.origin.site.rules u.origin.site.types u.ns sig.params
  u.read? _ _ reader.step 16

private def answer := (reading t ok q).get (by rcases ok with rfl | rfl <;> lem_rfl)

private abbrev p := (project t ok q).prepared
private def cfg :=
  let u := src t ok q
  let k := kit (p t ok q) (.refl _) u.world u.origin.site.rules u.origin.site.types
  (p t ok q).sugar.config u.world.frame u.ns sig.params k

example :
    let u := src t ok q
    let s := qualified sig needs
    Lowers u.world u.ns sig.params (Classes.Adapter.slots s) (locals s) u.rhs.val sig.result
      (namedTerm s (answer t ok q).opened.val).erase :=
  (answer t ok q).result.lowers (standard_licensed (p t ok q) (.refl _) _ (src t ok q).origin.site.rules _ sig.params _)

private abbrev profile := qualified sig needs
private noncomputable def direct (δ : TyEnv sig.params.length) (xs : @Env _ _ (p t ok q).types δ (profile.domains Ty.param)) :=
  letI := (p t ok q).types
  let u := src t ok q
  let hd := u.origin.site.types
  (answer t ok q).result.tree.denote (u.world.runtimeAt hd) δ (valueAt (cfg t ok q) hd δ) (namedValues profile xs)

private theorem exported (δ : TyEnv sig.params.length) (xs : @Env _ _ (p t ok q).types δ (profile.domains Ty.param)) :
    letI := (p t ok q).types
    Curried.uncurry δ _ sig.result ((src t ok q).value.apply δ) xs = direct t ok q δ xs :=
  let u := src t ok q
  let laws := Read.Mixed.constructorsAt u.world u.origin.site.types u.origin.site.rules
  (answer t ok q).denotes δ _ laws.1 laws.2 (realizesAt (cfg t ok q) _ δ) xs

variable (A B : HOL.Pointed) (s : A.carrier → Bool) (ys : List B.carrier)
private abbrev types : TyEnv 2 := fun i => if i.val == 0 then A else B
private abbrev Args := @Env _ _ (p t ok q).types (types A B) (profile.domains Ty.param)

private def observe (v : @Val 2 (p t ok q).types (types A B) sig.result) : A.carrier × B.carrier → Bool :=
  let k := (p t ok q).sets
  cast (Sugar.Sets.carrier k (types A B) (.prod (.param 0) (.param 1)))
    (v (cast (Sugar.Sets.carrier k (types A B) (.param 0)).symm s) ys)

-- Removing the inactive arguments leaves the same function as
-- the reduced class-free example. Its two domains are independent.
private theorem agree (ds : Args t ok q A B) :
    observe t ok q A B s ys (direct t ok q _ ds) = Sugar.Standard.Logical.Basic.product t ok q A B s ys := by
  rw [← exported]
  rcases ok with rfl | rfl <;> lem_rfl

private theorem member (ds : Args t ok q A B) (x : A.carrier) (y : B.carrier) :
    observe t ok q A B s ys (direct t ok q _ ds) (x,y) = true ↔ s x = true ∧ y ∈ ys := by
  rw [agree t ok q A B s ys ds]
  exact Sugar.Standard.Logical.Basic.product_iff t ok q A B s ys x y

example (V : HOL4.FromLem.Family.Vocabulary 2) (stem : String) (ds : Args t ok q A B)
    (x : A.carrier) (y : B.carrier) :
    letI := (p t ok q).types
    let u := src t ok q
    let δ := types A B
    let has := fun f => observe t ok q A B s ys (Curried.uncurry δ _ sig.result f ds) (x,y) = true
    (has (u.value.readHOL4 u.available V stem δ) ↔ s x = true ∧ y ∈ ys) ∧
    (has (u.value.readIsabelle u.available δ) ↔ s x = true ∧ y ∈ ys) := by
  intro u δ has
  have h := member t ok q A B s ys ds x y
  rw [← exported] at h
  erw [u.value.readHOL4_eq u.available V stem δ, u.value.readIsabelle_eq u.available δ]
  exact ⟨h,h⟩

end Silmaril.Logic.Lem.Tests.SugarImage
