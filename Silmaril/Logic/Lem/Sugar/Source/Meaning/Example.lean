module

import Silmaril.Logic.Lem.Sugar.Source.Meaning.Standard
import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Mixed.Thms
import all Silmaril.Logic.Lem.Sugar.Source.Meaning.Read
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Read a logical quantifier while its interpretation is still abstract -/

namespace Silmaril.Logic.Lem.Sugar.Source.Meaning.Example
open Core Elaboration Reconstruction.Expression
open scoped Shallow

private def files := lem_files% ["all.lem" => "val every : forall 'a. ('a -> bool) -> bool
  let every f = forall x. match (x, f x) with (_,b) -> b end", "use.lem" => "import All module Q = All"]

variable (target : Surface.Target) (ok : target = .hol ∨ target = .isabelle)
  (q : (D : TypeModel) → Lem.Standard.Predicates D)
private def d := files.standardWith target (some q) (by rcases ok with rfl | rfl <;> lem_rfl)
private def sig : Elaboration.Signature := ⟨["a"], .arr (.arr (.param 0) .bool) .bool⟩

private def checkLink {target ss} (link : Lem.Standard.Linked target ss) :=
  let b := link.development
  let p := link.prepared
  let prop := fun ns =>
    (standard p (.refl _) b.world b.files.extension.rules_eq b.files.extension.types_eq ns sig.params).sum
      (Read.Mixed.proposer (Read.Mixed.standard link) sig.params ns 8)
  Read.definition? b ["Use","Q","every"] sig _ _ (fun ns => (prop ns).step) 8

private def result := (checkLink (d target ok q)).get (by rcases ok with rfl | rfl <;> lem_rfl)

private abbrev b := (d target ok q).development
private abbrev p := (d target ok q).prepared
private abbrev w := (b target ok q).world

private abbrev other := Read.Mixed.standard (d target ok q)

private def cfg :=
  let k := kit (p target ok q) (.refl _) (w target ok q)
    (b target ok q).files.extension.rules_eq (b target ok q).files.extension.types_eq
  (p target ok q).sugar.config (w target ok q).frame (result target ok q).ns sig.params k

example :
    let u := result target ok q
    Lowers (w target ok q) u.ns sig.params [] Fin.elim0 u.rhs.val sig.result (u.value.saved u.available).erase :=
  (result target ok q).result.lowers (Licensed.sum
    (standard_licensed (p target ok q) (.refl _) _ (b target ok q).files.extension.rules_eq _ sig.params _)
    (Read.Mixed.licensed (other target ok q) _))

variable (A : HOL.Pointed) (f : A.carrier → Bool)

private noncomputable def direct : (A.carrier → Bool) → Bool :=
  letI := (p target ok q).types
  let hd := (b target ok q).files.extension.types_eq
  (result target ok q).result.tree.denote ((w target ok q).runtimeAt hd) (fun _ => A)
    (Handler.sum (valueAt (cfg target ok q) hd (fun _ => A))
      (Read.Mixed.meaning (other target ok q) (result target ok q).ns (fun _ => A))) (fun i => i.elim0)

private theorem laws {W : World} {D : TypeModel} {r : Rules} (hr : W.rules = some r) (hd : W.types = D) :
    (W.runtimeAt hd).reduct W.data = Data.model ∧ (W.runtimeAt hd).reduct W.lists = Lists.model := by
  cases hd; exact ⟨W.dataLaw (by simp [hr]), W.listsLaw (by simp [hr])⟩

private theorem exported : (result target ok q).value.apply (fun _ => A) = direct target ok q A :=
  letI := (p target ok q).types
  let hs := laws (b target ok q).files.extension.rules_eq (b target ok q).files.extension.types_eq
  (result target ok q).denotes _ _ hs.1 hs.2
    (Realizes.sum (realizesAt (cfg target ok q) _ (fun _ => A)) (Read.Mixed.realizes (other target ok q) _ _))

private theorem direct_eq : direct target ok q A f = (q (p target ok q).types).val _ .all (fun _ => A) f := by
  rw [← exported]
  rcases ok with rfl | rfl <;> lem_rfl

private theorem spec : direct target ok q A f = true ↔ ∀ x, f x = true := by
  rw [direct_eq, (q _).property]
  simp only [Indreln.Compile.quantifierModel, decide_eq_true_eq]
  rfl

example (V : HOL4.FromLem.Family.Vocabulary 1) (stem : String) :
    let u := result .hol (.inl rfl) q
    u.value.readHOL4 u.available V stem (fun _ => A) f = true ↔ ∀ x, f x = true := by
  intro u
  erw [u.value.readHOL4_eq u.available V stem (fun _ => A), exported .hol (.inl rfl) q A]
  exact spec .hol (.inl rfl) q A f

example :
    let u := result .isabelle (.inr rfl) q
    u.value.readIsabelle u.available (fun _ => A) f = true ↔ ∀ x, f x = true := by
  intro u
  erw [u.value.readIsabelle_eq u.available (fun _ => A), exported .isabelle (.inr rfl) q A]
  exact spec .isabelle (.inr rfl) q A f

end Silmaril.Logic.Lem.Sugar.Source.Meaning.Example
