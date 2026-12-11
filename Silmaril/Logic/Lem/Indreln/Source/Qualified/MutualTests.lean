module

import all Silmaril.Logic.Lem.Shallow.Standard
import Silmaril.Logic.Lem.Shallow.Batch
import Silmaril.Logic.Lem.Indreln.Source.Qualified.Read
import Silmaril.Logic.Lem.Indreln.Source.Qualified.Whole
meta import Lean.Util.CollectAxioms

/-! # Two equal dictionary types and a cycle between two original predicates -/

namespace Silmaril.Logic.Lem.Indreln.Source.Qualified.MutualTests
open Core Indreln.Positive
open scoped Shallow

private def files := lem_files% ["rel.lem" => "class (L 'a) val left : 'a -> bool end
class (M 'a) val right : 'a -> bool end
indreln [seed : forall 'a. L 'a, M 'a => 'a -> bool]
and [found : forall 'a. L 'a, M 'a => 'a -> bool]
  intro : forall x. (if left x then false else right x) ==> seed x
and copy : forall x. seed x ==> found x
and back : forall x. found x ==> seed x
"]

variable (t : Surface.Target) (ht : t = .hol ∨ t = .isabelle)
private def prep := (Shallow.success (Standard.prepare t files.val) (by rcases ht with rfl | rfl <;> lem_rfl)).val
private noncomputable def opts := over (prep t ht) (checked t)
private noncomputable def linked :=
  files.link _ _ (opts t ht) (by rcases ht with rfl | rfl <;> lem_rfl)

private noncomputable def job := (CrossTarget.Scheduled.sites (linked t ht).development.files).getLast
  (by rcases ht with rfl | rfl <;> decide +kernel)

private noncomputable def batchAt {target fs} (p : Standard.Prepared target)
    (b : Elaboration.DevelopmentWith (rules p) p.types fs) (j : CrossTarget.Scheduled.Site b.world) :=
  let w := j.before
  let hr := j.through.rules_eq.symm.trans b.files.extension.rules_eq
  let hd := j.through.types_eq.symm.trans b.files.extension.types_eq
  let c := context p (base p) w hr
  let go := (over p (checked target)).runGroup w hr hd
  let fuel := 4 * (files.val.head?.get (by lem_rfl)).source.utf8ByteSize + 1
  checked target 256 w c j.scope j.decl j.pub (fun ps => (Elaboration.synthGroup w go j.scope.visible ps fuel).plain)

private noncomputable def batch := (batchAt (prep t ht) (linked t ht).development (job t ht)).get
  (by rcases ht with rfl | rfl <;> lem_rfl)

private theorem on : (job t ht).before.rules = some (rules (prep t ht)) :=
  (job t ht).through.rules_eq.symm.trans (linked t ht).development.files.extension.rules_eq
attribute [local irreducible] job prep batch linked
private theorem receipt :
    (job t ht).after.frame = ((batch t ht).after (lengths (prep t ht)) (on t ht)).frame := by
  rcases ht with rfl | rfl <;> lem_rfl

private noncomputable def observed :
    Evidence (prep t ht) (job t ht).before.frame (job t ht).after.frame
      (job t ht).scope (job t ht).decl (job t ht).pub :=
  ⟨_, rfl, _, on t ht, base (prep t ht), HEq.rfl, batch t ht, (receipt t ht).symm⟩

private def Settled {t : Surface.Target} {r : Standard.Prepared t} {z : Elaboration.World}
    (j : CrossTarget.Scheduled.Site z) (a : Evidence r j.before.frame j.after.frame j.scope j.decl j.pub) :=
  let e := a.symbols.comp j.suffix.hom
  (∀ i, z.familyAt (a.batch.key i) = some ((a.batch.header.family i).map e)) ∧
    (Development.runtime z).reduct e = ⟨a.prev.types, a.batch.package.reference⟩ ∧
    a.batch.family.Specifies a.prev.runtime a.batch.package.reference

private theorem settled {t : Surface.Target} {r : Standard.Prepared t} {z : Elaboration.World}
    (j : CrossTarget.Scheduled.Site z) (a : Evidence r j.before.frame j.after.frame j.scope j.decl j.pub) :
    Settled j a :=
  ⟨(a.linked j.suffix).1, (a.linked j.suffix).2, a.batch.specifies (by simp [a.on])⟩

private theorem least : Settled (job t ht) (observed t ht) :=
  settled _ _

/-- Expose the exact premise as a function of candidate predicates,
ordered dictionaries and rule arguments. -/
private def view? {w c s d pub k} (b : Batch k w c s d pub) (j : Nat) :
    Option ((sc : Scheme) × ((δ : TyEnv sc.arity) → @Val _ w.types δ sc.body)) := do
  let some v := Numeric.Adapter.witness? b.header.base.scheme.ranges | none
  if h : j < b.rs.length then
    letI := w.types
    let r := (b.family.group v).rule ⟨j, h⟩
    let I := b.header.inputs v
    let σ := b.header.sig v
    let A := Ty.arrows r.locals .bool
    let B := Ty.arrows I.tel.types A
    return ⟨⟨_, Ty.arrows (predicateTypes σ) B⟩, fun δ =>
      Curried.curry δ (predicateTypes σ) B fun ys =>
        Curried.curry δ I.tel.types A fun ds =>
          Curried.curry δ r.locals .bool fun xs =>
            r.premise.denote w.runtime δ (b.header.value v w.runtime δ)
              (Source.Positive.toSource (I.width _ _) (Binders.extend (Binders.extend ys ds) xs))⟩
  else none

private abbrev p : Ty 1 := .arr (.param 0) .bool
private abbrev slot := p.prod .bool
private abbrev sc : Scheme := ⟨1, .arr p (.arr p (.arr slot (.arr slot p)))⟩

private def reading {T : TypeModel} (k : Fin 3) (δ : TyEnv 1) : @Val _ T δ sc.body :=
  fun seed found l r x =>
    match k.val with
    | 0 => if (show Bool from l.1 x) then false else r.1 x
    | 1 => seed x
    | _ => found x

private theorem ordered (k : Fin 3) :
    view? (observed t ht).batch k.val = some ⟨sc, @reading (observed t ht).prev.types k⟩ := by
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases ht with rfl | rfl <;> rcases hk with rfl | rfl | rfl <;> lem_rfl

private theorem different {T : TypeModel} (x : Bool) :
    let g := @reading T 0 (fun _ => ⟨Bool, false⟩) id id
    g (fun _ => true, true) (fun _ => false, true) x ≠
      g (fun _ => false, true) (fun _ => true, true) x := by
  intro g eq
  cases eq

run_cmd do
  for n in [``monotone_of_direct, ``receipt, ``least, ``ordered, ``different] do
    for ax in ← Lean.collectAxioms n do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {n}"

end Silmaril.Logic.Lem.Indreln.Source.Qualified.MutualTests
