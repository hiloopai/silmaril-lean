module

public import Silmaril.Logic.Lem.Recursion.Clauses.Pats3
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers
import all Silmaril.Logic.Lem.Pattern.Linker.Constraints.Check
import all Silmaril.Logic.Lem.Pattern.Linker.Constraints.Mixed

public section
namespace Silmaril.Logic.Lem.Recursion.Clauses.Pats3.Proofs
open Core Elaboration Library
open scoped Shallow
set_option maxRecDepth 60000
set_option Elab.async false
variable (isa : Bool)
attribute [local irreducible] plan linked

private def prior? {u v : World} (k : Elaboration.Key) : Extension u v → Option (Σ w, Extension u w)
  | .add w x .. => if x = k then some ⟨w, .id w⟩ else none
  | .comp f g => prior? k f <|> (prior? k g).map (fun ⟨w, e⟩ => ⟨w, f.comp e⟩)
  | _ => none

private inductive Site where
  | payload | add | convert

private def Site.key : Site → Elaboration.Key
  | .payload => ["Pats3", "test44"]
  | .add => ["Num", "natAdd"]
  | .convert => ["Num", "natFromNumeral"]

private def earlier (o : Site) := (prior? o.key (linked isa).development.files.extension).get
  (by cases o <;> cases isa <;> lem_rfl)
attribute [local irreducible] earlier

-- The class numeral checker transports the whole component. The
-- library installer transports just the basis. Keep these inclusions
-- separate so conversion can identify the actual primitives at each site.
private def imports (o : Site) : Library.Adapter.Imports (plan isa).types (earlier isa o).1
    ((earlier isa o).2.types_eq.trans (plan isa).scalars.eq_types.symm) :=
  let p := plan isa
  let e := (earlier isa o).2
  letI := Scalar.types p.types
  let hd := e.types_eq.trans p.scalars.eq_types.symm
  let part := p.scalarPart (p.expressionPart.trans (std isa))
  let own := Library.Adapter.ownBasis (target isa) p.types
  if o matches .payload then
    let j : Component (Library.Adapter.rules (target isa) p.types) (policy isa) (Scalar.types p.types) :=
      Eq.ndrec (motive := fun D => Component (Library.Adapter.rules (target isa) p.types) (policy isa) D)
        part p.scalars.eq_types.symm
    includeThrough (j.includes e.rules_eq hd) own
  else
    let basis := p.scalars.eq_types.symm ▸ part.primitives
    includeThrough ((earlier isa o).1.includes e.rules_eq hd) (includeThrough basis own)

-- Retain even the empty type substitutions at the two call sites.
private def mono? (k : Elaboration.Key) (ty : Ty 0) : Option (Fin 0 → Ty 0) := do
  let b ← (linked isa).development.world.bodyAt k
  if h : b.scheme.arity = 0 then
    let rs : List (Ref _ 0) := h ▸ ToHOL.refs b.term
    rs.findSome? fun r =>
      if eq : r.scheme = ⟨0, ty⟩ then some (cast (congrArg (fun sc : Scheme => Fin sc.arity → Ty 0) eq) r.args)
      else none
  else none

private def assignment? (arith : Bool) : Option ((Fin 0 → Ty 0) × (Fin 0 → Ty 0)) := do
  let t : Ty 0 := if arith then Sum.add else .arr Scalar.numeral .nat
  let first ← mono? isa ["Pats3", "test45"] (.prod t .bool)
  let second ← (linked isa).development.files.jobs.findSome? fun j => do
    let .install s ⟨_, .instanceDef _ _ id ..⟩ p := j | none
    guard (components id == [if arith then "NumAdd" else "Numeral"])
    mono? isa (s.key (← p.metadata.head?)) t
  return (first, second)

private def assignment (arith : Bool) : TyEnv 0 :=
  let (first, second) := (assignment? isa arith).get (by cases isa <;> cases arith <;> lem_rfl)
  let δ : TyEnv 0 := fun i => @Ty.denote _ (plan isa).types Fin.elim0 (first i)
  fun i => @Ty.denote _ (plan isa).types δ (second i)

section
variable {B D : TypeModel} {v w : World} (hd : D = Scalar.types B) (hv : v.types = D)
  (i : Library.Adapter.Imports B v (hv.trans hd)) (δ : TyEnv 0)

private def read {a : Ty 0} (t : Term Scalar.fragment Fin.elim0 a) : @Val 0 D δ a :=
  letI := Scalar.types B
  @Term.value _ D _ _ (v.runtimeAt hv) (t.map i.scalar.hom) δ

private theorem addition : read hd hv i δ (Scalar.External.arithmetic .nat .add).term = Nat.add := by
  cases hd
  let _ := Scalar.types B
  unfold read Term.value
  erw [i.scalar.eval]
  rfl

private theorem numeral (hw : w.types = D) (j : Library.Adapter.Imports B w (hw.trans hd)) (k : Nat) :
    read hd hv i δ (Scalar.External.fromNumeral .nat).term (read hd hw j Fin.elim0 (Scalar.payload k)) = k := by
  cases hd
  let _ := Scalar.types B
  unfold read Term.value
  erw [i.scalar.eval, j.scalar.eval]
  rfl
end

private def raw (o : Site) {a : Ty 0} (t : Term Scalar.fragment Fin.elim0 a) (δ : TyEnv 0) :=
  read (plan isa).scalars.eq_types.symm (earlier isa o).2.types_eq (imports isa o) δ t

private def impl : Nat → Nat → Nat :=
  raw isa .add (Scalar.External.arithmetic .nat .add).term (assignment isa true)

private def num (k : Nat) : Nat :=
  raw isa .convert (Scalar.External.fromNumeral .nat).term (assignment isa false)
    (raw isa .payload (Scalar.payload k) Fin.elim0)

private theorem tested : test41 isa = impl isa := by cases isa <;> lem_rfl
private theorem base : test44 isa [] = num isa 0 := by cases isa <;> lem_rfl
private theorem peer (x : Nat) : test45 isa x = test41 isa x (num isa 2) := by cases isa <;> lem_rfl

theorem add_eq : test41 isa = Nat.add :=
  (tested isa).trans (addition (plan isa).scalars.eq_types.symm (earlier isa .add).2.types_eq
    (imports isa .add) (assignment isa true))

private theorem num_eq (k : Nat) : num isa k = k :=
  numeral (plan isa).scalars.eq_types.symm (earlier isa .convert).2.types_eq (imports isa .convert)
    (assignment isa false) (earlier isa .payload).2.types_eq (imports isa .payload) k

theorem peer_eq (x : Nat) : test45 isa x = x + 2 := by rw [peer, add_eq, num_eq]

private def table (xs : List Nat) : List Nat × (List Nat → Nat) := xs.foldr
  (fun x p => (x :: p.1, fun _ => test41 isa (test45 isa x) (p.2 p.1))) ([], fun _ => test44 isa [])

private theorem code (xs : List Nat) : test44 isa xs = (table isa xs).2 xs := by cases isa <;> lem_rfl

private theorem table_eq (xs ys : List Nat) : (table isa xs).2 ys = Sum.total 2 xs := by
  induction xs generalizing ys with
  | nil => exact (base isa).trans (num_eq isa 0)
  | cons x xs ih =>
    change test41 isa (test45 isa x) ((table isa xs).2 (table isa xs).1) = _
    rw [add_eq, peer_eq, ih]
    rfl

theorem fold_eq : test44 isa = Sum.total 2 :=
  funext fun xs => (code isa xs).trans (table_eq isa xs xs)

end Silmaril.Logic.Lem.Recursion.Clauses.Pats3.Proofs
