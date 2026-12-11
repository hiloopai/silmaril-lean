module

import Silmaril.Logic.Lem.Standard.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers
meta import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Directives.Linker.Carriers.Expansion.Defs
import Silmaril.Logic.Lem.Directives.Linker.Carriers.Expansion.Targets

/-! # Abstract values before and after a selected HOL substitution

The wrapper and abstract declarations use rems-project/lem
3802cb04b53d5f1096a464e51ecbfb2a750a7ccd, examples/cpp/cmm.lem.
See NOTICES/Lem/LICENSE.
-/

namespace Silmaril.Logic.Lem.Standard.Abstract.Tests
open Core Elaboration Directives.Linker.Carriers

private def source := "
  type tid_hol = Tid_hol of nat
  type location_hol = Loc_hol of nat
  type cvalue_hol = Cvalue_hol of nat

  type tid
  declare ocaml target_rep type tid = tid_ocaml string
  declare hol target_rep type tid = tid_hol
  type location
  declare ocaml target_rep type location = location_ocaml string
  declare hol target_rep type location = location_hol
  type cvalue
  declare ocaml target_rep type cvalue = location_ocaml string
  declare hol target_rep type cvalue = location_hol

  type cell = Stored of cvalue
  val unpack : location_hol -> nat
  let unpack x = match x with Loc_hol y -> y end"

private def client : Sources := [("read.lem", "
  include import Cmm
  val roundtrip : cvalue -> cvalue
  let roundtrip x = match Stored x with Stored y -> y end")]

private def ty (x : String) : Ty 0 := .named (head x) Fin.elim0 Fin.elim0

private def path (x : String) : Surface.Path := ⟨⟨default, "Read"⟩, [⟨default, x⟩]⟩

-- Exercise the allocated datatype on distinct payloads via the expanded
-- source function. Direct application at the wrapper type is ill-typed.
private def observe {ss} (b : Linked .hol ss) : Check (Nat × Nat) := do
  let d := b.development
  let a := ty "cvalue"
  let c := ty "location_hol"
  let ctor ← d.exported (path "Loc_hol") (.arr .nat c)
  let reader ← d.exported (path "unpack") (.arr c .nat)
  let f ← d.exported (path "roundtrip") (.arr a a)
  let r := Expansion.table b.substitutions
  let g := Expansion.term r (Δ := Fin.elim0) (fun i => i.elim0) f.term
  if eq : Expansion.type r (.arr a a) = .arr c c then
    letI := d.world.types
    let wrap := ctor.term.value d.world.runtime Fin.elim0
    let unwrap := reader.term.value d.world.runtime Fin.elim0
    let call := (eq ▸ g).value (Expansion.model b.substitutions_agree d.world.runtime) Fin.elim0
    return (unwrap (call (wrap (7 : Nat))), unwrap (call (wrap (31 : Nat))))
  else reject default "wrong substitution"

private def files : Sources := [("cmm.lem", source)]

#guard ((linkSources .hol files).bind fun p =>
  (linkAfter p client).bind observe).toOption == some (7, 31)

private def inspect (t : Surface.Target) : Bool :=
  match linkSources t (client ++ files) with
  | .error _ => false
  | .ok b =>
    let r := Expansion.table b.substitutions
    let d := b.development
    let expected := [("tid", "tid_hol"), ("location", "location_hol"), ("cvalue", "location_hol")]
    let name := path "roundtrip"
    b.foreignSites.isEmpty && b.prepared.abstracts.length == 3 &&
      b.substitutions.length == (if t == .hol then 3 else 0) &&
      expected.all (fun (x, y) => Expansion.type r (ty x) == ty (if t == .hol then y else x)) &&
      !(d.exported name (.arr (ty "location") (ty "location"))).isOk &&
      !(d.exported name (.arr (ty "location_hol") (ty "location_hol"))).isOk

#guard inspect .hol && inspect .isabelle

private def fails (s : String) : Bool :=
  (Surface.parseFileNamed "cmm.lem" s).isOk && !(linkSources .hol [("cmm.lem", s)]).isOk

#guard fails (source.replace "Loc_hol of nat" "Loc_hol of bool")
#guard fails (source.replace "cvalue = location_hol" "cvalue = cvalue_hol")
#guard fails (source.replace "declare hol target_rep type tid = tid_hol" "")
#guard fails (source ++ " declare hol target_rep type tid = tid_hol")
#guard fails (source ++ " val cast : cvalue -> location let cast x = x")
#guard !(linkSources .hol [("other.lem", source)]).isOk

-- A plan for a later file does not install a directive in an earlier file.
#guard match (parseSources files).bind (prepare .hol ·) with
  | .error _ => false
  | .ok q => match q.start [("empty.lem", "let ok = true")] with
    | .error _ => false
    | .ok b => b.substitutions.isEmpty && (linkAfter b files).toOption.any (·.substitutions.length == 3)

-- Parameter-changing groups can occur on either side of the abstract
-- declarations. Their model and the regular groups share later fields.
private def nested : Sources := [("cmm.lem", "
  type tree 'a = | Stop | Branch of 'a * tree (list 'a)
  " ++ source ++ "
  type trail 'a = | Done | Next of cvalue * trail (list 'a)
  type both = Pair of tree nat * trail nat")]

#guard (linkSources .hol nested).toOption.any fun d =>
  d.prepared.groups.indexed.length == 2 && d.substitutions.length == 3

open scoped Shallow

private def small := lem_files% ["cmm.lem" => "
  type location_hol = Loc_hol of nat
  type cvalue
  declare hol target_rep type cvalue = location_hol"]

private def checked := lem_standard% small .hol

example : EqualAt checked.development.world.types (ty "cvalue") (ty "location_hol") := by
  have eq : Expansion.type (Expansion.table checked.substitutions) (ty "cvalue") =
      ty "location_hol" := by decide +kernel
  rw [← eq]
  exact fun δ => (Expansion.denote checked.substitutions_agree (ty "cvalue") δ).symm

-- In Isabelle the choice of interpretation still has a proof,
-- but the source selected no type representation.
private def unmapped := lem_standard% small .isabelle

example : unmapped.substitutions.isEmpty := by lem_rfl

example : EqualAt unmapped.prepared.types (ty "cvalue") (ty "location_hol") := by
  have eq : Expansion.type (Expansion.table unmapped.prepared.abstracts) (ty "cvalue") =
      ty "location_hol" := by decide +kernel
  rw [← eq]
  exact fun δ => (Expansion.denote (Expansion.table_agrees unmapped.prepared.abstracts) (ty "cvalue") δ).symm

-- Universal closure in the induced HOL4 model after expanding the linked
-- sites has the original truth condition, including all type assignments.
open HOL4.FromLem in
example {ss n m} (b : Linked .hol ss) (V : Family.Supply) {Γ Δ : Ctx n m}
    (h : Expansion.Context (Expansion.table b.substitutions) Γ Δ)
    (p : Term b.development.world.frag Γ .bool) :
    Family.family.holds ⟨_, Expansion.model b.substitutions_agree b.development.world.runtime⟩
      (Family.sentence V (Expansion.term _ h p).close) ↔
      p.close.holds ⟨_, b.development.world.runtime⟩ :=
  Expansion.hol4 b.substitutions_agree _ h V p

end Silmaril.Logic.Lem.Standard.Abstract.Tests
