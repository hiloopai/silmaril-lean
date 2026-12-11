module

public import Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Thms
public import Silmaril.Logic.Lem.ToIsabelle.Variant.Indexed.Example
public import Silmaril.Logic.Lem.Datatype.Indexed.Ground.Render
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # Generate and re-link the two closed instances of Vine -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Example
open Shallow Core Datatype.Indexed.Ground
open Variant.Indexed.Example (g arg knot3)

set_option maxRecDepth 30000
attribute [local irreducible] g

def requests : Fin 2 → Ty 0 := [arg, knot3].get
def resolved := (resolve g.schema.heads requests).toOption.get (by lem_rfl)

def plan : Plan g.schema.heads :=
  ⟨["Vine"], ["vine2", "knot3"], fun k => (resolved k).val, fun _ => ""⟩

attribute [local irreducible] resolved

theorem exact_request (k : Fin 2) : (plan.point k).type = requests k := (resolved k).property

def checked : Checked plan g.schema.labels := (Datatype.Indexed.Ground.specialize plan g.schema.labels).toOption.get (by lem_rfl)

def src := lem_files% ["vine.lem" =>
"type vine2 = Leaf of bool | Rise of (bool * knot3)
and knot3 = Load of (bool * bool) | Back of list (vine2)
",
"client.lem" =>
"open import Vine
val bud : bool -> vine2
let bud x = Rise (false, Load (true, x))
val read : vine2 -> bool
let read t = match t with | Rise (_, (Load (_, x) : knot3)) -> x | _ -> false end
assert hit : read (bud true)
val fallen : vine2
let fallen = Rise (true, Back [Leaf true])
assert miss : read fallen
"]

def files {ss : Elaboration.Sources} (_ : Parsed ss) := ss

theorem generated : checked.render = ((files src).head?).map Prod.snd := by lem_rfl

theorem accepted : (Standard.linkFiles .isabelle src.val).toOption.isSome := by lem_rfl
def d := src.standard .isabelle accepted
theorem linked : Standard.linkSources .isabelle _ = .ok d := src.standard_ok accepted

theorem exports : Variant.Exported d.development.world (schema checked) :=
  ((exports? checked d).get (by lem_rfl)).down

attribute [local irreducible] checked d Variant.Indexed.Example.d
abbrev original := Variant.Indexed.Example.d
open Indreln.Source.Adapter (maybeHead)

private theorem agree {cs} {u v : Standard.Prepared .isabelle} (sub : cs ⊆ maybeHead :: Standard.fixed)
    (eq : u.size = v.size) (mb : u.types.interpret maybeHead = v.types.interpret maybeHead) :
    Datatype.Agrees cs u.types v.types := by
  intro c hc; rcases List.mem_cons.mp (sub hc) with rfl | hc
  · exact mb
  · exact (u.retained _ hc).trans ((congrArg (fun s => (Standard.base s).interpret c) eq).trans (v.retained _ hc).symm)

theorem same : Datatype.Agrees g.schema.header.old d.development.world.types original.development.world.types := by
  lem_show (Datatype.Agrees g.schema.header.old d.prepared.types original.prepared.types)
  exact agree (by decide +kernel) (by lem_rfl) (by lem_rfl)

theorem judgments (q : Judgment checked.fields.group.fragment) :
    (q.map (Regular.link d exports.layout)).holds (expand (Development.runtime d.development.world)) ↔
      q.holds (expand ⟨_, model same Variant.Indexed.Example.exports.layout exports.layout⟩) :=
  judgment_iff checked Variant.Indexed.Example.exports.layout d exports same q

open Variant.Indexed.Example.Vine
abbrev world := d.development.world
abbrev prep := d.prepared.groups
def installedFamily := prep.families[0]'(by decide +kernel)
private theorem law : installedFamily.schema.group.Realizes prep.types := prep.realizes _ (List.getElem_mem _)

attribute [local irreducible] installedFamily
private abbrev vine : installedFamily.schema.header.Index := ⟨0, by decide +kernel⟩
private abbrev knot : installedFamily.schema.header.Index := ⟨1, by decide +kernel⟩
private abbrev leaf : installedFamily.schema.group.Tag vine := ⟨0, by decide +kernel⟩
private abbrev rise : installedFamily.schema.group.Tag vine := ⟨1, by decide +kernel⟩
private abbrev load : installedFamily.schema.group.Tag knot := ⟨0, by decide +kernel⟩
private abbrev backTag : installedFamily.schema.group.Tag knot := ⟨1, by decide +kernel⟩

private def inst (i : installedFamily.schema.header.Index) : Datatype.Indexed.Instance (installedFamily.schema.header.head i) :=
  (Datatype.Adapter.anchor, fun _ => ⟨Bool, false⟩)

def hit := namedClaim d.development ["Client", "hit"] (by lem_rfl)
def miss := namedClaim d.development ["Client", "miss"] (by lem_rfl)

/-- Refute the actual linked assertion about the definition of `fallen`. -/
theorem miss_false : miss.claim.run = false := by
  refine Eq.trans ?_ (@read_miss prep.types _ _ (.regular law) vine knot rise load (inst vine) (inst knot)
    ?_ ?_ ?_ ?_ (inst vine) backTag leaf ?_ ?_ ?_ ?_ (by decide +kernel))
  all_goals lem_rfl

theorem hit_holds : hit.Holds := by
  refine Eq.trans ?_ (@read_build prep.types _ _ (.regular law) vine knot rise load (inst vine) (inst knot) ?_ ?_ ?_ ?_ true)
  all_goals lem_rfl

def readType := (Variant.Indexed.Example.root world).get (by lem_rfl)
def bud := (value? d.development ["Client", "bud"] ⟨0, .arr .bool readType⟩).get (by lem_rfl)
def read := (value? d.development ["Client", "read"] ⟨0, .arr readType .bool⟩).get (by lem_rfl)

open Variant.Indexed.Example (Γ)
def lhs : Term world.frag Γ .bool :=
  .app (.global ⟨_, read.symbol, Fin.elim0⟩) (.app (.global ⟨_, bud.symbol, Fin.elim0⟩) (.var 0))

private theorem result (δ : TyEnv 0) (ρ : @Env _ _ world.types δ Γ) :
    letI := world.types
    lhs.eval world.runtime δ ρ = ρ 0 := by
  refine Eq.trans ?_ (@read_build prep.types _ _ (.regular law) vine knot rise load (inst vine) (inst knot)
    ?_ ?_ ?_ ?_ (ρ 0))
  all_goals lem_rfl

theorem equation : family.holds (Development.runtime world) (comparison lhs (.var 0)) :=
  (comparison_iff _ _ _).mpr result

attribute [local irreducible] readType

abbrev branchType := @Val _ world.types Fin.elim0 readType

/-- Build the negative branch from the allocated regular constructors,
retaining the whole supplied list as one field. -/
@[no_expose] noncomputable def returned (a : Bool) (xs : List branchType) : branchType :=
  cast (by lem_rfl)
    (@backValue prep.types _ _ (.regular law) vine knot rise (inst vine) (inst knot) (by lem_rfl) (by lem_rfl)
      backTag a (one (by lem_rfl) _ (cast (by lem_rfl) xs)))

theorem read_returned (a : Bool) (xs : List branchType) :
    world.runtime _ read.symbol Fin.elim0 (returned a xs) = false := by
  refine Eq.trans ?_ (@read_back prep.types _ _ (.regular law) vine knot rise load (inst vine) (inst knot)
    ?_ ?_ ?_ ?_ backTag (by decide +kernel) a (one (by lem_rfl) _ (cast (by lem_rfl) xs)))
  all_goals lem_rfl

/-- Dropping either member, including the edge beneath a possibly empty
list, leaves an open set. -/
def only (i : Fin 2) : Plan g.schema.heads :=
  ⟨plan.path, ["only"], fun _ => plan.site i, fun _ => ""⟩

theorem open_rejected : (Datatype.Indexed.Ground.specialize (only 0) g.schema.labels).isOk = false ∧
    (Datatype.Indexed.Ground.specialize (only 1) g.schema.labels).isOk = false :=
  ⟨by lem_rfl, by lem_rfl⟩

def changeKnot (width : Nat) (a : Ty 0) : Plan g.schema.heads :=
  { plan with site := fun k => if k.val = 0 then plan.site k else
      ⟨Variant.Indexed.Example.knot, fun _ => width, fun _ => a⟩ }

theorem mismatch_rejected :
    (Datatype.Indexed.Ground.specialize (changeKnot 4 (.prod .bool .bool)) g.schema.labels).isOk = false ∧
    (Datatype.Indexed.Ground.specialize (changeKnot 3 (.prod .bool .nat)) g.schema.labels).isOk = false :=
  ⟨by lem_rfl, by lem_rfl⟩

end Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Example
