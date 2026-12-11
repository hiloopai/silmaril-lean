module

public import Silmaril.Logic.HOL4.FromLem.Datatype.Generated.Linked.Client
public import Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Thms
public import Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Vine
public import Silmaril.Logic.HOL4.FromLem.Names.Pin
public import Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Example
import all Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Example
import all Silmaril.Logic.Lem.Shallow.Standard

@[expose] public section

/-! # Vine before and after finite specialization

Re-link the shared ground client for HOL and qualify its generated
constructors. Keep the original indexed installation as the source
of the specialization map. -/

namespace Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Vine

open Lem
open scoped Lem.Shallow
open Lem.ToIsabelle.Variant.Indexed.Example (g)
open Indexed.Vine (original before client? Reads exports)
open Lem.ToIsabelle.Variant.Ground.Example (plan checked)
open Lem.Standard.Variant.Indexed.Ground (schema)
open Lem.Datatype.Adapter (anchor)
set_option maxRecDepth 30000

def specialized := ToIsabelle.Variant.Ground.Example.src.standard .hol (by lem_rfl)

theorem linked : Lem.Standard.linkSources .hol _ = .ok specialized :=
  Shallow.Parsed.standard_ok _ _

attribute [local irreducible] original specialized checked g
attribute [local irreducible] ToIsabelle.Variant.Ground.Example.d ToIsabelle.Variant.Indexed.Example.d

theorem same :
    Lem.Datatype.Agrees g.schema.header.old specialized.development.world.types original.development.world.types := by
  lem_show (Lem.Datatype.Agrees g.schema.header.old ToIsabelle.Variant.Ground.Example.world.types
    ToIsabelle.Variant.Indexed.Example.world.types)
  exact ToIsabelle.Variant.Ground.Example.same

def after := (client? specialized).get (by lem_rfl)

attribute [local irreducible] before after

theorem requested : before.arg = (plan.point (0 : Fin 2)).type := by
  rw [ToIsabelle.Variant.Ground.Example.exact_request]
  lem_rfl

theorem specialized_equation (V : Family.Vocabulary 0) :
    Family.family.holds (Development.runtime specialized.development.world) (Basic.comparison V after.call (.var 0)) := by
  apply (Basic.comparison_iff ..).mpr
  lem_show Reads ToIsabelle.Variant.Ground.Example.world ToIsabelle.Variant.Ground.Example.lhs
  exact (ToIsabelle.comparison_iff ..).mp ToIsabelle.Variant.Ground.Example.equation

def miss := Shallow.namedClaim specialized.development ["Client", "miss"] (by lem_rfl)
def hit := Shallow.namedClaim specialized.development ["Client", "hit"] (by lem_rfl)

theorem hit_holds : hit.Holds := by
  lem_show ToIsabelle.Variant.Ground.Example.hit.Holds
  exact ToIsabelle.Variant.Ground.Example.hit_holds

theorem hit_valid (V : Family.Supply) :
    Family.family.holds (Development.runtime specialized.development.world) (Family.claim V hit.claim) :=
  (Family.claim_run_iff ..).mpr hit_holds

abbrev Input := @Core.Val _ specialized.development.world.types Fin.elim0 after.arg

/-- The shared regular allocation of `Rise (b, Back xs)`. -/
noncomputable def returned (b : Bool) (xs : List Input) : Input :=
  cast (by lem_rfl) (ToIsabelle.Variant.Ground.Example.returned b (cast (by lem_rfl) xs))

private theorem negative (b : Bool) (xs : List Input) :
    specialized.development.world.runtime _ after.read.symbol Fin.elim0 (returned b xs) = false := by
  refine Eq.trans ?_ (ToIsabelle.Variant.Ground.Example.read_returned b (cast (by lem_rfl) xs))
  lem_rfl

/-- A fresh room definition of the linked read function. -/
noncomputable def reader (V : Family.Vocabulary 0) : Input → Bool :=
  letI := specialized.development.world.types
  Family.read V (Indreln.Binders.global after.read.symbol) "read" specialized.development.world.runtime Fin.elim0

theorem rejects (V : Family.Vocabulary 0) (b : Bool) (xs : List Input) :
    reader V (returned b xs) = false := by
  let _ := specialized.development.world.types
  rw [reader, Family.read_eq]
  exact (congrFun (eq_of_heq ((Core.Ref.mk _ after.read.symbol Core.Ty.param).eval_term
    _ _ Fin.elim0 _)) _).trans (negative b xs)

/-! The constructor schemes use the empty identity substitution. Keep
the assignment chosen by the client so the calls reduce in the kernel. -/

abbrev vineHead : Core.TypeCtor := ⟨["Vine"], "vine2", 0, 0⟩
abbrev knotHead : Core.TypeCtor := ⟨["Vine"], "knot3", 0, 0⟩
abbrev vine2 : Core.Ty 0 := .named vineHead anchor .param
abbrev knot3 : Core.Ty 0 := .named knotHead anchor .param

def leaf :=
  lem_export% specialized.development ["Vine", "Leaf"] ⟨0, .arr .bool vine2⟩
def rise :=
  lem_export% specialized.development ["Vine", "Rise"] ⟨0, .arr (.prod .bool knot3) vine2⟩
def load :=
  lem_export% specialized.development ["Vine", "Load"] ⟨0, .arr (.prod .bool .bool) knot3⟩
def back :=
  lem_export% specialized.development ["Vine", "Back"] ⟨0, .arr (.list vine2) knot3⟩

abbrev groundEnv : Core.TyEnv 0 := fun _ => ⟨Bool, false⟩
abbrev Child := @Core.Val _ specialized.development.world.types groundEnv knot3

noncomputable def Leaf : Bool → Input :=
  cast (by lem_rfl) (specialized.development.world.runtime _ leaf.symbol groundEnv)
noncomputable def Rise : Bool × Child → Input :=
  cast (by lem_rfl) (specialized.development.world.runtime _ rise.symbol groundEnv)
noncomputable def Load : Bool × Bool → Child :=
  specialized.development.world.runtime _ load.symbol groundEnv
noncomputable def Back : List Input → Child :=
  cast (by lem_rfl) (specialized.development.world.runtime _ back.symbol groundEnv)

/-- Identify the shared regular allocation with the published constructors. -/
theorem returned_eq (b : Bool) (xs : List Input) : returned b xs = Rise (b, Back xs) := by lem_rfl

theorem reader_back (V : Family.Vocabulary 0) (b : Bool) (xs : List Input) :
    reader V (Rise (b, Back xs)) = false :=
  (congrArg (reader V) (returned_eq b xs).symm).trans (rejects V b xs)

theorem bud_eq (x : Bool) : specialized.development.world.runtime _ after.bud.symbol Fin.elim0 x =
    Rise (false, Load (true, x)) := by lem_rfl

theorem fallen_eq : specialized.development.world.runtime _ after.fallen.symbol Fin.elim0 =
    Rise (true, Back [Leaf true]) := by lem_rfl

theorem miss_eq : miss.claim.run = specialized.development.world.runtime _ after.read.symbol
    Fin.elim0 (specialized.development.world.runtime _ after.fallen.symbol Fin.elim0) := by lem_rfl

theorem miss_false : miss.claim.run = false :=
  miss_eq.trans ((congrArg (specialized.development.world.runtime _ after.read.symbol Fin.elim0)
    (fallen_eq.trans (returned_eq true [Leaf true]).symm)).trans (negative true [Leaf true]))

theorem miss_invalid (V : Family.Supply) :
    ¬Family.family.holds (Development.runtime specialized.development.world) (Family.claim V miss.claim) := by
  rw [Development.runtime, Family.claim_run_iff, miss_false]
  exact Bool.false_ne_true

def v : QName := ⟨"vine", "vine2"⟩
def k : QName := ⟨"vine", "knot3"⟩

variable {O : TypeOps} (B : Library O) (hv : O v = none) (hk : O k = none)

def vp : B.Pin :=
  ⟨⟨vineHead, anchor⟩, v, by decide, by decide, by decide, by decide, hv⟩

def pins : (vp B hv).library.Pin :=
  ⟨⟨knotHead, anchor⟩, k, by decide, by decide, by decide, by decide, hk⟩

def routes : Mapping.Plan :=
  ⟨["Leaf", "Rise", "Load", "Back"].map fun x => ⟨["Vine", x], ⟨"vine", x⟩, .generated⟩, by decide⟩

/-- Canonical keys of the four typed resolutions, in route order. -/
theorem constructor_keys : [leaf.key, rise.key, load.key, back.key] = routes.val.map (·.source) := by lem_rfl

def published := (Generated.published? specialized (schema checked) (pins B hv hk).library
  "vine" [] routes (.empty _)).get (by lem_rfl)

attribute [local irreducible] published

theorem judgments (a : Family.family.Assertion checked.fields.group.fragment) :
    letI := specialized.development.world.types
    let q := published B hv hk
    Family.family.holds (Development.runtime specialized.development.world) (Family.family.map q.operations.hom a) ↔
      Family.family.holds ⟨_, Lem.Datatype.Indexed.Ground.model same exports.layout q.exported.layout⟩ a :=
  judgment_iff original exports checked (published B hv hk) same a

/-- These four qualified constructors have a simultaneous realization
with the linked carriers, satisfying the hypotheses of `kernel_iff`. -/
theorem interpretable :
    ∃ (O : TypeOps) (B : Library O) (hv : O v = none) (hk : O k = none),
      let q := published B hv hk
      ∃ N : Model q.intro.target, @Standard _ specialized.development.world.types (pins B hv hk).library N.families ∧
        ∀ σ, Implements q.intro.bindings q.exported.layout N σ := by
  obtain ⟨O, B, sep, _, room⟩ := exists_library_fresh 0
  let hv := room v (by decide); let hk := room k (by decide)
  exact ⟨O, B, hv, hk, realized checked (published B hv hk) ((pins B hv hk).separated ((vp B hv).separated sep))⟩

/-- All sentences of the four-constructor signature use a single
model. The right side interprets them through the original indexed
decomposition on the selected sites. -/
theorem kernel :
    ∃ (O : TypeOps) (B : Library O) (hv : O v = none) (hk : O k = none),
      letI := specialized.development.world.types
      let q := published B hv hk
      ∃ N : Model q.intro.target,
        ∀ (a : Core.Sentence (constructors checked.fields.group anchor)) (τ : Fin a.params → Ty (pins B hv hk).ops 0),
          (kernelRoom (pins B hv hk).ops).Sat (.mk N.toKernel) (assertion q.intro.bindings.link a τ).lower ↔
            ∀ ρ, a.body.eval ((Lem.Datatype.Indexed.Ground.model same exports.layout q.exported.layout).reduct
              (includeCtors checked.fields.group anchor)) (params N.families τ) ρ = true := by
  obtain ⟨O, B, hv, hk, N, std, all⟩ := interpretable
  exact ⟨O, B, hv, hk, N, fun a τ =>
    kernel_iff original exports checked _ _ same N std Fin.elim0 (all _) a τ⟩

namespace Named

/-! Treat the three client names as observations in the common type
vocabulary. The order of the signature inclusions is independent of
the order in which Lem defines the functions. -/

abbrev world := specialized.development.world

def key (x : String) : QName := ⟨"client", x⟩

def plan : Mapping.Plan :=
  ⟨["bud", "read", "fallen"].map fun x => ⟨["Client", x], key x, .generated⟩, by decide⟩

def parent {O : TypeOps} (L : Library O) : Signature O :=
  let a := ty L after.arg
  let x : FreshName (.empty O) := ⟨key "bud", by decide, rfl⟩
  let y : FreshName (x.declare (.ground (.arr .bool a))) := ⟨key "read", by decide, rfl⟩
  let z : FreshName (y.declare (.ground (.arr a .bool))) := ⟨key "fallen", by decide, rfl⟩
  z.declare (.ground a)

abbrev library := (pins B hv hk).library

/-- Check the two actual linked terms, retaining certificates of erasure. -/
def positive := (Mapping.checkClaim plan (library B hv hk) (parent (library B hv hk))
  specialized.development hit.claim).get (by lem_rfl)

def negative := (Mapping.checkClaim plan (library B hv hk) (parent (library B hv hk))
  specialized.development miss.claim).get (by lem_rfl)

def group := (Generated.published? specialized (schema checked) (library B hv hk)
  "vine" [] routes (parent (library B hv hk))).get (by lem_rfl)

attribute [local irreducible] group positive negative

def sentence {O : TypeOps} {L : Library O} {c : Elaboration.Claim world}
    (u : Mapping.Annotated plan L (parent L) c.term) : Sentence (parent L) :=
  (closed (Mapping.link plan world L (parent L)) u.val).subst Fin.elim0

/-- Both judgments about the qualified client names in the sorted kernel. -/
theorem outcomes (N : Model (group B hv hk).intro.target) (ok : (group B hv hk).Joint plan N) :
    (kernelRoom _).Sat (.mk N.toKernel) (sentence (positive B hv hk)).lower ∧
    ¬(kernelRoom _).Sat (.mk N.toKernel) (sentence (negative B hv hk)).lower := by
  have h := (group B hv hk).client_iff plan N ok.standard (positive B hv hk) (ok.observations.uses _ _)
  have m := (group B hv hk).client_iff plan N ok.standard (negative B hv hk) (ok.observations.uses _ _)
  exact ⟨h.mpr hit_holds, fun t => Bool.false_ne_true (miss_false.symm.trans (m.mp t))⟩

/-- Both named assertions and every constructor sentence can use this
one interpretation. The hypothesis of `outcomes` is inhabited. -/
theorem interpretable :
    ∃ (O : TypeOps) (B : Library O) (hv : O v = none) (hk : O k = none),
      ∃ N : Model (group B hv hk).intro.target, (group B hv hk).Joint plan N := by
  obtain ⟨O, B, sep, _, free⟩ := exists_library_fresh 0
  let hv := free v (by decide); let hk := free k (by decide)
  exact ⟨O, B, hv, hk, (group B hv hk).withClient plan ((pins B hv hk).separated ((vp B hv).separated sep))⟩

end Named

end Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Vine
