module

public import Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Client.Claims
public import Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Vine.Saved
public import Silmaril.Logic.Lem.Standard.Variant.Indexed.Guard
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # The original guarded reader and both linked assertions

Use the common guarded translator for the two HOL selections.
On the independent HOL4 side the constructor clauses suffice. -/

@[expose] public section
namespace Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Vine.Saved.Reader

open Lem
open Lem.Datatype.Indexed.Ground.Client
open Lem.ToIsabelle.Variant.Ground.Example (checked plan)
open HigherOrder (sw tw)
open scoped Lem.Shallow
set_option maxRecDepth 30000
attribute [local irreducible] specialized Indexed.Vine.original checked after Table.erase
attribute [local irreducible] ToIsabelle.Variant.Indexed.Example.g ToIsabelle.Variant.Indexed.Example.d
attribute [local irreducible] ToIsabelle.Variant.Ground.Example.d

open Lem.ToIsabelle.Variant.Ground.Example in
def tag {i : plan.header.Index} (c : Programs.grp.Tag i) : Rule :=
  Lem.Standard.Variant.Indexed.Ground.tagBinding checked i c Indexed.Vine.original specialized
    Indexed.Vine.exports Table.exported Vine.same

open Lem.ToIsabelle.Variant.Ground.Example in
def payload {i : plan.header.Index} (c : Programs.grp.Tag i) (a : T)
    (ok : Programs.arg c = a.types (object ToIsabelle.Variant.Ground.Example.same Programs.S Programs.R)) :
    Guard.Selector sw tw ids :=
  Lem.Standard.Variant.Indexed.Ground.payloadBinding checked i c Indexed.Vine.original specialized
    Indexed.Vine.exports Table.exported Vine.same (fun _ => a) (fieldAt c a ok)

open Lem.ToIsabelle.Variant.Ground.Example in
def patterns : Guard.Rules sw tw ids :=
  ⟨lib, reg, [tag Programs.rise, tag Programs.load, Binding.snd ids lib reg .bool child, Binding.snd ids lib reg .bool .bool],
    [payload Programs.rise (.prod .bool child) Programs.riseType,
     payload Programs.load (.prod .bool .bool) Programs.loadType]⟩

def read? := checkSavedWith? ids patterns.translate? ["Client", "read"] (.arr root .bool)
theorem accepted : read?.isSome := by lem_rfl
def read := read?.get accepted

theorem generated : GeneratedBy ids patterns.translate? (.arr root .bool) read.src.body.erase read.dst.body.erase :=
  checkSavedWith?_generated ids patterns.translate? _ _ read (Option.some_get accepted).symm

attribute [local irreducible] ids bud fallen read

def clients := [bud.binding ids (.arr .bool root), read.binding ids (.arr root .bool), fallen.binding ids root]

def source : Bool → Elaboration.Claim sw
  | true => Indexed.Vine.hit.claim
  | false => Indexed.Vine.miss.claim

def target : Bool → Elaboration.Claim tw
  | true => Vine.hit.claim
  | false => Vine.miss.claim

def claim? (b c : Bool) := checkTerms? ids clients .bool (source b).term.erase (target c).term.erase

theorem same_claim (b c : Bool) : (claim? b c).isSome = (b == c) := by cases b <;> cases c <;> lem_rfl

theorem claims (b : Bool) : Generated ids clients .bool (source b).term.erase (target b).term.erase :=
  ((claim? b b).get ((same_claim b b).trans (beq_self_eq_true b))).down

section Clauses

def inputs := Table.constructors ++ [Table.pair Table.kType, Table.pair .bool]

theorem dependencies : Cases.probes.flatMap Client.Probe.uses ⊆ inputs :=
  Lem.Standard.VerifiedTargets.Emitted.Equation.covers_subset (eq := Table.eq) (by lem_rfl)

variable {O : TypeOps} (L : Library O) (K : KernelModel O)
  (std : @FromLem.Standard O tw.types L K.families) (base : ∀ r ∈ inputs, Table.ok L K r)

include std base in
/-- Three equations characterize the whole original reader at the
qualified name. Neither selector defaults nor list operations are inputs. -/
theorem clauses_iff :
    (∀ p ∈ Cases.probes, (kernelRoom O).Sat (.mk K) (p.branch.hol4 (Table.link L).globals).lower) ↔
      HEq (((Table.link L).globals [] Table.read).closed (K.restrict (Table.sig L)))
        (((Shape.arr root .bool).types ids.maps).back.symm (sw.runtime _ read.src.sym Fin.elim0)) :=
  (Client.Probe.agrees_iff std Cases.determines (fun r h => base r (dependencies h))).trans
    (Client.saved_iff std read (Cases.lookup Table.read (.tail _ (.head _)))).symm

end Clauses

variable {O : TypeOps} (B : Library O) (hv : O v = none) (hk : O k = none)

def annotated (b : Bool) : Mapping.Annotated Named.plan (Named.library B hv hk)
    (Named.parent (Named.library B hv hk)) (target b).term :=
  match b with
  | true => Named.positive B hv hk
  | false => Named.negative B hv hk

variable (K : KernelModel (pins B hv hk).ops)
  (std : @FromLem.Standard _ tw.types (Named.library B hv hk) K.families)
  (base : ∀ r ∈ Cases.inputs, Table.ok (Named.library B hv hk) K r)
  (laws : Cases.Laws (Named.library B hv hk) K)

private theorem source_run (b : Bool) : (source b).run = b :=
  Bool.casesOn b Indexed.Vine.miss_false Indexed.Vine.hit_holds

attribute [local irreducible] Named.positive Named.negative Named.parent annotated source target Cases.inputs

include std base laws in
/-- Preserve and reflect the actual typechecked assertion via its
generated syntax, without invoking the evaluated ground outcomes. -/
theorem transfer (b : Bool) (V : Family.Supply) :
    (kernelRoom _).Sat (.mk K) (Named.sentence (annotated B hv hk b)).lower ↔
      Family.family.holds (Development.runtime sw) (Family.claim V (source b)) := by
  have ok := (Client.agrees_iff (K := K) (Named.bound_clients B hv hk)).mpr ((Cases.laws_iff _ K std base).mp laws)
  exact Client.claim_iff std (annotated B hv hk b) (claims b).elaborates (ok.uses _ _) V

/-- Compare the entire native claim with the proved original sign. -/
def signed (b : Bool) := (Named.sentence (annotated B hv hk b)).eq (.bool b)

include std base laws in
theorem holds (b : Bool) : (kernelRoom _).Sat (.mk K) (signed B hv hk b).lower := by
  have ok := (Client.agrees_iff (K := K) (Named.bound_clients B hv hk)).mpr ((Cases.laws_iff _ K std base).mp laws)
  apply (sat_lower K _).mpr; apply (Term.denote_eq_iff ..).mpr
  exact (Client.claim_value std (annotated B hv hk b) (claims b).elaborates (ok.uses _ _)).trans (source_run b)

end Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Vine.Saved.Reader
