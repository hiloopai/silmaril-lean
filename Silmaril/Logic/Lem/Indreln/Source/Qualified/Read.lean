module

public import Silmaril.Logic.Lem.Indreln.Source.Qualified.Unary.Read
public import Silmaril.Logic.Lem.Indreln.Source.Positive.Read
public import Silmaril.Logic.Lem.Indreln.Positive.Direct.Thms
public import Silmaril.Logic.Lem.Classes.Reconstruction.Read

/-! # Recovering qualified rule groups without trusting inference -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Qualified
open Core Reconstruction.Expression
open Elaboration (World Namespace)
variable {w : World} {c : Context w} {ns : Namespace} {ms : List Surface.Relation} {rs : List Surface.Rule}

namespace Headers
variable (b : Headers ns (c.lookup ns) ms) (v : b.Index)

def checkAnnotation? (fuel : Nat) (t : Surface.Ty) (a : Ty b.params.types.length) :
    Option (PLift (b.annotation v t.val a)) := do
  let ⟨x, src⟩ ← (Numeric.Source.lowerTypeIn ns b.params fuel t).toOption
  if eq : x.erase v.val = a then return ⟨x, src, eq⟩ else none

def reader (fuel := 256)
    (families : Read.Proposer w (b.familyCode v) (fun _ _ => True) := fun _ _ => none) :
    Read.Reader w ns (b.code v) (b.ready v) :=
  let methods := Classes.Reconstruction.proposer (ps := b.params.types) w (c.site.inventory ns).context ns fuel
  Read.read w ns (b.code v) (b.ready v) (Read.Proposer.step (Read.Proposer.sum methods families)) fuel

abbrev Clause := Indreln.Positive.Clause w.frag (b.sig v) (b.inputs v).tel

def read? (proposal : Fin rs.length → b.Clause v)
    (go : Read.Reader w ns (b.code v) (b.ready v)) (fuel := 256) :=
  Positive.readGroupAt? (rs := rs) (b.checkAnnotation? v fuel) go (b.inputs v) proposal

/-- A heuristic for the binder types. Annotations take precedence.
Without one, try the domain at the same position in the conclusion.
Every argument still goes through the original expression checker. -/
def propose? (go : Source.Reader w ns) (r : Surface.Rule) (fuel : Nat) : Option (b.Clause v) := do
  let i ← (List.finRange ms.length).find? fun j => memberNames ms j == r.relation.val
  let tel := b.sig v i
  if arity : r.args.length = tel.arity then
    let domain (j : Fin (localNames r).length) : Option (Ty b.params.types.length) :=
      match Source.annotation r j with
      | some t => (Numeric.Source.lowerTypeIn ns b.params fuel t).toOption.map fun x => x.val.erase v.val
      | none => if h : j.val < tel.arity then some (tel.types ⟨j.val, h⟩) else none
    let Γ ← Classes.collect domain
    let I := b.inputs v
    let check (e : Surface.Expr) (a : Ty b.params.types.length) :
        Option (Term w.frag (Binders.under (Binders.under (predicateTypes (b.sig v)) I.tel.types) Γ) a) := do
      let u ← (go b.params.types (I.names ms r) (I.ctx (b.sig v) Γ) e (some a)).toOption
      let t ← (Elaboration.requireType e.span a u).toOption
      return Positive.toCore (I.width ms r) t.term
    let guardTerm ← check r.premise .bool
    let args ← Classes.collect fun j => check (r.args.get (j.cast arity.symm)) (tel.types j)
    return ⟨⟨_, Γ⟩, guardTerm, i, args⟩
  else none

abbrev Group (rs : List Surface.Rule) :=
  Positive.Group w ns b.params.types ms rs (b.sig v) (b.annotation v) (b.forms v) (b.code v) (b.inputs v)

def direct? (go : Source.Reader w ns) (rs : List Surface.Rule) (fuel : Nat) :
    Option {g : b.Group v rs // g.Meets (b.ready v) ∧ g.clauses.all Indreln.Positive.Clause.direct} := do
  let some xs := Classes.collect (fun j => b.propose? v go (rs.get j) fuel) | none
  let ⟨g, ok, eq⟩ ← b.read? v xs (b.reader v fuel) fuel
  if h : (List.ofFn xs).all Indreln.Positive.Clause.direct then return ⟨g, ok, eq.symm ▸ h⟩
  else none

theorem unsized (no : b.params.sizes = []) (u : b.Index) : u = v := by
  apply Subtype.ext; funext j
  exact (j.cast (congrArg List.length no)).elim0

end Headers

section
variable (b : Headers ns (c.lookup ns) ms) (pop : Nonempty b.Index)
  (cs : ∀ v, Fin rs.length → b.Clause v)
  (go : ∀ v, Read.Reader w ns (b.code v) (b.ready v)) {fuel : Nat}
  (all : ∀ v, (b.read? (rs := rs) v (cs v) (go v) fuel).isSome)

/-- A custom clause generator must recover the original trees at
every admitted numeric assignment. -/
def Family.fromReader : Family w c ns ms rs where
  header := b
  populated := pop
  group v := ((b.read? v (cs v) (go v) fuel).get (all v)).val
  meets v := ((b.read? v (cs v) (go v) fuel).get (all v)).property.1

theorem Family.fromReader_exact (v : b.Index) :
    ((Family.fromReader b pop cs go all).group v).clauses = List.ofFn (cs v) :=
  ((b.read? v (cs v) (go v) fuel).get (all v)).property.2

end

/-- All assignments must be accounted for. With no length parameters
there is at most one assignment. The check still requires a witness. -/
def direct (t : Surface.Target) (fuel := 256) : Supply t := fun w c s d pub go =>
  match src : d.val with
  | .relations _ ms rs => do
    let some b := (headers s.visible (c.lookup s.visible) ms fuel).toOption | none
    let some v := Numeric.Adapter.witness? b.base.scheme.ranges | none
    if no : b.params.sizes = [] then
      if ok : (b.direct? v go rs fuel).isSome then
        have all (u : b.Index) : (b.direct? u go rs fuel).isSome := by rw [b.unsized v no u]; exact ok
        let g := fun (u : b.Index) => (b.direct? u go rs fuel).get (all u)
        let f : Family w c s.visible ms rs := ⟨b, ⟨v⟩, fun u => (g u).val, fun u => (g u).property.1⟩
        f.check? t src pub (fun u δ ds => Indreln.Positive.monotone_of_direct w.runtime δ ds _ (g u).property.2)
      else none
    else none
  | _ => none

/-- First try direct calls at the unique unsized assignment. The
symbolic reader can forward a method at infinitely many lengths. -/
def checked (t : Surface.Target) (fuel := 256) : Supply t := fun w c s d pub go =>
  direct t fuel w c s d pub go <|> Unary.supply t fuel w c s d pub go

end Silmaril.Logic.Lem.Indreln.Source.Qualified
