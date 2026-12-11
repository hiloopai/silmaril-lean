module

public import Silmaril.Logic.Lem.Datatype.Indexed.Ground.Defs
public import Silmaril.Logic.Lem.Datatype.Source.Types.Check

/-! # Specializing only the supplied ground instances -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Indexed.Ground
open Core
open Elaboration (Check reject)
variable {H : Header} {G : Group H} {heads : H.Index → TypeCtor} {p : TypeCtor}

theorem site_eq (a b : Site heads) (same : a.1 = b.1) (e : a.2.type = b.2.type) : a = b := by
  rcases a with ⟨i, ns, xs⟩; rcases b with ⟨j, ms, ys⟩; cases same
  obtain ⟨_, u, v⟩ := Ty.named.inj e; cases eq_of_heq u; cases eq_of_heq v; rfl

/-- Lookup by a complete closed nominal type, including the module path. -/
def resolve? (heads : H.Index → TypeCtor) (t : Ty 0) : Option {s : Site heads // s.2.type = t} :=
  match t with
  | .named a ns ts => (List.finRange _).findSome? fun i =>
    if e : a = heads i then by subst a; exact some ⟨⟨i, ns, ts⟩, rfl⟩ else none
  | _ => none

/-- Resolve a supplied sequence without dropping unknown heads or changing its order. -/
def resolve (heads : H.Index → TypeCtor) {n} (types : Fin n → Ty 0) :
    Check ((k : Fin n) → {s : Site heads // s.2.type = types k}) :=
  Source.collect fun k => do
    let some s := resolve? heads (types k) | reject default s!"not a group instance: {repr (types k)}"
    return s

variable (P : Plan heads) (x : Point p)

def route : {s : Field H} → (a : Label heads p s) → Check (Σ f, Route P x a f)
  | _, .atom t =>
    let b : Template 0 0 := Numeric.Ty.ofCore .param (x.apply t.val)
    if ok : b.Uses H.old then
      .ok ⟨_, .atom t ⟨b, ok⟩ ((Numeric.Ty.erase_ofCore _ _ _).trans (Ty.subst_id _))⟩
    else reject default "undeclared external type in specialized field"
  | _, .child i ns ts =>
    let child := x.next i ns ts
    let target : Site heads := ⟨i, child⟩
    match (List.finRange P.names.length).findSome? fun k =>
      if e : P.origin k = i ∧ (P.point k).type = child.type then
        some (⟨k, site_eq _ target e.1 e.2⟩ : {k // P.site k = target})
      else none with
    | some k => .ok ⟨_, .child i ns ts k.val k.property⟩
    | none => reject default s!"missing specialization of {repr child.type}"
  | _, .prod a b => do
    let y ← route a
    let z ← route b
    return ⟨_, .prod y.2 z.2⟩
  | _, .list a => do
    let y ← route a
    return ⟨_, .list y.2⟩
  | _, .power .. => reject default "recursive function field has no regular field form"
  | _, .wrap w .. => reject default s!"recursive nominal wrapper {w.head.name} has no regular field form"

variable (L : Labels G heads)

structure Checked where
  fields : Fields P L
  regular : fields.group.Checked
  separate : ∀ k i, P.header.head k ≠ heads i
  distinct : (List.ofFn fun k => (P.point k).type).Nodup

/-- Reject missing children even under a list that could be empty.
Constructors keep their order and may be distinguished by an instance suffix. -/
def specialize : Check (Checked P L) := do
  if P.names.isEmpty then reject default "empty specialization"
  if !(P.names.all (· != "")) || !P.names.Nodup then reject default "invalid ground type names"
  if H.old.any (fun t => t.modulePath == P.path && P.names.contains t.name) then
    reject default "ground type name is already in use"
  if !(∀ k j, Template.Uses H.old (Numeric.Ty.ofCore .param ((P.point k).args j) : Template 0 0)) then
    reject default "ground type arguments must use external heads"
  if !(∀ k c, ((G.body (P.origin k)).constructorName c).isSome) then
    reject default "expected a variant at each specialization"
  let constructors := (List.ofFn (P.namesOf G)).flatten
  if constructors.contains "" || !constructors.Nodup then reject default "invalid ground constructor names"
  if used : ∃ k i, (P.path, P.names.get k) = ((heads i).modulePath, (heads i).name) then
    reject default "ground type name shadows an indexed head"
  else if ok : (List.ofFn fun k => (P.point k).type).Nodup then
    let F : Fields P L ← Source.collect fun k => Source.collect fun c => Source.collect fun j =>
      route P (P.point k) (L.slot (P.origin k) c j)
    let some regular := F.group.check? | reject default "invalid regular group"
    return ⟨F, regular, fun k i e => used ⟨k, i, congrArg (fun a => (a.modulePath, a.name)) e⟩, ok⟩
  else reject default "duplicate ground instance"

end Silmaril.Logic.Lem.Datatype.Indexed.Ground
