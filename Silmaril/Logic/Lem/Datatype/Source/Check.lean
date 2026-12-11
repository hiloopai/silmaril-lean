module

public import Silmaril.Logic.Lem.Datatype.Source.Defs
public import Silmaril.Logic.Lem.Datatype.Source.FullSet.Defs
public import Silmaril.Logic.Lem.Datatype.Source.Types.Check
public import Silmaril.Logic.Lem.Datatype.Thms

/-! # Two-pass elaboration of a Lem type group -/

public section
namespace Silmaril.Logic.Lem.Datatype.Source
open Core
open Elaboration (Key Check reject)

private def declare (path : Key) (E : Env) (d : Surface.TypeDef) :
    Check {F // Declares path E d F} := do
  let p := profile d.params
  let x := d.name.val
  let span := d.name.span
  let .isTrue unused := (inferInstance : Decidable (path ++ [x] ∉ E.declared))
    | reject span s!"duplicate type {x}"
  let .isTrue ps := (inferInstance : Decidable (p.types.Nodup ∧ p.lengths.Nodup))
    | reject span s!"duplicate parameter in {x}"
  let .isTrue names := (inferInstance : Decidable (SupportedSection d)) | do
    if let some (key, _) := d.nameSection then
      if key.val != "name" then reject key.span "expected a name restriction"
    if d.body matches .abbrev _ then reject span "name restriction on a type abbreviation"
    reject span "unsupported variable name restriction"
  let fresh : Fresh path E d := ⟨unused, ps.1, ps.2, names⟩
  let nominal := E.bind path x (p.nominal path x)
  match e : d.body with
  | .opaque => return ⟨E.external path x p, .opaque fresh e⟩
  | .abbrev rhs =>
    let ⟨t, ht⟩ ← lowerType E p rhs
    let ⟨k, hk⟩ ← freeze rhs t ht
    return ⟨E.bind path x ⟨p, t, k⟩, .abbrev fresh e ht hk⟩
  | .record fs =>
    let all := keys path fs ++ E.fields
    if fs.isEmpty then reject span s!"empty fields in {x}"
    if unique : all.Nodup then return ⟨{ nominal with fields := all }, .record fresh e unique⟩
    else reject span s!"duplicate fields in {x}"
  | .variant cs =>
    let all := keys path cs ++ E.ctors
    if cs.isEmpty then reject span s!"empty constructors in {x}"
    if unique : all.Nodup then return ⟨{ nominal with ctors := all }, .variant fresh e unique⟩
    else reject span s!"duplicate constructors in {x}"

/-- Check the shared lexical declarations before inspecting any inductive fields. -/
def declareAll (path : Key) (E : Env) :
    (ds : List Surface.TypeDef) → Check {F // DeclaresAll path E ds F}
  | [] => .ok ⟨E, .nil⟩
  | d :: ds => do
    let ⟨F, hf⟩ ← declare path E d
    let ⟨G, hg⟩ ← declareAll path F ds
    return ⟨G, .cons hf hg⟩

variable {H : Header} {p : Profile}

def lowerField (E : Env) (h : Aligned H p) (x : Surface.Ty) :
    Check {s // FieldOf E h x s} := do
  let ⟨t, ht⟩ ← lowerType E p x
  let some ⟨s, hs⟩ := Field.classify H (h.cast t)
    | reject x.span (if one : H.names.length = 1 then
        FullSet.diagnostic (H.self Adapter.anchor ⟨0, by omega⟩) ((h.cast t).erase Adapter.anchor)
      else FullSet.unsupported)
  return ⟨s, t, ht, hs⟩

private def layout (E : Env) (h : Aligned H p) (xs : List Surface.Ty) :
    Check {b // LayoutOf E h xs b} := do
  let args ← collect fun j => lowerField E h (xs.get j)
  return ⟨⟨xs.length, fun j => (args j).val⟩, rfl, fun j => (args j).property⟩

private def body (E : Env) (H : Header) (d : Surface.TypeDef) :
    Check {b : Body H // BodyOf E (profile d.params) d.body b} := do
  let p := profile d.params
  if ok : p.types.length = H.params ∧ p.lengths.length = H.lengths then
    let h : Aligned H p := ⟨ok.1, ok.2⟩
    match e : d.body with
    | .record xs =>
      let fs ← collect fun i => lowerField E h (atName xs i)
      return ⟨.record (names xs) (fun i => (fs i).val), e.symm ▸ BodyOf.record h (fun i => (fs i).property)⟩
    | .variant xs =>
      let bs ← collect fun i => layout E h (atName xs i)
      return ⟨.variant (names xs) (fun i => (bs i).val), e.symm ▸ BodyOf.variant h (fun i => (bs i).property)⟩
    | _ => reject d.name.span "expected a variant or record"
  else reject d.name.span "members of a recursive group need matching parameter counts"

/-- Accepts the payload of Surface.DeclNode.types. Opaque types use the input model. -/
def elaborate (path : Key) (E : Env) (ds : List Surface.TypeDef) : Check (Batch path E ds) := do
  let some first := ds.head? | reject default "empty type declaration"
  let ⟨scope, decls⟩ ← declareAll path E ds
  let H := header path ds scope
  let bs ← collect fun (i : H.Index) => body scope H (original i)
  let G : Group H := ⟨fun i => (bs i).val⟩
  let some ok := G.check?
    | reject first.name.span "type group has a reused head or lacks a finite constructor witness"
  return ⟨scope, decls, G, fun i => (bs i).property, ok⟩

end Silmaril.Logic.Lem.Datatype.Source
