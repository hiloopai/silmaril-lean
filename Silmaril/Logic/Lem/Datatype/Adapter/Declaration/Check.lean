module

public import Silmaril.Logic.Lem.Datatype.Adapter.Declaration.Operators
public import Silmaril.Logic.Lem.Datatype.Adapter.Setup.Compare
import Silmaril.Proofs.Logic.Lem.Datatype.Adapter.Declaration

/-! # Check the actual scoped declaration and install its constructors -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Adapter
open Core Elaboration

/-- Every member of an allocated group enters both lexical namespaces
with precisely the checked expansion, including transparent aliases. -/
theorem Assigned.binding {P : Prepared} {s : Scope} {ds : List Surface.TypeDef}
    (a : Assigned P s ds) (d : Surface.TypeDef) (mem : d ∈ ds) :
    let out := s.install a.pub (.types ds)
    ∃ e, P.ledger.visible.lookup (s.key d.name.val) = some e ∧
      a.batch.scope.visible.lookup (s.key d.name.val) = some e ∧
      out.visible.typeBindingAt [d.name.val] = some e ∧ out.exports.typeBindingAt [d.name.val] = some e :=
  Proofs.binding a d mem

theorem Allocation.binding {P : Prepared} {s : Scope} {ds : List Surface.TypeDef}
    (a : Allocation P s ds) (d : Surface.TypeDef) (mem : d ∈ ds) :
    let out := s.install (publication a.batch) (.types ds)
    ∃ e, P.ledger.visible.lookup (s.key d.name.val) = some e ∧
      a.batch.scope.visible.lookup (s.key d.name.val) = some e ∧
      out.visible.typeBindingAt [d.name.val] = some e ∧ out.exports.typeBindingAt [d.name.val] = some e :=
  (Assigned.regular a).binding d mem

theorem exposes (w : World) {H : Header} {G : Group H} (ks : List Key)
    (fresh : ∀ k ∈ ks, (w.lookup k).isNone) (h : G.Realizes w.types)
    (i : H.Index) (c : G.Tag i) (x : String)
    (name : (G.body i).constructorName c = some x) (ok : Presents ks G i c) :
    Exposes (w.install (primitives ks G w fresh h)).frame h i c x :=
  Proofs.exposes w ks fresh h i c x name ok []

theorem exports (w : World) {H : Header} {G : Group H} (ks fs : List Key)
    (fresh : ∀ k ∈ ks, (w.lookup k).isNone) (free : ∀ k ∈ fs, (w.familyAt k).isNone)
    (h : G.Realizes w.types) (i : H.Index) (c : G.Tag i) (x : String)
    (name : (G.body i).constructorName c = some x)
    (ok : Presents (if H.lengths = 0 then ks else fs) G i c) :
    Exports (w.install (primitives ks G w fresh h fs)).frame h i c x :=
  Proofs.exports w ks fs fresh free h i c x name ok

theorem Mixed.exports (w : World) {H : Header} {G : Group H} {heads : H.Index → TypeCtor}
    {L : Indexed.Labels G heads} (ks fs : List Key)
    (fresh : ∀ k ∈ ks, (w.lookup k).isNone) (free : ∀ k ∈ fs, (w.familyAt k).isNone)
    (h : L.Realizes w.types) (i : H.Index) (c : G.Tag i) (x : String)
    (name : (G.body i).constructorName c = some x)
    (ok : Presents (if (heads i).numArity = 0 then ks else fs) G i c) :
    Mixed.Exports (w.install (Mixed.primitives L ks fs w fresh h)).frame h i c x :=
  Proofs.mixedExports w ks fs fresh free h i c x name ok

def Prepared.allocation (P : Prepared) (s : Scope) (ds : List Surface.TypeDef) :
    Check (Allocation P s ds) := do
  let some first := ds.head? | reject default "empty type declaration"
  let key := s.key first.name.val
  let some ⟨g, hg⟩ := P.families.attach.find? (fun f => f.val.first == key)
    | reject first.name.span s!"no preallocated carriers for {repr key}"
  unless availableTypes s ds do reject first.name.span "type name already declared"
  let b ← Source.elaborate s.path (environment g.before s.visible ds) ds
  letI : Decidable (Matches P.ledger b) := by unfold Matches; infer_instance
  if h : schema b = g.schema ∧ Matches P.ledger b then return ⟨g, hg, b, h.1, h.2⟩
  else reject first.name.span "datatype signature differs from the allocated carriers"

def Prepared.assigned (P : Prepared) (s : Scope) (ds : List Surface.TypeDef) :
    Check (Assigned P s ds) := do
  let some first := ds.head? | reject default "empty type declaration"
  let key := s.key first.name.val
  match P.indexed.attach.find? (fun f => f.val.first == key) with
  | none =>
    match P.nested.attach.find? (fun f => f.val.first == key) with
    | none => (P.allocation s ds).map Assigned.regular
    | some ⟨g, mem⟩ =>
      match eq : ds with
      | [d] => (P.iteration s d g mem).map fun a => .nested (eq.symm ▸ a)
      | _ => reject first.name.span "expected a singleton nested datatype"
  | some ⟨g, hg⟩ =>
    unless availableTypes s ds do reject first.name.span "type name already declared"
    let ⟨b, _⟩ ← Indexed.elaborateUsing g.prior s.path (environment g.before s.visible ds) ds
    if h : b.schema = g.schema ∧ BindingsMatch P.ledger b.scope s.path ds then
      return .indexed ⟨g, hg, b, h.1, h.2⟩
    else reject first.name.span "datatype signature differs from the allocated carriers"

def Prepared.plan (P : Prepared) : Planner := fun _ s d =>
  match d.val with
  | .types ds => some ((P.assigned s ds).map Assigned.pub)
  | _ => none

def Prepared.install (P : Prepared) (r : Rules)
    (admitDecl : ∀ w s d p v, Declaration P w s d p v → r.declaration w s d p v)
    (w : World) (hr : w.rules = some r) (hd : w.types = P.types)
    (s : Scope) (d : Surface.Decl) (p : Publication) :
    Option (Check (Installation w s d p)) :=
  match shape : d.val with
  | .types ds => some <| (P.assigned s ds).bind fun a => do
    if hp : p = a.pub then
      let ks := p.values.map s.key
      let .isTrue fresh := (inferInstance : Decidable (∀ k ∈ ks, (w.lookup k).isNone))
        | reject d.span "duplicate constructor"
      let fs := p.families.map s.key
      let .isTrue free := (inferInstance : Decidable (∀ k ∈ fs, (w.familyAt k).isNone))
        | reject d.span "duplicate constructor family"
      match a, hp with
      | .regular b, hp =>
        let G := b.batch.group
        let h : G.Realizes w.types := hd.symm ▸ b.realizes
        let keys := if (schema b.batch).header.lengths = 0 then ks else fs
        if all : ∀ i c, Presents keys G i c then
          let e := Extension.install w (primitives ks G w fresh h fs) (by simp [hr])
          return ⟨_, e, r, hr, admitDecl _ _ _ _ _ ⟨hd, rfl, ds, shape, .regular b, hp, h,
            fun i c x hx => exports w ks fs fresh free h i c x hx (all i c)⟩⟩
        else reject d.span "duplicate or inconsistent constructor identity"
      | .indexed b, hp =>
        let L := b.batch.labels
        let h : L.Realizes w.types := hd.symm ▸ b.realizes
        let keys := fun i : (Source.header s.path ds b.batch.scope).Index =>
          if (Indexed.head i).numArity = 0 then ks else fs
        if all : ∀ i c, Presents (keys i) b.batch.group i c then
          let e := Extension.install w (Mixed.primitives L ks fs w fresh h) (by simp [hr])
          return ⟨_, e, r, hr, admitDecl _ _ _ _ _ ⟨hd, rfl, ds, shape, .indexed b, hp, h,
            fun i c x hx => Mixed.exports w ks fs fresh free h i c x hx (all i c)⟩⟩
        else reject d.span "duplicate or inconsistent constructor identity"
      | .nested b, hp =>
        let h : b.original.family.Realizes w.types := hd.symm ▸ b.realizes
        if unused : ∀ c, (w.lookup (b.original.key c)).isNone then
          let e := Extension.install w (Nested.Link.primitives b.original w h unused) (by simp [hr])
          return ⟨_, e, r, hr, admitDecl _ _ _ _ _ ⟨hd, rfl, ds, shape, .nested b, hp,
            Nested.Link.exposes w h unused b.formed.property.2.2⟩⟩
        else reject d.span "duplicate nested constructor"
    else reject d.span "incorrect datatype publication"
  | _ => none

end Silmaril.Logic.Lem.Datatype.Adapter
