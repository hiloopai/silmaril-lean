module

public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Publication
public import Silmaril.Logic.Lem.Numeric.Adapter.Call
import Silmaril.Proofs.Logic.Lem.Datatype.Positive.Branching.Publication

/-! # Linking several branching declarations on one carrier table -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Positive.Branching
open Core Elaboration
variable {U : Profiles} {C : Description U} {H : Header} {G : Group H}

theorem Labels.exports [Labels.Carriers C] [Labels.View C] (L : Labels G C)
    (ks fs : List Key) (w : World) (fresh : ∀ k ∈ ks, (w.lookup k).isNone)
    (free : ∀ k ∈ fs, (w.familyAt k).isNone) (h : L.Realizes w.types) (i : H.Index) (c : G.Tag i)
    (x : String) (name : (G.body i).constructorName c = some x)
    (ok : Adapter.Presents (if (U.head H i).numArity = 0 then ks else fs) G i c) :
    L.Published (w.install (L.primitives ks fs w fresh h)).frame h i c x :=
  Proofs.exports L ks fs w fresh free h i c x name ok

def Batch.pub {path E ds} (b : Batch path E ds C) : Publication :=
  let (ordinary, sized) := ds.partition fun d => (Source.profile d.params).lengths.isEmpty
  Adapter.typePublication path b.scope ds (Adapter.constructorNames ordinary) (Adapter.constructorNames sized)

/-- Continue inside the same module. -/
def Batch.env {path E ds} (b : Batch path E ds C) : Source.Env :=
  { b.scope with heads := List.ofFn (U.head b.schema.header) ++ b.scope.heads }

/-- Keep qualified bindings for later modules. At each use the scope restricts visibility again. -/
def Batch.remember {path E ds} (b : Batch path E ds C) : Source.Env :=
  { b.env with visible := b.pub.typeBindings.map (fun (x, e) => (path ++ [x], e)) ++ E.visible }

structure Supplied (C : Description U) [Labels.Carriers C] (types : TypeModel) where
  before : Source.Env
  schema : Schema C
  realizes : schema.labels.Realizes types

/-- Every member of every group already has an interpretation in the
same table. Public names still enter the scope only at installation. -/
structure Prepared {U} (C : Description U := by exact regular) [Labels.Carriers C] (extra : Nat := 0) where
  before : Source.Env
  schema : Schema C
  types : TypeModel
  realizes : schema.labels.Realizes types
  others : List (Supplied C types)
  count : others.length = extra

def Batch.prepare {path E ds} (b : Batch path E ds) (D : TypeModel) : Prepared :=
  ⟨E, b.schema, b.schema.labels.install D b.checked, b.schema.labels.realizes D b.checked, [], rfl⟩

namespace Prepared
variable [Labels.Carriers C] {n : Nat} (P : Prepared C n)

def groups : List (Supplied C P.types) := ⟨P.before, P.schema, P.realizes⟩ :: P.others

abbrev Index := Fin P.groups.length
abbrev group (i : P.Index) := P.groups.get i

/-- With no additional groups, the checked index identifies the original schema. -/
theorem singleton (P : Prepared C) (i : P.Index) : (P.group i).schema = P.schema := by
  have len : P.groups.length = 1 := by simp [groups, P.count]
  have eq : i = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp (i.isLt.trans_eq len))
  rw [eq]; rfl

def candidates (path : Key) (ds : List Surface.TypeDef) : List P.Index :=
  (List.finRange _).filter fun i =>
    let H := (P.group i).schema.header
    H.modulePath == path && H.names == (Source.inductives ds).map (·.name.val)

def owner? (k : Key) : Option P.Index :=
  match (List.finRange _).filter fun i => ((P.group i).schema.group.constructor? k).isSome with
  | [i] => some i
  | _ => none

/-- A single candidate must own this declaration and all its
qualified constructor keys, including those published as families. -/
structure Allocation (s : Scope) (ds : List Surface.TypeDef) where
  index : P.Index
  unique : P.candidates s.path ds = [index]
  batch : Batch s.path (Adapter.environment (P.group index).before s.visible ds) ds C
  same : batch.schema = (P.group index).schema
  admits : C.admits (P.group index).schema.header
  available : Adapter.availableTypes s ds
  owns : ∀ k ∈ batch.pub.constructors, P.owner? (s.key k) = some index

variable [Reader C] [DecidableEq (Schema C)]

def allocation (s : Scope) (ds : List Surface.TypeDef) : Check (P.Allocation s ds) := do
  let .isTrue avail := (inferInstance : Decidable (Adapter.availableTypes s ds = true))
    | reject default "type already declared"
  match e : P.candidates s.path ds with
  | [i] =>
    let g := P.group i
    let .isTrue ha := (inferInstance : Decidable (C.admits g.schema.header = true))
      | reject default "unsupported branching header"
    let b ← elaborateWith C s.path (Adapter.environment g.before s.visible ds) ds
    if h : b.schema = g.schema ∧ ∀ k ∈ b.pub.constructors, P.owner? (s.key k) = some i then
      return ⟨i, e, b, h.1, ha, avail, h.2⟩
    else reject default "different branching schema or ambiguous constructor"
  | _ => reject default "expected exactly one supplied branching schema"

variable [Labels.View C]

def Declaration (w : Frame) (s : Scope) (d : Surface.Decl) (p : Publication) (v : Frame) : Prop :=
  w.types = P.types ∧ v.types = w.types ∧
  ∃ ds, d.val = .types ds ∧ ∃ a : P.Allocation s ds, p = a.batch.pub ∧
    let S := (P.group a.index).schema
    ∃ h : S.labels.Realizes v.types, ∀ i c x,
      (S.group.body i).constructorName c = some x → S.labels.Published v h i c x

def fragment : Fragment := ⟨fun s => Σ i : P.Index, (P.group i).schema.labels.Sym s⟩

def model : @Model P.types P.fragment := fun s z => (P.group z.1).realizes.model s z.2

def rules (target : Surface.Target) : Rules where
  target
  basis := Basis.onWith P.model (.ofDecidable (fun s => (inferInstance :
    DecidableEq (Σ i : P.Index, (P.group i).schema.labels.Sym s))))
  declaration := P.Declaration
  expression w ns ps ls Γ e _ t := Numeric.Adapter.Call w ns ps ls Γ e t

def adapter (t : Surface.Target) : Elaboration.Adapter (P.rules t) P.types := fun r part => {
  expressionKeys w hr _ ns ps go ls Γ δ e hint :=
    let c : Numeric.Adapter.Calls w r := ⟨hr, part.rules.2.1 w.frame⟩
    if ((Numeric.Adapter.callee e.val >>= Adapter.ctorKey ns) >>= P.owner?).isSome then
      c.hookKeys ns ps go ls Γ δ e hint
    else none
  plan _ s d := match d.val with
    | .types ds =>
      if (P.candidates s.path ds).isEmpty then none
      else some ((P.allocation s ds).map fun a => a.batch.pub)
    | _ => none
  install w hr hd s d p _ := match shape : d.val with
    | .types ds => if (P.candidates s.path ds).isEmpty then none else some <| (P.allocation s ds).bind fun a => do
      let .isTrue hp := (inferInstance : Decidable (p = a.batch.pub)) | reject d.span "different publication"
      let ks := p.values.map s.key
      let fs := p.families.map s.key
      let .isTrue fresh := (inferInstance : Decidable (∀ k ∈ ks, (w.lookup k).isNone))
        | reject d.span "duplicate constructor"
      let .isTrue free := (inferInstance : Decidable (∀ k ∈ fs, (w.familyAt k).isNone))
        | reject d.span "duplicate constructor family"
      let g := P.group a.index
      let L := g.schema.labels
      let h : L.Realizes w.types := hd.symm ▸ g.realizes
      let keys i := if (U.head g.schema.header i).numArity = 0 then ks else fs
      if all : ∀ i c, Adapter.Presents (keys i) g.schema.group i c then
        let e := Extension.install w (L.primitives ks fs w fresh h) (by simp [hr])
        return ⟨_, e, r, hr, part.rules.2.2.1 _ _ _ _ _ ⟨hd, rfl, ds, shape, a, hp, h,
          fun i c x hx => L.exports ks fs w fresh free h i c x hx (all i c)⟩⟩
      else reject d.span "inconsistent constructor identity"
    | _ => none }

def part (i : P.Index) : @Pattern.Includes P.types _ _ P.model (P.group i).realizes.model :=
  letI := P.types
  ⟨fun _ sym => ⟨i, sym⟩, rfl⟩

def profile : Pattern.Linker.Profile :=
  letI := P.types
  Pattern.Linker.Profile.on P.model (@Pattern.instObservations P.types) fun f ns _ R =>
    { R with head? p := (do
        let k ← Adapter.ctorKey ns p
        let i ← P.owner? k
        let id ← (P.group i).schema.group.constructor? k
        return Labels.Realizes.head (includeThrough f (P.part i)) id) <|> R.head? p }

def policy (t : Surface.Target) := (P.rules t).union (Pattern.Linker.rulesWith P.profile t P.types) rfl

def supply (t : Surface.Target) {r} (i : Component (P.rules t) r P.types) (w : World)
    (hr : w.rules = some r) (hd : w.types = P.types) : P.profile.Evidence w.frame :=
  ⟨hd, includeThrough (i.includes hr hd) (Basis.onSelf P.model)⟩

def withPatterns (t : Surface.Target) : Elaboration.Adapter (P.policy t) P.types :=
  Pattern.Linker.attach (P.adapter t) P.profile (P.supply t)

end Prepared
end Silmaril.Logic.Lem.Datatype.Positive.Branching
