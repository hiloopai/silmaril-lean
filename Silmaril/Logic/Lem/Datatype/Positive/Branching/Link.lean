module

public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Source
public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Patterns
public import Silmaril.Logic.Lem.Datatype.Adapter.Declaration.Defs
public import Silmaril.Logic.Lem.Pattern.Linker.Defs
import Silmaril.Proofs.Logic.Lem.Datatype.Positive.Branching.Schema

/-! # Opt-in installation of a supplied regular W-type schema -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Positive.Branching
open Core Elaboration
variable {H : Header} {G : Group H}

def Schema.layout {C} (s : Schema C) : Adapter.Schema := ⟨s.header, s.group⟩

/-- The recipe fixes the external templates and all recursive indices.
One specialization distinguishes each power from a product. -/
theorem Schema.ext {s t : Schema} (l : s.layout = t.layout) (e : s.slots = t.slots) : s = t :=
  Proofs.schema_eq l e

instance : DecidableEq Schema := fun s t =>
  letI : DecidableEq Adapter.Schema := Adapter.Schema.layoutEq
  decidable_of_iff (s.layout = t.layout ∧ s.slots = t.slots)
    ⟨fun h => Schema.ext h.1 h.2, by rintro rfl; exact ⟨rfl, rfl⟩⟩

namespace Labels
variable {C : Description} (L : Labels G C)

def ctor (i : H.Index) (c : G.Tag i) : Entry L.fragment := ⟨_, .op Adapter.anchor i c .ctor⟩

def named : Fragment := ⟨fun s => Key × L.Sym s⟩

def keyed (k : Key) : Hom L.fragment L.named := fun _ z => (k, z)

def names (ks : List Key) (k : Key) : Option (Entry L.named) :=
  if k ∈ ks then (G.constructor? k).map fun id => (L.ctor id.1 id.2).map (L.keyed k)
  else none

theorem names_key (ks : List Key) (k : Key) (z : Entry L.named) (hz : L.names ks k = some z) :
    k = z.2.1 := by
  simp [names] at hz
  obtain ⟨_, _, _, _, rfl⟩ := hz
  rfl

variable [Carriers C] [View C]

def primitives (ks : List Key) (w : World) (fresh : ∀ k ∈ ks, (w.lookup k).isNone)
    (h : L.Realizes w.types) : Primitives w where
  frag := L.named
  symbolEq := .ofDecidable (fun s => (inferInstance : DecidableEq (Key × L.Sym s)))
  names := L.names ks
  fresh k _ hz := by simp [names] at hz; exact Option.isNone_iff_eq_none.mp (fresh k hz.1)
  unique k l z hx hy := (L.names_key ks k z hx).trans (L.names_key ks l z hy).symm
  reference s z := h.model s z.2
  implementation s z := h.model s z.2
  correct := rfl
  abstractModel := fun [_] s _ δ => (s.body.denote δ).point

/-- Require the actual public lookup and a model-preserving inclusion,
so the constructor law holds at every type argument. -/
def Exports (v : Frame) (h : L.Realizes v.types) (i : H.Index) (c : G.Tag i) (x : String) : Prop :=
  letI := v.types
  ∃ f : @Pattern.Includes v.types _ _ v.runtime h.model,
    v.lookup (H.modulePath ++ [x]) = some ((L.ctor i c).map f.hom)

theorem exports (ks : List Key) (w : World) (fresh : ∀ k ∈ ks, (w.lookup k).isNone)
    (h : L.Realizes w.types) (i : H.Index) (c : G.Tag i) (x : String)
    (name : (G.body i).constructorName c = some x) (ok : Adapter.Presents ks G i c) :
    L.Exports (w.install (L.primitives ks w fresh h)).frame h i c x := by
  let _ := w.types
  simp only [Adapter.Presents, name] at ok
  refine ⟨⟨(L.keyed (H.modulePath ++ [x])).comp Hom.right, rfl⟩, ?_⟩
  simp only [World.frame, World.install, World.batch, primitives, names, ok.1, ok.2, ↓reduceIte]; rfl
end Labels

/-- Allocation is separate from the rule used to check the actual source.
Other components may share these carriers. -/
structure Prepared (C : Description := regular) [Labels.Carriers C] where
  before : Source.Env
  schema : Schema C
  types : TypeModel
  realizes : schema.labels.Realizes types

def Batch.prepare {path E ds} (b : Batch path E ds) (D : TypeModel) : Prepared :=
  ⟨E, b.schema, b.schema.labels.install D b.checked, b.schema.labels.realizes D b.checked⟩

def Batch.pub {C path E ds} (b : Batch path E ds C) : Publication :=
  Adapter.typePublication path b.scope ds (Adapter.constructorNames ds) []

namespace Prepared
variable {C : Description} [Labels.Carriers C] [Labels.View C] [Reader C] [DecidableEq (Schema C)] (P : Prepared C)

abbrev Allocation (s : Scope) (ds : List Surface.TypeDef) :=
  {b : Batch s.path (Adapter.environment P.before s.visible ds) ds C //
    b.schema = P.schema ∧ P.schema.header.lengths = 0 ∧ Adapter.availableTypes s ds}

def allocation (s : Scope) (ds : List Surface.TypeDef) : Check (P.Allocation s ds) := do
  let .isTrue avail := (inferInstance : Decidable (Adapter.availableTypes s ds = true))
    | reject default "type already declared"
  let b ← elaborateWith C s.path (Adapter.environment P.before s.visible ds) ds
  if h : b.schema = P.schema ∧ P.schema.header.lengths = 0 then return ⟨b, h.1, h.2, avail⟩
  else reject default "expected the supplied unsized branching schema"

def Declaration (w : Frame) (s : Scope) (d : Surface.Decl) (p : Publication) (v : Frame) : Prop :=
  w.types = P.types ∧ v.types = w.types ∧
  ∃ ds, d.val = .types ds ∧ ∃ a : P.Allocation s ds, p = a.val.pub ∧
    ∃ h : P.schema.labels.Realizes v.types, ∀ i c x,
      (P.schema.group.body i).constructorName c = some x → P.schema.labels.Exports v h i c x

def rules (target : Surface.Target) : Rules where
  target
  basis := Basis.onWith P.realizes.model (.ofDecidable (fun s => (inferInstance : DecidableEq (P.schema.labels.Sym s))))
  declaration := P.Declaration

def adapter (t : Surface.Target) : Elaboration.Adapter (P.rules t) P.types := fun r part => {
  plan _ s d := match d.val with
    | .types ds => some ((P.allocation s ds).map fun a => a.val.pub)
    | _ => none
  install w hr hd s d p _ := match shape : d.val with
    | .types ds => some <| (P.allocation s ds).bind fun a => do
      let .isTrue hp := (inferInstance : Decidable (p = a.val.pub)) | reject d.span "different publication"
      let ks := p.values.map s.key
      let .isTrue fresh := (inferInstance : Decidable (∀ k ∈ ks, (w.lookup k).isNone))
        | reject d.span "duplicate constructor"
      let L := P.schema.labels
      let h : L.Realizes w.types := hd.symm ▸ P.realizes
      if all : ∀ i c, Adapter.Presents ks P.schema.group i c then
        let e := Extension.install w (L.primitives ks w fresh h) (by simp [hr])
        return ⟨_, e, r, hr, part.rules.2.2.1 _ _ _ _ _ ⟨hd, rfl, ds, shape, a, hp, h,
          fun i c x hx => L.exports ks w fresh h i c x hx (all i c)⟩⟩
      else reject d.span "inconsistent constructor identity"
    | _ => none }

def profile : Pattern.Linker.Profile :=
  letI := P.types
  Pattern.Linker.Profile.on P.realizes.model (@Pattern.instObservations P.types) fun f ns _ R =>
    { R with head? p := match Adapter.ctorKey ns p >>= P.schema.group.constructor? with
        | none => R.head? p
        | some id => some (Labels.Realizes.head f id) }

def policy (t : Surface.Target) := (P.rules t).union (Pattern.Linker.rulesWith P.profile t P.types) rfl

def supply (t : Surface.Target) {r} (i : Component (P.rules t) r P.types) (w : World)
    (hr : w.rules = some r) (hd : w.types = P.types) : P.profile.Evidence w.frame :=
  ⟨hd, includeThrough (i.includes hr hd) (Basis.onSelf P.realizes.model)⟩

def withPatterns (t : Surface.Target) : Elaboration.Adapter (P.policy t) P.types :=
  Pattern.Linker.attach (P.adapter t) P.profile (P.supply t)

end Prepared
end Silmaril.Logic.Lem.Datatype.Positive.Branching
