module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Sites

/-! # Intrinsic typing of omitted methods in the private class signature -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Reconstruction.Declarations
open Core Lem.Reconstruction.Expression
open Elaboration (World Namespace)

variable {w : World} {ctx : Adapter.Context} {ns : Namespace} {a : Source.ParsedInstance}
    {d : Surface.Decl} {i : Index d}

/-- The only extra form in an inactive row carries a complete ordinary
tree with type-only lookup. There is deliberately no live code handler. -/
inductive TypeOnly (w : World) (ctx : Adapter.Context) (ns : Namespace)
    (a : Source.ParsedInstance) (j : a.profile.cls.Field) :
    Site a.params → {n : Nat} → (Fin n → Site a.params) → Type 1 where
  | hidden {ls Γ e b} : Omitted ctx a j →
      Tree (ctx.checkView w ns ns.unavailable).lookup (ctx.inactiveScope ns) a.params
        (ordinary a.params) ls Γ e b →
      TypeOnly w ctx ns a j ⟨ls, Γ, e, b⟩ Fin.elim0

/-- The class checking view has no symbol comparator. Supply positive
identity evidence for ordinary and qualified references, including
the key and the complete prefix of a private declaration. -/
def sourceEq? {F : Fragment} (eq : F.SymbolEq) :
    {s t : Scheme} → (x : Symbol F s) → (y : Symbol F t) → Option (PLift (HEq x y))
  | s, t, .plain x, .plain y =>
    if h : s = t then (eq t (h ▸ x) y).map fun z => ⟨by cases h; cases z.down; rfl⟩ else none
  | _, _, .qualified p x, .qualified q y =>
    if h : p = q then (eq q.lower (h ▸ x) y).map fun z => ⟨by cases h; cases z.down; rfl⟩ else none
  | _, _, .method c i, .method e j =>
    if h : c = e ∧ i.val = j.val then some ⟨by cases h.1; cases Fin.ext h.2; rfl⟩ else none
  | _, _, _, _ => none

def privateView (w : World) (ctx : Adapter.Context) (ns : Namespace) : World :=
  let keyEq : Adapter.privateNames.SymbolEq := fun _ (x y : Elaboration.Key) =>
    if h : x = y then some ⟨h⟩ else none
  let eq := w.symbolEq.sum keyEq
  { ctx.checkView w ns ns.unavailable with
    symbolEq := fun _ x y => (sourceEq? eq x y).map fun h => ⟨eq_of_heq h.down⟩ }

/-- Keep the typed source and insertion for the same omitted field and
the same preceding factories. Never evaluate the checking world. -/
structure Inactive (w : World) (ctx : Adapter.Context) (ns : Namespace) (m : Written d a i) where
  omitted : Omitted ctx a m.field
  backend : Backend w.frag
  ops : backend.data = w.data
  entries : Adapter.Installed w ctx.factories backend.instances
  term : Term (source (w.frag.sum Adapter.privateNames)) Fin.elim0
    (a.profile.cls.field a.profile.spec.plain.body m.field)
  typed : Adapter.TypedAt (ctx.checkView w ns ns.unavailable) (ctx.inactiveScope ns)
    a.params (a.bodies m.field).val _ term
  inserted : ∃ u, Adapter.Inserts (backend.map Hom.left) a.profile.spec term u
  method : Method (privateView w ctx ns) (ctx.inactiveScope ns) a.params []
    noForms (fun _ _ => True) m.binding term

variable {m : Written d a i}

def Inactive.operand (u : Inactive w ctx ns m) :
    Operand w ns a.params (TypeOnly w ctx ns a m.field) m.binding.body :=
  let b := u.method.operand
  ⟨b.locals, b.ctx, b.type, .form (.hidden u.omitted b.tree) (fun j => j.elim0)⟩

theorem Inactive.checked (u : Inactive w ctx ns m) :
    Adapter.InactiveField w ctx ns ns.unavailable a u.backend m.field := by
  obtain ⟨v, hv⟩ := u.inserted
  exact ⟨u.term, v, u.typed, hv⟩

def inactive? (w : World) (ctx : Adapter.Context) (ns : Namespace) (m : Written d a i)
    (missing : Omitted ctx a m.field) (fuel : Nat) : Option (Inactive w ctx ns m) := do
  let some ⟨rs, hr⟩ := Adapter.load w ctx.factories | none
  let B : Backend w.frag := ⟨w.data, rs, fuel⟩
  let view := ctx.checkView w ns ns.unavailable
  let scope := ctx.inactiveScope ns
  let .ok ⟨t, ht⟩ := Adapter.checkAt view scope a.params (a.bodies m.field) fuel
    (a.profile.cls.field a.profile.spec.plain.body m.field) | none
  let .ok ⟨hc⟩ := Adapter.requireClear d.span (Adapter.clearUses t) | none
  let ext := B.map (Hom.left (G := Adapter.privateNames))
  match h : ext.body a.profile.spec t with
  | none => none
  | some u =>
    let v := privateView w ctx ns
    let go := Read.read v scope (X := ordinary a.params) noForms (fun _ _ => True)
      (fun _ => Read.decline v _ _ _) fuel
    let r ← method? go Binding.ordinary_exposes [] m.binding t
    return ⟨missing, B, rfl, hr, t, ht, ⟨u, hc, ext.translate_sound h⟩, r⟩

end Silmaril.Logic.Lem.Classes.Reconstruction.Declarations
