module

public import Silmaril.Logic.Lem.Numeric.Class.Instance
public import Silmaril.Logic.Lem.Numeric.Adapter.Call

/-! # Lexical method selection at a numeric instance -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Class
open Classes
open Elaboration (World Key Namespace Check reject components)
open Core (Term Ctx Ref TypeModel Model TyEnv)
variable {w : World} {ns : Namespace} {notes : List Note} {p : Surface.Path}

/-- The caller's type suggests a width. It cannot replace checking
the selector profile and the most recent factory for that exact width. -/
structure Call (w : World) (notes : List Note) (ns : Namespace) (p : Surface.Path) where
  cls : Header
  index : cls.Index
  width : Nat
  resolves : ns.Resolves (components p) (cls.key index)
  method : (methods notes).lookup (cls.key index) = some ⟨cls, index⟩
  installed : (w.familyAt (cls.key index)).map Family.profile = some (cls.inputs index).lower
  key : Key
  chosen : (factories notes).lookup (cls.path, width) = some key
  factory : w.frag.Const (cls.factory width)
  found : w.lookup key = some ⟨cls.factory width, factory⟩

namespace Call
variable (u : Call w notes ns p) {n d : Nat} {Γ : Ctx n d}

def fields (n : Nat) (j : u.cls.Index) : Core.Ty n := (u.cls.atWidth u.width j).subst Fin.elim0
abbrev type (n : Nat) := u.fields n u.index
def ref (n : Nat) : Ref w.frag n := ⟨_, u.factory, Fin.elim0⟩
theorem layout : (u.ref n).type = Dictionary.type (u.fields n) := Dictionary.subst_type _ _

/-- As for ordinary classes, inline the projection of the selected dictionary. -/
def term : Term w.frag Γ (u.type n) := Dictionary.project w.data ((u.ref n).term u.layout) u.index

def value {D : TypeModel} (M : @Model D w.frag) (δ : TyEnv n) : @Core.Val _ D δ (u.type n) :=
  Dictionary.get δ (u.layout ▸ (u.ref n).eval M δ) u.index

private theorem value_cast {D : TypeModel} (M : @Model D w.frag) (δ : TyEnv n) (ρ : Core.Env δ Γ)
    (r : Ref w.frag n) {a} (h : r.type = a) :
    (r.term h).eval M δ ρ = (h ▸ r.eval M δ : Core.Val δ a) := by cases h; rfl

theorem eval {D : TypeModel} (M : @Model D w.frag) (data : M.reduct w.data = Core.Data.model)
    (δ : TyEnv n) (ρ : Core.Env δ Γ) : u.term.eval M δ ρ = u.value M δ := by
  unfold term value
  rw [Dictionary.project_eval M δ ρ w.data data, value_cast]

end Call

def resolve (w : World) (notes : List Note) (ns : Namespace) (p : Surface.Path)
    {n} (ex : Source.Expected (Ty n 0)) : Check (Call w notes ns p) := do
  let sp := p.root.span
  let ⟨k, hk⟩ ← ns.resolve sp (components p)
  match hm : (methods notes).lookup k with
  | none => reject sp "unknown numeric method"
  | some ⟨c, i⟩ =>
    if ok : k = c.key i ∧ (w.familyAt (c.key i)).map Family.profile = some (c.inputs i).lower then do
      let m ← Numeric.Adapter.select (c.plain i) [] (Numeric.Adapter.observe (c.type i) ex) sp
      let width := (m.sizes 0).eval Fin.elim0
      match hf : (factories notes).lookup (c.path, width) with
      | none => reject sp s!"no numeric class instance at width {width}"
      | some key =>
        match found : w.lookup key with
        | none => reject sp "missing numeric instance factory"
        | some ⟨sc, sym⟩ =>
          if eq : sc = c.factory width then
            return ⟨c, i, width, ok.1 ▸ hk, ok.1 ▸ hm, ok.2, key, hf, eq ▸ sym, by cases eq; exact found⟩
          else reject sp "incorrect numeric instance factory type"
    else reject sp "incorrect numeric class method profile"

end Silmaril.Logic.Lem.Numeric.Class
