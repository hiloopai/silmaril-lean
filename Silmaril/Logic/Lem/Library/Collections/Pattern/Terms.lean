module

public import Silmaril.Logic.Lem.Library.Collections.Adapter.Symbols
public import Silmaril.Logic.Lem.Library.Collections.Catalog.Logical
public import Silmaril.Logic.Lem.Pattern.Linker.Defs

/-! # Typed Set pattern tests from the existing collection basis -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Patterns
open Core Pattern

variable {D : TypeModel} {lib : Supply D} {F : Fragment} {M : Model F}
  {n d : Nat} {Γ : Ctx n d} {a b : Ty n}

/-- Use the same mathematical operations as the named imports. SetType
has no active methods on these targets. -/
structure Laws (h : Carriers D) (lib : Supply D) : Prop where
  empty : lib .empty = h.executable .hol none .empty
  insert : lib .insert = some h.insert
  cases : lib .cases = some h.cases

structure Kit (h : Carriers D) (lib : Supply D) (M : Model F) where
  laws : Laws h lib
  imports : Includes M (model lib)

namespace Kit
variable {h : Carriers D} (k : Kit h lib M)

def empty (a : Ty n) : Term F Γ (set a) :=
  let ref : Term (fragment lib) Γ (.arr .bool (set a)) :=
    .global (F := fragment lib) ⟨_, Sym.op .empty (by rw [k.laws.empty]; rfl), fun _ => a⟩
  .app (ref.map k.imports.hom) (.bool false)

def make (a : Ty n) : Closed F (.arr a (set a)) :=
  let ref : Term (fragment lib) (Ctx.push Fin.elim0 a) (.arr .bool (.arr a (.arr (set a) (set a)))) :=
    .global (F := fragment lib) ⟨_, Sym.op .insert (by rw [k.laws.insert]; rfl), fun _ => a⟩
  .lam (.app (.app (.app (ref.map k.imports.hom) (.bool false)) (.var 0)) (k.empty a))

def dispatch (s : Term F Γ (set a)) (e : Term F Γ b) (one : Term F Γ (.arr a b))
    (many : Term F Γ b) : Term F Γ b :=
  let ref : Term (fragment lib) Γ (.arr .bool (.arr (set a) (.arr b (.arr (.arr a b) (.arr b b))))) :=
    .global (F := fragment lib) ⟨_, Sym.op .cases (by rw [k.laws.cases]; rfl), args₂ a b⟩
  .app (.app (.app (.app (.app (ref.map k.imports.hom) (.bool false)) s) e) one) many

def test (single : Bool) (s : Term F Γ (set a)) : Term F Γ .bool :=
  k.dispatch s (.bool (!single)) (.lam (.bool single)) (.bool false)

/-- The selector result is observed only when the singleton test passed. -/
def pick (s : Term F Γ (set a)) (off : Term F Γ a) : Term F Γ a :=
  k.dispatch s off (.lam (.var 0)) off

end Kit
end Silmaril.Logic.Lem.Library.Collections.Patterns
