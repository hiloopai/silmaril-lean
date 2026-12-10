module

public import Silmaril.Logic.Lem.Core.Library.Defs

/-! # Positive evidence for equality of typed primitive symbols -/

@[expose] public section
namespace Silmaril.Logic.Lem.Core

/-- Failure is inconclusive, including on identical opaque symbols. -/
abbrev Fragment.SymbolEq (F : Fragment) := (s : Scheme) → (x y : F.Const s) → Option (PLift (x = y))

namespace Fragment.SymbolEq

variable {F G : Fragment}

def unknown : F.SymbolEq := fun _ _ _ => none

def ofDecidable (eq : ∀ s, DecidableEq (F.Const s)) : F.SymbolEq := fun s x y =>
  letI := eq s
  if h : x = y then some ⟨h⟩ else none

/-- Different summands are distinct identities even at the same scheme. -/
def sum (a : F.SymbolEq) (b : G.SymbolEq) : (F.sum G).SymbolEq
  | s, .inl x, .inl y => (a s x y).map fun e => ⟨congrArg Sum.inl e.down⟩
  | s, .inr x, .inr y => (b s x y).map fun e => ⟨congrArg Sum.inr e.down⟩
  | _, _, _ => none

theorem ofDecidable_iff (eq : ∀ s, DecidableEq (F.Const s)) (s : Scheme) (x y : F.Const s) :
    (ofDecidable eq s x y).isSome ↔ x = y := by
  unfold ofDecidable
  split <;> simp [*]

theorem sum_left (a : F.SymbolEq) (b : G.SymbolEq) (s : Scheme) (x y : F.Const s) :
    (a.sum b s (.inl x) (.inl y)).isSome = (a s x y).isSome := by
  simp [sum]

theorem sum_right (a : F.SymbolEq) (b : G.SymbolEq) (s : Scheme) (x y : G.Const s) :
    (a.sum b s (.inr x) (.inr y)).isSome = (b s x y).isSome := by
  simp [sum]

end Fragment.SymbolEq

deriving instance DecidableEq for Data.Sym, Lists.Sym

def Data.symbolEq : Data.fragment.SymbolEq :=
  .ofDecidable (fun s => (inferInstance : DecidableEq (Data.Sym s)))

def Lists.symbolEq : Lists.fragment.SymbolEq :=
  .ofDecidable (fun s => (inferInstance : DecidableEq (Lists.Sym s)))

end Silmaril.Logic.Lem.Core
