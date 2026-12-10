module

public import Silmaril.Logic.Lem.ToHOL.Sequents.Thms

/-! # Finite specialization of intrinsic Lem terms to HOL Light

The default compiler uses occurrence order. It needs neither finiteness
nor decidable equality of the fragment. A caller can also provide a slot
allocator and validate its lookups in a shared table. -/

@[expose] public section

namespace Silmaril.Logic.Lem.ToHOL

open Core

variable {F : Fragment} {n d : Nat} {Γ : Ctx n d} {a : Ty n}

def refs {d : Nat} {Γ : Ctx n d} {a : Ty n} : Term F Γ a → List (Ref F n)
  | .var _ => []
  | .bool _ => []
  | .global r => [r]
  | .lam t => refs t
  | .app f x => refs f ++ refs x

def domains {d : Nat} {Γ : Ctx n d} {a : Ty n} : Term F Γ a → List (Ty n)
  | .lam (a := a) t => a :: domains t
  | .app f x => domains f ++ domains x
  | _ => []

/-- Collect the types used by any one or several terms in a common signature. -/
def makeLayout (locals : List (Ty n)) (rs : List (Ref F n)) : Layout n where
  types := ((locals ++ rs.map Ref.type).flatMap atoms).eraseDups
  slots := rs.map Ref.type
  covers a ha := fun _ hx => List.mem_eraseDups.mpr
    (List.mem_flatMap.mpr ⟨a, List.mem_append_right _ ha, hx⟩)

theorem makeLayout_covers {locals : List (Ty n)} {rs : List (Ref F n)} (h : a ∈ locals) :
    Covers (makeLayout locals rs).types a :=
  fun _ hx => List.mem_eraseDups.mpr
    (List.mem_flatMap.mpr ⟨a, List.mem_append_left _ h, hx⟩)

def layout (t : Term F Γ a) : Layout n :=
  makeLayout (List.ofFn Γ ++ domains t) (refs t)

def binding (t : Term F Γ a) : Binding F (layout t) := ⟨refs t, rfl⟩

theorem fits (t : Term F Γ a) : Fits (layout t).types Γ [] :=
  Fits.empty (fun i => makeLayout_covers (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩)))

/-- The allocator receives the occurrence number and the full instance. -/
def emit (xs : List (Ty n)) (slot : Nat → Ref F n → Nat) (depth start : Nat)
    {d : Nat} {Γ : Ctx n d} {a : Ty n} : Term F Γ a → HOLLight.Tm
  | .var i => var xs depth i.val (Γ i)
  | .global r => .const (.user (slot start r) [])
  | .bool v => literal v
  | .lam (a := a) t => .lam (ty xs a) (emit xs slot (depth + 1) start t)
  | .app f x => .app (emit xs slot depth start f) (emit xs slot depth (start + (refs f).length) x)

def term (t : Term F Γ a) : HOLLight.Tm :=
  emit (layout t).types (fun i _ => i) 0 0 t

namespace Equation

variable (p q : Term F Γ a)

/-- One free context and two disjoint intervals of constant occurrences. -/
def layout : Layout n :=
  makeLayout (List.ofFn Γ ++ (domains p ++ domains q)) (refs p ++ refs q)

def binding : Binding F (layout p q) := ⟨refs p ++ refs q, rfl⟩

theorem fits : Fits (layout p q).types Γ [] :=
  Fits.empty (fun i => makeLayout_covers (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩)))

def left := emit (layout p q).types (fun i _ => i) 0 0 p
def right := emit (layout p q).types (fun i _ => i) 0 (refs p).length q

end Equation

end Silmaril.Logic.Lem.ToHOL
