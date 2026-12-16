module

public import Silmaril.SSA.SimpleProfiles.Nominal.Defs
public import Silmaril.SSA.SQLite.CallsABI.Nominal.Views.Syntax

/-! # Pointee erasure for Neel Krishnaswami's λ_iter profiles -/

@[expose] public section
namespace Silmaril.SSA.SimpleProfiles.Nominal

open SQLite.CallsABI.Nominal (View eraseType void_types void_erase)
open SQLite.CallsABI.Nominal.Dialect (mapType)

variable {s : Schema} {k : Kind}

/-- The common local-type dialect. Local predicates use a sum of units.
Named record storage is described by the original layouts in both views. -/
def Schema.locals (s : Schema) : SQLite.CallsABI.Nominal.Dialect :=
  ⟨s.spec, s.records, true⟩

theorem locals_wf (ok : s.WF) : s.locals.WF := ⟨ok.1, ok.2.1⟩

def voidSort (t : s.spec.Sort) : s.spec.voidPtr.Sort :=
  ⟨t.val.voidPtr, ((void_types s.spec.types).2 _).mpr (List.mem_map.mpr ⟨_, t.property, rfl⟩)⟩

abbrev voidType : TypeCode s → _root_.SSA.Ty s.spec.voidPtr.Sort := mapType voidSort

def includeVoid : _root_.SSA.Ty s.spec.voidPtr.Sort → _root_.SSA.Ty (s.locals.Sort .voidPtr) :=
  mapType (fun t => ⟨.atom t.val, decide_eq_true t.property⟩)

/-- Every local base type projects exactly as in the common CallsABI dialect. -/
theorem local_projection (a : TypeCode s) :
    includeVoid (voidType a) = s.locals.projectType .voidPtr (s.locals.includeType a) := by
  induction a <;> try rfl
  case prod _ _ hx hy => exact congr (congrArg _root_.SSA.Ty.prod hx) hy
  case sum _ _ hx hy => exact congr (congrArg _root_.SSA.Ty.sum hx) hy

theorem erase_voidType (a : TypeCode s) : eraseType (voidType a) = eraseType a := by
  induction a <;> simp [eraseType, voidType, mapType, voidSort, void_erase, *]

theorem erase_voidContext (Γ : List (TypeCode s)) :
    (Γ.map voidType).map eraseType = Γ.map eraseType := by
  rw [List.map_map]
  exact List.map_congr_left (fun a _ => erase_voidType a)

def viewType (v : View) : TypeCode s → _root_.SSA.Ty (v.body s.spec).Sort :=
  match v with
  | .typed => id
  | .voidPtr => voidType

theorem erase_viewType (v : View) (a : TypeCode s) :
    eraseType (viewType v a) = eraseType a := by
  cases v <;> first | rfl | exact erase_voidType a

/-- Change operand sorts only. The reference to the checked operation
and thus the original access and call obligations stay in the symbol. -/
abbrev Schema.signature (s : Schema) (k : Kind) (v : View) : _root_.SSA.Sig where
  Base := (v.body s.spec).Sort
  POp := Pure s
  EOp := Op s k
  psrc p := viewType v p.src
  ptrg p := viewType v p.trg
  esrc op := viewType v op.src
  etrg op := viewType v op.trg

def voidVar {Γ : List (TypeCode s)} {a : TypeCode s} :
    _root_.SSA.Var (S := s.typed k) Γ a →
      _root_.SSA.Var (S := s.signature k .voidPtr) (Γ.map voidType) (voidType a)
  | .z => .z
  | .s x => .s (voidVar x)

/-- A real λ_iter term over the projected body sorts. Data pointers
all have the same sort. Code-pointer prototypes and float locals survive. -/
def voidTerm {ε : _root_.SSA.Eff} {Γ : List (TypeCode s)} {a : TypeCode s} :
    _root_.SSA.Tm (s.typed k) ε Γ a →
      _root_.SSA.Tm (s.signature k .voidPtr) ε (Γ.map voidType) (voidType a)
  | .var x => .var (voidVar x)
  | .unit => .unit
  | .pop op x => .pop (S := s.signature k .voidPtr) op (voidTerm x)
  | .eop op x => .eop (S := s.signature k .voidPtr) op (voidTerm x)
  | .let_ x y => .let_ (voidTerm x) (voidTerm y)
  | .pair x y => .pair (voidTerm x) (voidTerm y)
  | .letpair x y => .letpair (voidTerm x) (voidTerm y)
  | .inl x => .inl (voidTerm x)
  | .inr x => .inr (voidTerm x)
  | .case x l r => .case (voidTerm x) (voidTerm l) (voidTerm r)
  | .abort x => .abort (voidTerm x)
  | .iter x y => .iter (voidTerm x) (voidTerm y)

theorem void_acyclic {ε : _root_.SSA.Eff} {Γ : _root_.SSA.Ctx (s.typed k)} {a : (s.typed k).Ty}
    (t : _root_.SSA.Tm (s.typed k) ε Γ a) : acyclic (voidTerm t) = acyclic t := by
  induction t <;> simp only [voidTerm, acyclic, *]
  all_goals first | assumption | congr 1 <;> assumption

end Silmaril.SSA.SimpleProfiles.Nominal
