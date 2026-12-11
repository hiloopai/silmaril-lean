module

public import Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Thms
public import Silmaril.Logic.Lem.Directives.Linker.Agreement

/-! # Type coordinates and certified references for translating saved clients -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client
open Core Elaboration

/-- A site identifies the *map* between two types. Comparing only the
endpoint types would conflate different bijections of the same carriers. -/
inductive Shape (n : Nat) where
  | site (i : Fin n)
  | bool
  | prod (a b : Shape n)
  | list (a : Shape n)
  | arr (a b : Shape n)
  deriving DecidableEq

variable {n d : Nat} {w v : World} {D J : TypeModel}

def Shape.types (X : Fin n → Types D J) : Shape n → Types D J
  | .site i => X i
  | .bool => .bool
  | .prod a b => (a.types X).prod (b.types X)
  | .list a => (a.types X).list
  | .arr a b => (a.types X).arr (b.types X)

/-- Compute binder types without computing the carrier equivalences. -/
structure Names (D J : TypeModel) (n : Nat) where
  src : Fin n → Ty 0
  dst : Fin n → Ty 0
  back : Erased (∀ i, Value J (dst i) ≃ Value D (src i))

noncomputable def Names.maps (ids : Names D J n) (i : Fin n) : Types D J :=
  ⟨ids.src i, ids.dst i, ids.back.out i⟩

def Shape.type (X : Fin n → Ty 0) : Shape n → Ty 0
  | .site i => X i
  | .bool => .bool
  | .prod a b => .prod (a.type X) (b.type X)
  | .list a => .list (a.type X)
  | .arr a b => .arr (a.type X) (b.type X)

variable (ids : Names D J n)

theorem Names.left (a : Shape n) : a.type ids.src = (a.types ids.maps).src := by
  induction a <;> simp_all [Shape.type, Shape.types, Names.maps, Types.list, Types.prod, Types.arr, Types.bool]

theorem Names.right (a : Shape n) : a.type ids.dst = (a.types ids.maps).dst := by
  induction a <;> simp_all [Shape.type, Shape.types, Names.maps, Types.list, Types.prod, Types.arr, Types.bool]

def Names.domain? (ids : Names D J n) : Ty 0 → Option (Shape n)
  | .bool => some .bool
  | .prod a b => return .prod (← ids.domain? a) (← ids.domain? b)
  | .list a => return .list (← ids.domain? a)
  | .arr a b => return .arr (← ids.domain? a) (← ids.domain? b)
  | a => ((List.finRange n).find? fun i => decide (ids.src i = a)).map Shape.site

/-- Exact syntax on both sides, with the evaluation law of Program. -/
def Elaborates (w v : World) (Γ : Context w.types v.types d) (a : Types w.types v.types)
    (s : Linked w.frag 0 d) (t : Linked v.frag 0 d) : Prop :=
  ∃ p : Program w.runtime v.runtime Γ a, p.src.erase = s ∧ p.dst.erase = t

/-- Turn a successful syntax comparison into a paired program on the
original intrinsic terms. This also works for linked claim bodies. -/
def Elaborates.program {Γ : Context w.types v.types d} {a : Types w.types v.types}
    {s : Term w.frag Γ.src a.src} {t : Term v.frag Γ.dst a.dst}
    (h : Elaborates w v Γ a s.erase t.erase) : Program w.runtime v.runtime Γ a :=
  ⟨s, t, by
    obtain ⟨p, hs, ht⟩ := h
    rw [← Term.erase_injective hs, ← Term.erase_injective ht]; exact p.commutes⟩

/-- A global interpretation is supplied once per instance. It must
justify the two bare references, including all phantom arguments. -/
structure Binding (w v : World) (ids : Names w.types v.types n) where
  shape : Shape n
  src : Ref w.frag 0
  dst : Ref v.frag 0
  valid : ∀ {d} (Γ : Context w.types v.types d),
    Elaborates w v Γ (shape.types ids.maps) (.global src) (.global dst)
  identify? : (x : Ref w.frag 0) → Option (PLift (x = src)) := fun x => Directives.Linker.sameRef w.symbolEq x src

/-- The syntax is executable even when the witness in Prop uses a
noncomputable equivalence. A caller can recheck the result independently. -/
structure Translation (ids : Names w.types v.types n) (γ : Fin d → Shape n)
    (s : Linked w.frag 0 d) where
  shape : Shape n
  term : Linked v.frag 0 d
  valid : ∀ (Γ : Context w.types v.types d), (∀ i, Γ.slot i = (γ i).types ids.maps) →
    Elaborates w v Γ (shape.types ids.maps) s term

noncomputable def Names.context (γ : Fin d → Shape n) : Context D J d :=
  ⟨fun i => ((γ i).types ids.maps).src, fun i => ((γ i).types ids.maps).dst, fun i => ((γ i).types ids.maps).back⟩

/-- The input and generated output recheck as the two halves of one
commuting program, also when the term has free variables. -/
theorem Translation.checked {ids : Names w.types v.types n} {γ : Fin d → Shape n} {s : Linked w.frag 0 d}
    (u : Translation ids γ s) :
    ∃ p : Program w.runtime v.runtime (ids.context γ) (u.shape.types ids.maps),
      s.check _ _ = some p.src ∧ u.term.check _ _ = some p.dst := by
  obtain ⟨p, hs, ht⟩ := u.valid (ids.context γ) (fun _ => rfl)
  exact ⟨p, (Linked.check_eq_some_iff _).mpr hs, (Linked.check_eq_some_iff _).mpr ht⟩

end Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client
