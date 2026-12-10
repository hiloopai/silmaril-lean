module

public import Silmaril.Logic.Lem.Elaboration.File.Defs
public import Silmaril.Logic.Lem.Core.Thms

public section
namespace Silmaril.Logic.Lem.Elaboration.Proofs
open Core

variable {u v : World}

theorem injective (f : Extension u v) (s : Scheme) : Function.Injective (f.hom s) := by
  induction f with
  | id => exact fun _ _ h => h
  | add => exact fun _ _ h => Sum.inl.inj h
  | comp _ _ h g => exact g.comp h

theorem reduct [D : TypeModel] (f : Extension u v) : Model.reduct f.hom v.model = u.model := by
  induction f with
  | id | add => rfl
  | comp e f h g =>
    change Model.reduct e.hom (Model.reduct f.hom _) = _
    rw [g, h]

theorem data (f : Extension u v) : u.data.comp f.hom = v.data := by
  induction f with
  | id | add => rfl
  | comp e f h g =>
    change Hom.comp (Hom.comp _ e.hom) f.hom = _
    rw [h, g]

theorem lists (f : Extension u v) : u.lists.comp f.hom = v.lists := by
  induction f with
  | id | add => rfl
  | comp e f h g =>
    change Hom.comp (Hom.comp _ e.hom) f.hom = _
    rw [h, g]

theorem lookup (f : Extension u v) (x : Key) (c : Entry u.frag)
    (hx : u.lookup x = some c) : v.lookup x = some (c.map f.hom) := by
  induction f with
  | id => exact hx
  | add w k sig t fresh =>
    have ne : x ≠ k := by intro h; subst x; rw [fresh] at hx; cases hx
    simp only [World.extend, ite_eq_right ne, hx, Option.map_some, Extension.hom]
  | comp e f h g => exact g (c.map e.hom) (h c hx)

private def oldEntry {F G : Fragment} : Entry (F.sum G) → Option (Entry F)
  | ⟨s, .inl c⟩ => some ⟨s, c⟩
  | ⟨_, .inr _⟩ => none

private theorem unmap {w : World} {k x : Key} {s : Scheme} {t : Body w.frag s}
    {c : Entry (w.extend k s t).frag} (h : (w.extend k s t).lookup x = some c) :
    match oldEntry (F := w.frag) (G := single s) c with
    | none => x = k
    | some d => w.lookup x = some d := by
  by_cases e : x = k
  · simp only [World.extend, ite_eq_left e] at h
    cases Option.some.inj h
    exact e
  · simp only [World.extend, ite_eq_right e] at h
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp h
    exact hd

private def Distinct (w : World) :=
  ∀ (x y : Key) (c : Entry w.frag), w.lookup x = some c → w.lookup y = some c → x = y

private theorem distinct (f : Extension u v) (h : Distinct u) : Distinct v := by
  induction f with
  | id => exact h
  | comp _ _ a b => exact b (a h)
  | add w k s t _ =>
    intro x y c hx hy
    have a := unmap hx
    have b := unmap hy
    cases d : oldEntry (F := w.frag) (G := single s) c <;> rw [d] at a b
    · exact a.trans b.symm
    · exact h x y _ a b

theorem keys (f : Extension World.initial v) {x y : Key} {c : Entry v.frag}
    (hx : v.lookup x = some c) (hy : v.lookup y = some c) : x = y := by
  have initial : Distinct World.initial := fun _ _ _ bad => nomatch bad
  exact distinct f initial x y c hx hy

variable {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length}
variable {a : Ty ps.length} {l : Linked u.frag ps.length ls.length} {e : Surface.ExprNode}

theorem typed (h : Lowers u ns ps ls Γ e a l) : HasType u.frag Γ l a := by
  induction h with
  | var => exact .var _
  | global => exact .global _
  | bool => exact .bool _
  | nil => exact Term.erase_typed _
  | paren _ ih | block _ ih | typed _ _ ih | binop _ ih | cons _ ih => exact ih
  | app _ _ hf hx => exact .app hf hx
  | lam _ _ _ h => exact .lam h
  | letIn _ _ _ ht hb => exact .app (.lam hb) ht
  | ite _ _ _ hc ht hf => exact .app (.app (.app (Term.erase_typed _) hc) ht) hf
  | pair _ _ hl hr | list _ _ hl hr => exact .app (.app (Term.erase_typed _) hl) hr

theorem transport (f : Extension u v) (h : Lowers u ns ps ls Γ e a l) :
    Lowers v ns ps ls Γ e a (l.map f.hom) := by
  induction h with
  | var h k => exact .var h k
  | global r h k l => exact .global (r.map f.hom) h k (lookup f _ _ l)
  | bool => exact .bool
  | paren _ h => exact .paren h
  | block _ h => exact .block h
  | typed g _ h => exact .typed g h
  | binop _ h => exact .binop h
  | app _ _ h k => exact .app h k
  | lam d a _ h => exact .lam d a h
  | letIn a _ _ h k => exact .letIn a h k
  | cons _ h => exact .cons h
  | nil =>
    rw [← Term.erase_map, ← Term.map_comp, lists f]
    exact .nil
  | ite _ _ _ h k l =>
    simp only [Linked.map, ← Term.erase_map, ← Term.map_comp, data f]
    exact .ite h k l
  | pair _ _ h k =>
    simp only [Linked.map, ← Term.erase_map, ← Term.map_comp, data f]
    exact .pair h k
  | list _ _ h k =>
    simp only [Linked.map, ← Term.erase_map, ← Term.map_comp, lists f]
    exact .list h k

end Silmaril.Logic.Lem.Elaboration.Proofs
