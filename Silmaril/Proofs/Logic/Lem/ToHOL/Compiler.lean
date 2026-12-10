module

public import Silmaril.Logic.Lem.ToHOL.Defs

public section

namespace Silmaril.Logic.Lem.ToHOL.Proofs

open Core
open Institution.Metatheory.HOL (Seq)

variable {F G : Fragment} {n d : Nat} {Γ : Ctx n d} {a : Ty n} {l : Layout n}

theorem represents_emit (b : Binding F l) (slot : Nat → Ref F n → Nat) (k start : Nat)
    (t : Term F Γ a) (hc : ∀ a ∈ domains t, Covers l.types a)
    (hr : ∀ i r, (refs t)[i]? = some r → b.refs[slot (start + i) r]? = some r) :
    Represents b k t (emit l.types slot k start t) := by
  induction t generalizing k start with
  | var i => exact .var i
  | global r => exact .global (hr 0 r rfl)
  | bool v => exact .bool v
  | lam t ih =>
    exact .lam (hc _ (List.mem_cons_self ..))
      (ih _ _ (fun a ha => hc a (List.mem_cons_of_mem _ ha)) hr)
  | app f x ihf ihx =>
    refine .app (ihf _ _ (fun a ha => hc a (List.mem_append_left _ ha)) ?_)
      (ihx _ _ (fun a ha => hc a (List.mem_append_right _ ha)) ?_)
    · intro i r hi
      apply hr
      rw [refs, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]
      exact hi
    · intro i r hi
      rw [Nat.add_assoc]
      apply hr
      rw [refs, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact hi

variable (f : Hom F G) (t : Term F Γ a)

theorem refs_map : refs (t.map f) = (refs t).map (Ref.map f) := by
  induction t <;> simp [refs, Term.map, *]

private theorem domains_map : domains (t.map f) = domains t := by
  induction t <;> simp [domains, Term.map, *]

theorem layout_map : layout (t.map f) = layout t := by
  simp only [layout, makeLayout, domains_map, refs_map, List.map_map]
  rfl

private theorem emit_map (xs : List (Ty n)) (k start : Nat) :
    emit xs (fun i _ => i) k start (t.map f) = emit xs (fun i _ => i) k start t := by
  induction t generalizing k start <;> simp [emit, Term.map, refs_map, *]

theorem term_map : term (t.map f) = term t := by
  simp only [term, layout_map, emit_map]

theorem equation_layout_map (p q : Term F Γ a) :
    Equation.layout (p.map f) (q.map f) = Equation.layout p q := by
  simp only [Equation.layout, makeLayout, domains_map, refs_map, List.map_append, List.map_map]
  rfl

theorem equality_map (p q : Term F Γ a) :
    HOLLight.Tm.equal (ty (Equation.layout (p.map f) (q.map f)).types a)
      (Equation.left (p.map f) (q.map f)) (Equation.right (p.map f) (q.map f)) =
    HOLLight.Tm.equal (ty (Equation.layout p q).types a) (Equation.left p q) (Equation.right p q) := by
  simp only [Equation.left, Equation.right, equation_layout_map, emit_map, refs_map, List.length_map]

theorem assertion_ext {l l' : Layout n} {b : Binding F l} {b' : Binding F l'}
    {s : Seq l.sign} {s' : Seq l'.sign} (hl : l = l') (hb : b.refs = b'.refs)
    (hh : s.hyps = s'.hyps) (hc : s.concl = s'.concl) :
    family.atBinding b s = family.atBinding b' s' := by
  cases hl
  cases Binding.ext hb
  cases s; cases s'; cases hh; cases hc
  rfl

end Silmaril.Logic.Lem.ToHOL.Proofs
