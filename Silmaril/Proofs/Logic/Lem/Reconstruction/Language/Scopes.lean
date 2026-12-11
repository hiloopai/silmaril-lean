module

public import Silmaril.Logic.Lem.Reconstruction.Language.Scope

public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Proofs
open Core Elaboration Expression

variable {g : Store} {ns : Namespace} {ps ls : List String} {X : Forms ps}
    {Γ : Ctx ps.length ls.length} {e : Surface.ExprNode} {a : Ty ps.length}

theorem judges (t : Tree g.lookup ns ps X ls Γ e a) (h : Scoped t) :
    Judges g ns ps X ls Γ e a := by
  induction t with
  | global r free res found =>
    exact .global r.args free res (by rw [← Store.registered, registered, found]; rfl) h
  | form op _ ih => exact .form op (fun i => ih i (h i))
  | var free loc => exact .var free loc
  | bool => exact .bool
  | paren _ ih => exact .paren (ih h)
  | block _ ih => exact .block (ih h)
  | typed ann _ ih => exact .typed ann (ih h)
  | binop _ ih => exact .binop (ih h)
  | cons _ ih => exact .cons (ih h)
  | app _ _ i j => exact .app (i h.1) (j h.2)
  | lam d dom _ ih => exact .lam h.1 d dom (ih h.2)
  | letIn rhs _ _ i j => exact .letIn h.1 rhs (i h.2.1) (j h.2.2)
  | ite _ _ _ i j k => exact .ite (i h.1) (j h.2.1) (k h.2.2)
  | pair _ _ i j => exact .pair (i h.1) (j h.2)
  | tuple _ _ i j => exact .tuple (i h.1) (j h.2)
  | nil => exact .nil
  | list _ _ i j => exact .list (i h.1) (j h.2)

theorem makeScoped (h : Judges g ns ps X ls Γ e a) :
    Nonempty {t : Tree g.lookup ns ps X ls Γ e a // Scoped t} := by
  induction h with
  | @global ls Γ p k s args free res known allowed =>
    let z : g.frag.Const s := ⟨k, known⟩
    exact ⟨.global ⟨s, z, args⟩ free res (Store.symbol z), allowed⟩
  | form op _ ih =>
    let cs := fun i => Classical.choice (ih i)
    exact ⟨.form op (fun i => (cs i).val), fun i => (cs i).property⟩
  | var free loc => exact ⟨.var free loc, trivial⟩
  | bool => exact ⟨.bool, trivial⟩
  | paren _ ih => obtain ⟨t, ht⟩ := ih; exact ⟨.paren t, ht⟩
  | block _ ih => obtain ⟨t, ht⟩ := ih; exact ⟨.block t, ht⟩
  | typed ann _ ih => obtain ⟨t, ht⟩ := ih; exact ⟨.typed ann t, ht⟩
  | binop _ ih => obtain ⟨t, ht⟩ := ih; exact ⟨.binop t, ht⟩
  | cons _ ih => obtain ⟨t, ht⟩ := ih; exact ⟨.cons t, ht⟩
  | lam free d dom _ ih => obtain ⟨t, ht⟩ := ih; exact ⟨.lam d dom t, free, ht⟩
  | app _ _ i j =>
    obtain ⟨t, ht⟩ := i; obtain ⟨u, hu⟩ := j; exact ⟨.app t u, ht, hu⟩
  | letIn free rhs _ _ i j =>
    obtain ⟨t, ht⟩ := i; obtain ⟨u, hu⟩ := j; exact ⟨.letIn rhs t u, free, ht, hu⟩
  | ite _ _ _ i j k =>
    obtain ⟨t, ht⟩ := i; obtain ⟨u, hu⟩ := j; obtain ⟨v, hv⟩ := k
    exact ⟨.ite t u v, ht, hu, hv⟩
  | pair _ _ i j =>
    obtain ⟨t, ht⟩ := i; obtain ⟨u, hu⟩ := j; exact ⟨.pair t u, ht, hu⟩
  | tuple _ _ i j =>
    obtain ⟨t, ht⟩ := i; obtain ⟨u, hu⟩ := j; exact ⟨.tuple t u, ht, hu⟩
  | nil => exact ⟨.nil, trivial⟩
  | list _ _ i j =>
    obtain ⟨t, ht⟩ := i; obtain ⟨u, hu⟩ := j; exact ⟨.list t u, ht, hu⟩

theorem nullary {x k n c ws ts} (free : x ∉ ls) (resolved : ns.constructorAt [x] = some k)
    (known : g.known k ⟨n, .named c ws ts⟩) : ¬ Variable g ns ls x := by
  rintro (localName | absent | ⟨j, _, _, _, found, _, _, scheme, _, eq⟩)
  · exact free localName
  · cases resolved.symm.trans absent
  · cases Option.some.inj (resolved.symm.trans found)
    rcases scheme with h | ⟨h, _⟩
    · cases Option.some.inj (known.symm.trans h)
      cases eq
    · cases known.symm.trans h

end Silmaril.Logic.Lem.Reconstruction.Language.Proofs
