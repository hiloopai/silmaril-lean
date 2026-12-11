module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Thms
public import Silmaril.Logic.Lem.Datatype.Operators.Transport

/-! # Well-founded dependence on tuples of curried arguments -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual
open Core

variable {D : TypeModel} {n k : Nat} {F : Fragment} {S : Signature n k}
  {u : Bodies F S} {M : Model F} {δ : TyEnv n}

/-- Change coordinates on the whole table, including every proposed
recursive function. The order can use all coordinates of a call. -/
def Solution.ofLocal {A : Type} {B : A → Type}
    (e : Table S δ Id ≃ ((x : A) → B x)) (r : WellFoundedRelation A) [DecidableRel r.rel]
    (pad : (x : A) → B x) (h : Local (e.conj (step u M δ)) r.rel) : Solution u M δ :=
  let v := run (e.conj (step u M δ)) r.rel r.wf pad
  have eq : v = e.conj (step u M δ) v := h.equation r.wf pad
  have iff (f) : step u M δ f = f ↔ e.conj (step u M δ) (e f) = e f := by
    simp only [Equiv.conj_apply, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq]
  ⟨e.symm v, fun f => by
    rw [iff, e.eq_symm_apply]
    exact ⟨fun hf => h.unique r.wf hf.symm eq, fun hf => by rw [hf]; exact eq.symm⟩⟩

/-- Split any further arrows off each member's codomain. A product
argument remains one argument. The residual result can be a function. -/
structure Arguments (S : Signature n k) where
  count : Fin k → Nat
  rest : (i : Fin k) → Fin (count i) → Ty n
  result : Fin k → Ty n
  split : ∀ i, S.cod i = Ty.arrows (rest i) (result i)

namespace Arguments
variable (a : Arguments S) (δ : TyEnv n)

abbrev Input := Σ p : Key S δ, Curried.Args δ (a.rest p.1)

abbrev Output (x : a.Input (D := D) δ) := Val δ (a.result x.1.1)

def table : Table S δ Id ≃ ((x : a.Input (D := D) δ) → a.Output δ x) :=
  (Equiv.piCongrRight fun p : Key S δ =>
    (Equiv.cast (congrArg (Val δ) (a.split p.1))).trans
      (Datatype.uncurried δ (a.rest p.1) (a.result p.1))).trans
    (Equiv.piCurry fun (p : Key S δ) (_ : Curried.Args δ (a.rest p.1)) => Val δ (a.result p.1)).symm

def solution (r : WellFoundedRelation (a.Input (D := D) δ)) [DecidableRel r.rel]
    (h : Local ((a.table (D := D) δ).conj (step u M δ)) r.rel) : Solution u M δ :=
  Solution.ofLocal (a.table (D := D) δ) r (fun x => ((a.result x.1.1).denote δ).point) h

end Arguments
end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual
