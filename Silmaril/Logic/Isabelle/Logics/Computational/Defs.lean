module

public import Silmaril.Logic.Isabelle.Logics.FOL.Thms
public import Mathlib.Data.Set.Countable

/-! # Adding computational laws to Isabelle/FOL -/

@[expose] public section
namespace Silmaril.Logic.Isabelle.Logics.Computational

open Consequence

/-- The local hypotheses of a FOL sequent are unchanged by extension. -/
abbrev Rules := List FOL.Seq → FOL.Seq → Prop

inductive Step (E : Rules) : Option FOL.Rule → List FOL.Seq → FOL.Seq → Prop where
  | fol {r ps j} : FOL.Step r ps j → Step E (some r) ps j
  | extra {ps j} : E ps j → Step E none ps j

def extend (E : Rules) : DerivationSystem FOL.Seq := ⟨Option FOL.Rule, Step E⟩

def inclusion (E : Rules) : FOL.system.Hom (extend E) :=
  ⟨id, some, fun _ ps _ h => by rw [List.map_id]; exact Step.fol h⟩

def seq {k} (P : FOL.Formula k) : FOL.Seq := ⟨k, [], P⟩

variable {E : Rules} {Γ ps : List FOL.Seq} {j : FOL.Seq}

theorem infer {r} (s : Step E r ps j) (h : ∀ p ∈ ps, (extend E).derives Γ p) :
    (extend E).derives Γ j := by
  obtain ⟨ts, hv, rfl⟩ := DerivationSystem.exists_trees h
  exact ⟨_, .infer s hv, rfl⟩

theorem fact (s : E [] j) : (extend E).derives Γ j := infer (.extra s) (by simp)

theorem mp {k} {P Q : FOL.Formula k} (h : (extend E).derives Γ (seq (.imp P Q)))
    (a : (extend E).derives Γ (seq P)) : (extend E).derives Γ (seq Q) :=
  infer (.fol (.mp (P := P))) (by simpa [seq] using And.intro h a)

/-- Symbol tables are independent of the ground encoding of entire sequents. -/
noncomputable def number (S : Type) [Countable S] : S ↪ ℕ :=
  ⟨(Countable.exists_injective_nat S).choose, (Countable.exists_injective_nat S).choose_spec⟩

/-- Interpret a countable signature inside the shared FOL signature. Unused arguments
are filled with the chosen default, so nullary, unary and binary symbols share a table. -/
structure Algebra (S : Type) where
  U : Type
  default : U
  op : S → U → U → U
  rel : S → U → U → Prop

variable {S : Type} [Countable S] [Nonempty S]

noncomputable section

def Algebra.model (A : Algebra S) : FOL.Model where
  carrier := A.U
  nonempty := ⟨A.default⟩
  op {n} r xs := A.op (Function.invFun (number S) r)
    (if h : 0 < n then xs ⟨0, h⟩ else A.default) (if h : 1 < n then xs ⟨1, h⟩ else A.default)
  rel {n} r xs := A.rel (Function.invFun (number S) r)
    (if h : 0 < n then xs ⟨0, h⟩ else A.default) (if h : 1 < n then xs ⟨1, h⟩ else A.default)

variable {k : ℕ}

def con (s : S) : FOL.Term k := .app (number S s) Fin.elim0
def unary (s : S) (t : FOL.Term k) : FOL.Term k := .app (number S s) (fun _ : Fin 1 => t)
def binary (s : S) (t u : FOL.Term k) : FOL.Term k := .app (number S s) (fun i : Fin 2 => if i.val = 0 then t else u)
def prop (s : S) : FOL.Formula k := .rel (number S s) Fin.elim0
def pred (s : S) (t : FOL.Term k) : FOL.Formula k := .rel (number S s) (fun _ : Fin 1 => t)
def rel (s : S) (t u : FOL.Term k) : FOL.Formula k := .rel (number S s) (fun i : Fin 2 => if i.val = 0 then t else u)

variable (A : Algebra S) (η : Fin k → A.model.carrier) (s : S) (t u : FOL.Term k)

theorem eval_con : FOL.eval A.model η (con s) = A.op s A.default A.default :=
  congrArg (fun i => A.op i _ _) (Function.leftInverse_invFun (number S).injective s)

theorem eval_unary : FOL.eval A.model η (unary s t) = A.op s (FOL.eval A.model η t) A.default :=
  congrArg (fun i => A.op i _ _) (Function.leftInverse_invFun (number S).injective s)

theorem eval_binary : FOL.eval A.model η (binary s t u) =
    A.op s (FOL.eval A.model η t) (FOL.eval A.model η u) :=
  congrArg (fun i => A.op i _ _) (Function.leftInverse_invFun (number S).injective s)

theorem holds_prop : FOL.holds A.model η (prop s) ↔ A.rel s A.default A.default :=
  iff_of_eq (congrArg (fun i => A.rel i _ _) (Function.leftInverse_invFun (number S).injective s))

theorem holds_pred : FOL.holds A.model η (pred s t) ↔ A.rel s (FOL.eval A.model η t) A.default :=
  iff_of_eq (congrArg (fun i => A.rel i _ _) (Function.leftInverse_invFun (number S).injective s))

theorem holds_rel : FOL.holds A.model η (rel s t u) ↔
    A.rel s (FOL.eval A.model η t) (FOL.eval A.model η u) :=
  iff_of_eq (congrArg (fun i => A.rel i _ _) (Function.leftInverse_invFun (number S).injective s))

end
end Silmaril.Logic.Isabelle.Logics.Computational
