module

public import Silmaril.SSA.IndexedLambdaSSA.Semantics.Defs
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Evaluation
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Dispatch

/-! # Exact finite results for each indexed constructor -/

public section

namespace Silmaril.SSA.IndexedLambdaSSA

open Silmaril.Isotope

universe u v w x

variable {p : Profile} {Φ : Type u} {α : Type v} {σ : Type w} {ν : Type x} {k n : Nat}

@[simp] theorem selects_pack (i : Fin k) (xs : Fin k → Value α) (v : Value α) :
    Selects i (pack xs) v ↔ xs i = v :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.selects_pack i xs v

@[simp] theorem variant_injective (i j : Fin k) (a b : Value α) :
    variant i a = variant j b ↔ i = j ∧ a = b :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.variant_injective i j a b

variable {s t : σ} {v : Value α} {instr : Φ → Value α → σ → Value α → σ → Prop}
  (f : Spelling p k)

section Expr

variable {env : LambdaSSA.Semantics.Env α}

theorem Expr.eval_tuple (args : Fin k → Expr p Φ) :
    Expr.Eval instr env (.tuple f args) s v t ↔
      ∃ xs, Sequence (fun i => Expr.Eval instr env (args i)) s xs t ∧ v = pack xs :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.tupleExpr f args

theorem Expr.eval_inj (i : Fin k) (a : Expr p Φ) :
    Expr.Eval instr env (.inj f i a) s v t ↔
      ∃ x, Expr.Eval instr env a s x t ∧ v = variant i x :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.injExpr f i a

theorem Expr.eval_get (i : Fin k) (a : Expr p Φ) :
    Expr.Eval instr env (.get f i a) s v t ↔
      ∃ x, Expr.Eval instr env a s x t ∧ Selects i x v :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.getExpr f i a

end Expr

section Iter

variable {free : ν → Value α} {bound : Fin n → Value α}

theorem Iter.eval_tuple (args : Fin k → Iter p ν Φ n) :
    Iter.Eval instr free bound (.tuple f args) s v t ↔
      ∃ xs, Sequence (fun i => Iter.Eval instr free bound (args i)) s xs t ∧ v = pack xs :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.tupleIter f args

theorem Iter.eval_inj (i : Fin k) (a : Iter p ν Φ n) :
    Iter.Eval instr free bound (.inj f i a) s v t ↔
      ∃ x, Iter.Eval instr free bound a s x t ∧ v = variant i x :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.injIter f i a

theorem Iter.eval_get (i : Fin k) (a : Iter p ν Φ n) :
    Iter.Eval instr free bound (.get f i a) s v t ↔
      ∃ x, Iter.Eval instr free bound a s x t ∧ Selects i x v :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.getIter f i a

end Iter

section Expr

open LambdaSSA.Semantics (extend)

variable {env : LambdaSSA.Semantics.Env α}

theorem Expr.eval_match (a : Expr p Φ) (b : Fin k → Expr p Φ) :
    Expr.Eval instr env (.matchSum f a b) s v t ↔
      ∃ (i : Fin k) (x : Value α) (m : σ),
        Expr.Eval instr env a s (variant i x) m ∧
        Expr.Eval instr (extend env x) (b i) m v t :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.matchExpr f a b

end Expr

section Iter

open LetIter.Semantics (extend)

variable {free : ν → Value α} {bound : Fin n → Value α}

theorem Iter.eval_match (a : Iter p ν Φ n) (b : Fin k → Iter p ν Φ (n + 1)) :
    Iter.Eval instr free bound (.matchSum f a b) s v t ↔
      ∃ (i : Fin k) (x : Value α) (m : σ),
        Iter.Eval instr free bound a s (variant i x) m ∧
        Iter.Eval instr free (extend bound x) (b i) m v t :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.matchIter f a b

end Iter

section Region

open LambdaSSA.Semantics (extend)

variable {env : LambdaSSA.Semantics.Env α} {l : Nat}

theorem Region.eval_match (a : Expr p Φ) (b : Fin k → Region p Φ) :
    Region.Eval instr env (.matchSum f a b) s l v t ↔
      ∃ (i : Fin k) (x : Value α) (m : σ),
        Expr.Eval instr env a s (variant i x) m ∧
        Region.Eval instr (extend env x) (b i) m l v t :=
  Silmaril.Proofs.SSA.IndexedLambdaSSA.matchRegion f a b

end Region


section Expr

variable {env : LambdaSSA.Semantics.Env α}

/-- A projection keeps the effects of every field, including the unselected ones. -/
theorem Expr.eval_get_tuple (i : Fin k) (args : Fin k → Expr p Φ) :
    Expr.Eval instr env (.get f i (.tuple f args)) s v t ↔
      ∃ xs, Sequence (fun j => Expr.Eval instr env (args j)) s xs t ∧ xs i = v := by
  simp [Expr.eval_get, Expr.eval_tuple]

theorem Expr.eval_match_inj (i : Fin k) (a : Expr p Φ) (b : Fin k → Expr p Φ) :
    Expr.Eval instr env (.matchSum f (.inj f i a) b) s v t ↔
      ∃ x m, Expr.Eval instr env a s x m ∧
        Expr.Eval instr (LambdaSSA.Semantics.extend env x) (b i) m v t := by
  simp [Expr.eval_match, Expr.eval_inj, and_assoc]

end Expr

section Iter

variable {free : ν → Value α} {bound : Fin n → Value α}

/-- A projection keeps the effects of every field, including the unselected ones. -/
theorem Iter.eval_get_tuple (i : Fin k) (args : Fin k → Iter p ν Φ n) :
    Iter.Eval instr free bound (.get f i (.tuple f args)) s v t ↔
      ∃ xs, Sequence (fun j => Iter.Eval instr free bound (args j)) s xs t ∧ xs i = v := by
  simp [Iter.eval_get, Iter.eval_tuple]

theorem Iter.eval_match_inj (i : Fin k) (a : Iter p ν Φ n) (b : Fin k → Iter p ν Φ (n + 1)) :
    Iter.Eval instr free bound (.matchSum f (.inj f i a) b) s v t ↔
      ∃ x m, Iter.Eval instr free bound a s x m ∧
        Iter.Eval instr free (LetIter.Semantics.extend bound x) (b i) m v t := by
  simp [Iter.eval_match, Iter.eval_inj, and_assoc]

end Iter

section Region

variable {env : LambdaSSA.Semantics.Env α} {l : Nat}

theorem Region.eval_match_inj (i : Fin k) (a : Expr p Φ) (b : Fin k → Region p Φ) :
    Region.Eval instr env (.matchSum f (.inj f i a) b) s l v t ↔
      ∃ x m, Expr.Eval instr env a s x m ∧
        Region.Eval instr (LambdaSSA.Semantics.extend env x) (b i) m l v t := by
  simp [Region.eval_match, Expr.eval_inj, and_assoc]

end Region

end Silmaril.SSA.IndexedLambdaSSA
