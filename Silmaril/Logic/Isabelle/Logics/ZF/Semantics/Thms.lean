module

public import Silmaril.Logic.Isabelle.Logics.ZF.Expansion.Thms
import Silmaril.Proofs.Logic.Isabelle.Logics.ZF.Semantics.Basic

/-! # Truth of replacement, pairing, successor, and all ZF_Base rules -/

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.ZF

open FOL (Term Formula eval holds)
variable {M : Type*} [Membership M M] (A : Algebra M) {k l : ℕ} (η : Fin k → M)

theorem subst_mem (a b : Term k) (σ : Fin k → Term l) :
    (mem a b).subst σ = mem (a.subst σ) (b.subst σ) :=
  Proofs.Logic.Isabelle.Logics.ZF.Semantics.subst_mem a b σ

theorem holds_mem (a b : Term k) :
    holds (model A) η (mem a b) ↔ eval (model A) η a ∈ eval (model A) η b :=
  Proofs.Logic.Isabelle.Logics.ZF.Semantics.holds_mem A η a b

theorem holds_atPair (P : Formula (l + 2)) (σ : Fin l → Term k) (a b : Term k) :
    holds (model A) η (atPair P σ a b) ↔ holds (model A)
      (Fin.cons (eval (model A) η b) (Fin.cons (eval (model A) η a)
        (fun i => eval (model A) η (σ i)))) P :=
  Proofs.Logic.Isabelle.Logics.ZF.Semantics.holds_atPair A η P σ a b

theorem holds_uniquePart (P : Formula (k + 2)) (x y : M) :
    holds (model A) (Fin.cons y (Fin.cons x η)) (uniquePart P) ↔
    holds (model A) (Fin.cons y (Fin.cons x η)) P ∧
      ∀ z, holds (model A) (Fin.cons z (Fin.cons x η)) P → z = y :=
  Proofs.Logic.Isabelle.Logics.ZF.Semantics.holds_uniquePart A η P x y

theorem holds_functional (a : Term k) (P : Formula (l + 2)) (σ : Fin l → Term k) :
    holds (model A) η (functional a P σ) ↔
      ∀ x ∈ eval (model A) η a, ∀ y z,
        holds (model A) (Fin.cons y (Fin.cons x (fun i => eval (model A) η (σ i)))) P →
        holds (model A) (Fin.cons z (Fin.cons x (fun i => eval (model A) η (σ i)))) P → y = z :=
  Proofs.Logic.Isabelle.Logics.ZF.Semantics.holds_functional A η a P σ

theorem holds_replacement (a b : Term k) (P : Formula (l + 2)) (σ : Fin l → Term k)
    (h : holds (model A) η (functional a P σ)) :
    holds (model A) η (replacement a b P σ) :=
  Proofs.Logic.Isabelle.Logics.ZF.Semantics.holds_replacement A η a b P σ h

theorem mem_upair (a b : Term k) (y : M) :
    y ∈ eval (model A) η (upair a b) ↔ y = eval (model A) η a ∨ y = eval (model A) η b :=
  Proofs.Logic.Isabelle.Logics.ZF.Semantics.mem_upair A η a b y

theorem mem_succ (a : Term k) (y : M) :
    y ∈ eval (model A) η (succ a) ↔ y ∈ eval (model A) η a ∨ y = eval (model A) η a :=
  Proofs.Logic.Isabelle.Logics.ZF.Semantics.mem_succ A η a y

theorem locallySound : system.LocallySound (fun B : Algebra M => FOL.Seq.ValidIn (model B)) :=
  Proofs.Logic.Isabelle.Logics.ZF.Semantics.locallySound

end Silmaril.Logic.Isabelle.Logics.ZF
