module

public import Silmaril.SSA.LocalDivergence.Relay.Nominal.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Relay.Nominal

/-!
# Exact supports of relay formulas and messages

Each name in a constructor must be fixed individually to preserve the value.
This holds even when names coincide. The world satisfies the support law W1
of Neel Krishnaswami's pool calculus. See NOTICES/KrishnaswamiSSA for
attribution and source revision.
-/

public section
namespace SSA.LocalDivergence.Relay

open Nom SepAlg

section Action

variable (π : FinPerm ℤ)

@[scoped simp] theorem smul_nat (n : ℕ) : π • n = n := rfl

@[scoped simp] theorem smul_int (a : ℤ) : π • a = π a := rfl

@[simp] theorem smul_channel : π • Formula.channel = .channel := rfl

@[simp] theorem smul_done : π • Formula.done = .done := rfl

@[simp] theorem smul_credential (c : Credit) :
    π • Formula.credential c = .credential (π • c) := rfl

@[simp] theorem smul_sign (y x : ℤ) (n : ℕ) :
    π • Formula.sign y x n = .sign (π y) (π x) n := rfl

@[simp] theorem smul_send (wire y : ℤ) (c : Credit) (i : ℕ) :
    π • Formula.send wire y c i = .send (π wire) (π y) (π • c) i := rfl

@[simp] theorem smul_idle : π • Msg.idle = .idle := rfl

@[simp] theorem smul_hello (y : ℤ) : π • Msg.hello y = .hello (π y) := rfl

@[simp] theorem smul_key (x : ℤ) : π • Msg.key x = .key (π x) := rfl

@[simp] theorem smul_proof (ℓ y x : ℤ) (n : ℕ) :
    π • Msg.proof ℓ y x n = .proof (π ℓ) (π y) (π x) n := rfl

end Action

/-! ## Least support -/

@[scoped simp] theorem supp_nat (n : ℕ) : supp (𝔸 := ℤ) n = ∅ :=
  Finset.subset_empty.mp (supp_subset fun _ _ => rfl)

@[scoped simp] theorem supp_unit (u : Unit) : supp (𝔸 := ℤ) u = ∅ :=
  Finset.subset_empty.mp (supp_subset fun _ _ => rfl)

@[scoped simp] theorem supp_pick (x : ℤ) (n : ℕ) : supp (𝔸 := ℤ) (x, n) = {x} := by
  rw [supp_prod, supp_name, supp_nat, Finset.union_empty]

theorem supp_credit (c : Credit) : supp c = creditNames c :=
  Proofs.supp_of_fixes fun π => fixes_credit π c

@[scoped simp] theorem supp_credit_inl (k : ℕ) : supp (𝔸 := ℤ) (Sum.inl k : Credit) = ∅ :=
  supp_credit (.inl k)

@[scoped simp] theorem supp_credit_inr (x : ℤ) : supp (𝔸 := ℤ) (Sum.inr x : Credit) = {x} :=
  supp_credit (.inr x)

theorem Formula.supp_eq (f : Formula) : supp f = f.names :=
  Proofs.supp_of_fixes fun π => f.fixes π

@[simp] theorem supp_channel : supp (𝔸 := ℤ) Formula.channel = ∅ :=
  Formula.supp_eq .channel

@[simp] theorem supp_done : supp (𝔸 := ℤ) Formula.done = ∅ :=
  Formula.supp_eq .done

@[simp] theorem supp_credential (c : Credit) :
    supp (𝔸 := ℤ) (Formula.credential c) = supp c := by
  rw [Formula.supp_eq, supp_credit]
  rfl

@[simp] theorem supp_sign (y x : ℤ) (n : ℕ) :
    supp (𝔸 := ℤ) (Formula.sign y x n) = {y, x} :=
  Formula.supp_eq (.sign y x n)

@[simp] theorem supp_send (wire y : ℤ) (c : Credit) (i : ℕ) :
    supp (𝔸 := ℤ) (Formula.send wire y c i) = insert wire (insert y (supp c)) := by
  rw [Formula.supp_eq, supp_credit]
  rfl

theorem Msg.supp_eq (m : Msg) : supp m = m.names :=
  Proofs.supp_of_fixes fun π => m.fixes π

@[simp] theorem supp_idle : supp (𝔸 := ℤ) Msg.idle = ∅ :=
  Msg.supp_eq .idle

@[simp] theorem supp_hello (y : ℤ) : supp (𝔸 := ℤ) (Msg.hello y) = {y} :=
  Msg.supp_eq (.hello y)

@[simp] theorem supp_key (x : ℤ) : supp (𝔸 := ℤ) (Msg.key x) = {x} :=
  Msg.supp_eq (.key x)

@[simp] theorem supp_proof (ℓ y x : ℤ) (n : ℕ) :
    supp (𝔸 := ℤ) (Msg.proof ℓ y x n) = {ℓ, y, x} :=
  Msg.supp_eq (.proof ℓ y x n)

/-! ## Exclusive register -/

@[simp] theorem supp_register (m : Msg) :
    supp (𝔸 := ℤ) (some (Excl.mk m)) = supp m := by
  rw [supp_some, Excl.supp_mk]

@[simp] theorem join_register {m : Excl Msg} {g w : World} :
    Join (some m) g w ↔ g = none ∧ w = some m :=
  Proofs.join_register

theorem w1 : NomSepAlg.W1 ℤ World :=
  Proofs.w1

end SSA.LocalDivergence.Relay
