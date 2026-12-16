module

public import Silmaril.SSA.Krishnaswami.Model.RAState.View.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Model.RAState.Hist

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/RAState.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA.RA

open Nom SepAlg

namespace Hist

variable {𝔸 𝕍 : Type}

theorem ext_msg {H H' : Hist 𝔸 𝕍} (e : H.msg = H'.msg) : H = H' :=
  proof_ext_msg e

theorem add_msg (H : Hist 𝔸 𝕍) (t : ℕ) (m : Msg 𝔸 𝕍) (t' : ℕ) :
    (H.add t m).msg t' = if t' = t then some m else H.msg t' :=
  proof_add_msg H t m t'

@[simp] theorem add_msg_self (H : Hist 𝔸 𝕍) (t : ℕ) (m : Msg 𝔸 𝕍) : (H.add t m).msg t = some m :=
  proof_add_msg_self H t m

theorem add_msg_ne (H : Hist 𝔸 𝕍) {t t' : ℕ} (m : Msg 𝔸 𝕍) (h : t' ≠ t) :
    (H.add t m).msg t' = H.msg t' := ifn h

/-- A history has a free timestamp after any given one. -/
theorem exists_fresh (H : Hist 𝔸 𝕍) (n : ℕ) : ∃ t, n < t ∧ H.msg t = none :=
  proof_exists_fresh H n

theorem Last.unique {H : Hist 𝔸 𝕍} {T T' : ℕ} (h : H.Last T) (h' : H.Last T') : T = T' :=
  Nat.le_antisymm (h'.2 T h.1) (h.2 T' h'.1)

/-- A history with a message has a last message. -/
theorem exists_last (H : Hist 𝔸 𝕍) {t : ℕ} (ht : H.msg t ≠ none) : ∃ T, t ≤ T ∧ H.Last T :=
  proof_exists_last H ht

variable [DecidableEq 𝔸] [Nominal 𝔸 𝕍]

omit [DecidableEq 𝔸] in
@[simp] theorem smul_msg (π : FinPerm 𝔸) (H : Hist 𝔸 𝕍) (t : ℕ) : (π • H).msg t = π • H.msg t :=
  proof_smul_msg π H t

instance : Nominal 𝔸 (Hist 𝔸 𝕍) where
  one_smul H := ext_msg (funext fun t => one_smul _ _)
  mul_smul π σ H := ext_msg (funext fun t => mul_smul _ _ _)
  exists_supports := by exact proof_exists_supports

omit [DecidableEq 𝔸] in
theorem smul_empty (π : FinPerm 𝔸) : π • (empty : Hist 𝔸 𝕍) = empty := rfl

omit [DecidableEq 𝔸] in
theorem smul_add (π : FinPerm 𝔸) (H : Hist 𝔸 𝕍) (t : ℕ) (m : Msg 𝔸 𝕍) :
    π • H.add t m = (π • H).add t (π • m) :=
  proof_smul_add π H t m

omit [DecidableEq 𝔸] in
/-- A permutation that fixes a history fixes each of its messages. -/
theorem smul_msg_fix {π : FinPerm 𝔸} {H : Hist 𝔸 𝕍} (h : π • H = H) {t : ℕ} {m : Msg 𝔸 𝕍}
    (e : H.msg t = some m) : π • m = m := by
  have h1 : π • H.msg t = H.msg t := by rw [← smul_msg, h]
  rw [e] at h1
  exact Option.some.inj h1

end Hist

namespace Cell

variable {𝔸 𝕍 : Type} [DecidableEq 𝔸] [Nominal 𝔸 𝕍]

omit [DecidableEq 𝔸] in
@[simp] theorem smul_hist (π : FinPerm 𝔸) (H : Hist 𝔸 𝕍) :
    π • (Cell.hist H : Cell 𝔸 𝕍) = Cell.hist (π • H) :=
  proof_smul_hist π H

omit [DecidableEq 𝔸] in
@[simp] theorem smul_view (π : FinPerm 𝔸) (V : View 𝔸) :
    π • (Cell.view V : Cell 𝔸 𝕍) = Cell.view (π • V) :=
  proof_smul_view π V

omit [DecidableEq 𝔸] in
theorem hist_fix {π : FinPerm 𝔸} {H : Hist 𝔸 𝕍} (h : π • (Cell.hist H : Cell 𝔸 𝕍) = Cell.hist H) :
    π • H = H := Cell.hist.inj h

omit [DecidableEq 𝔸] in
theorem view_fix {π : FinPerm 𝔸} {V : View 𝔸}
    (h : π • (Cell.view V : Cell 𝔸 𝕍) = Cell.view V) : π • V = V := Cell.view.inj h

instance : Nominal 𝔸 (Cell 𝔸 𝕍) where
  one_smul c := by
    cases c with
    | hist H => exact congrArg Cell.hist (one_smul _ H)
    | view V => exact congrArg Cell.view (one_smul _ V)
  mul_smul π σ c := by
    cases c with
    | hist H => exact congrArg Cell.hist (mul_smul π σ H)
    | view V => exact congrArg Cell.view (mul_smul π σ V)
  exists_supports
    | .hist H => (Nominal.exists_supports (𝔸 := 𝔸) H).imp fun _ hs π hπ => congrArg Cell.hist (hs π hπ)
    | .view V => (Nominal.exists_supports (𝔸 := 𝔸) V).imp fun _ hs π hπ => congrArg Cell.view (hs π hπ)

end Cell

end SSA.RA
