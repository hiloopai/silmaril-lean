module

public import Silmaril.SSA.HavocResponse.Defs
public import Silmaril.SSA.Krishnaswami.Std.MetaAx.Thms

/-! # Substitution and locality under the refill interpretation -/

public section

namespace SSA.HavocResponse.Proofs

open Nom Ref SepAlg SSA.Std
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸

variable {Δ : Ctx sig} {k k' : sig.LTy} {B : sig.CTy}

theorem refill_subst (A : sig.Ty) (P : Assn I Γ) (σ : Subst Γ Δ) :
    refill A (P.substS σ) = (refill A P).substS σ := by
  cases A <;> rfl

theorem refill_ren (A : sig.Ty) (P : Assn I Γ) (ρ : Ren Γ Δ) :
    refill A (P.ren ρ) = (refill A P).ren ρ := by
  cases A <;> rfl

theorem interpret_subst (t : CTm T Γ k B) (σ : Subst Γ Δ) :
    interpret (t.subst σ) = (interpret t).subst σ := by
  induction t generalizing Δ <;> simp only [CTm.subst, interpret, refill_subst, *]

theorem interpret_ren (t : CTm T Γ k B) (ρ : Ren Γ Δ) :
    interpret (t.ren ρ) = (interpret t).ren ρ := by
  rw [← CTm.subst_ofRen, interpret_subst, CTm.subst_ofRen]

theorem interpret_wk (t : CTm T Γ k B) (A : sig.Ty) :
    interpret (t.wk (A := A)) = (interpret t).wk :=
  interpret_ren t Ren.wk

theorem interpret_ssubst (t : CTm T Γ k B) (u : CTm T Γ k' (.lab k)) :
    interpret (t.ssubst u) = (interpret t).ssubst (interpret u) := by
  induction t generalizing k' <;> simp only [CTm.ssubst, interpret, interpret_wk, *]

theorem local_iff (t : CTm T Γ k B) : (interpret t).Local ↔ t.Local := by
  induction t <;> simp only [interpret, CTm.Local, *]

theorem interpret_havoc (Q : Assn I Γ) (r : CTm T Γ k .reg) :
    interpret (CTm.havoc Q r) = reset Q (interpret r) := by
  simp only [CTm.havoc, interpret, interpret_wk, reset, refill]
  rfl

end SSA.HavocResponse.Proofs
