module

public import Silmaril.Proofs.SSA.BaseInsertion.Signature.Expansion

/-! # Reading the expanded syntax on the original signature -/

@[expose] public section
noncomputable section

namespace SSA.BaseInsertion.Signature.Proofs

open Nom Ref

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}

def lowerVar : {Γ : Ctx sig} → {A : sig.Ty} → Var (S := sig) Γ A → Var (S := Std.sig) Γ A
  | _, _, .z => .z
  | _, _, .s x => .s (lowerVar x)

def lowerV : {ε : Eff} → {Γ : Ctx sig} → {A : sig.Ty} → Tm sig ε Γ A → Tm Std.sig ε Γ A
  | _, _, _, .var x => .var (lowerVar x)
  | _, _, _, .pop p v => Tm.pop (S := Std.sig) p (lowerV v)
  | _, _, _, .let_ v w => .let_ (lowerV v) (lowerV w)
  | _, _, _, .unit => .unit
  | _, _, _, .pair v w => .pair (lowerV v) (lowerV w)
  | _, _, _, .letpair v w => .letpair (lowerV v) (lowerV w)
  | _, _, _, .inl v => .inl (lowerV v)
  | _, _, _, .inr v => .inr (lowerV v)
  | _, _, _, .case v w u => .case (lowerV v) (lowerV w) (lowerV u)
  | _, _, _, .abort v => .abort (lowerV v)
  | _, _, _, .eop f v => Tm.eop (S := Std.sig) f.impl (lowerV v)
  | _, _, _, .iter v r => .iter (lowerV v) (lowerV r)

private theorem var_lower (x : Var (S := sig) Γ A) (γ : (model N).env Γ) :
    (Std.model N).var (lowerVar x) γ = (model N).var x γ := by
  induction x <;> simp_all only [lowerVar, Model.var]

theorem val_lower (v : Tm sig .pure Γ A) (γ : (model N).env Γ) :
    (Std.model N).val (lowerV v) γ = (model N).val v γ := by
  induction Γ, A, v using Tm.up.induct <;> simp_all only [lowerV, Model.val, var_lower]
  split <;> rfl

abbrev lowerA (P : Assn (model N) Γ) : Assn (Std.model N) Γ := ⟨P.sat, P.smul_mem⟩

def lowerL : {l : sig.LTy} → LTyR (model N) Γ l → LTyR (Std.model N) Γ l
  | _, .arr A P φ => LTyR.arr (I := Std.model N) A (lowerA P) φ
  | _, .prod L M => .prod (lowerL L) (lowerL M)
  | _, .top => .top

theorem lower_post {l : sig.LTy} (L : LTyR (model N) Γ l) (γ : (model N).env Γ) :
    (lowerL L).post γ = L.post γ := by
  have h (x : (model N).lab l) : (lowerL L).at γ x = L.at γ x := by
    induction L with
    | arr => rfl
    | prod _ _ ih ih' => cases x <;> first | apply ih | apply ih'
    | top => exact x.elim
  ext ⟨x, w⟩
  exact Set.ext_iff.mp (h x) w

def lower : {Γ : Ctx sig} → {l : sig.LTy} → {X : sig.CTy} → RTm (model N) Γ l X → RTm (Std.model N) Γ l X
  | _, _, _, .stoup => .stoup
  | _, _, _, .fst t => .fst (lower t)
  | _, _, _, .snd t => .snd (lower t)
  | _, _, _, .pair t u => .pair (lower t) (lower u)
  | _, _, _, .top => .top
  | _, _, _, .lam r => .lam (lower r)
  | _, _, _, .fix s t => .fix (lower s) (lower t)
  | _, _, _, .app t v => .app (lower t) (lowerV v)
  | _, _, _, .let_ v r => .let_ (lowerV v) (lower r)
  | _, _, _, .op f v r => .op f.impl (lowerV v) (lower r)
  | _, _, _, .letpair v r => .letpair (lowerV v) (lower r)
  | _, _, _, .case v r s => .case (lowerV v) (lower r) (lower s)
  | _, _, _, .abort v => .abort (lowerV v)
  | _, _, _, .slet t u => .slet (lower t) (lower u)
  | _, _, _, .inhale A P r => .inhale A (lowerA P) (lower r)
  | _, _, _, .exhale A P r => .exhale A (lowerA P) (lower r)
  | _, _, _, .observe A P r => .observe A (lowerA P) (lower r)
  | _, _, _, .new r => .new (lower r)
  | _, _, _, .par r s t => .par (lower r) (lower s) (lower t)

end SSA.BaseInsertion.Signature.Proofs
