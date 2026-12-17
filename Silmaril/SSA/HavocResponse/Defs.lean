module

public import Silmaril.SSA.HavocResponse.Policy.Thms
public import Silmaril.SSA.Krishnaswami.Std.AxAgree.Defs

/-!
# An interpretation of the original concurrent equations

Neel Krishnaswami's *ssa-v2*, `notes/concurrent/equations.md` §4.8,
revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
See [the notice](../../../NOTICES/KrishnaswamiSSA). The selection and
translation below are new. The original semantics and rules are unchanged.
-/

@[expose] public section

namespace SSA.HavocResponse

open Ref SSA.Std
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig}

/-- Select using the heap predicate at the given environment. -/
noncomputable def selected (P : Assn (model 𝔸) Γ) : Assn (model 𝔸) Γ where
  sat γ := select (P.sat γ)
  smul_mem π γ _ hp := by
    rw [P.sat_smul]
    exact select_smul_mem π hp

/-- Restrict only unit-valued inhales. -/
noncomputable def refill (A : sig.Ty) (P : Assn (model 𝔸) Γ) : Assn (model 𝔸) Γ :=
  match A with
  | .unit => selected P
  | _ => P

/-- Interpret a term in the same concurrent language. All binders, actions,
lock and fork formulas, exhales and observations retain their arguments. -/
noncomputable def interpret : {Γ : Ctx sig} → {k : sig.LTy} → {B : sig.CTy} →
    CTm (thr 𝔸) Γ k B → CTm (thr 𝔸) Γ k B
  | _, _, _, .stoup => .stoup
  | _, _, _, .fst t => .fst (interpret t)
  | _, _, _, .snd t => .snd (interpret t)
  | _, _, _, .pair t u => .pair (interpret t) (interpret u)
  | _, _, _, .top => .top
  | _, _, _, .lam r => .lam (interpret r)
  | _, _, _, .fix t u => .fix (interpret t) (interpret u)
  | _, _, _, .app t v => .app (interpret t) v
  | _, _, _, .let_ v r => .let_ v (interpret r)
  | _, _, _, .op f v r => .op f v (interpret r)
  | _, _, _, .letpair v r => .letpair v (interpret r)
  | _, _, _, .case v r s => .case v (interpret r) (interpret s)
  | _, _, _, .abort v => .abort v
  | _, _, _, .slet t r => .slet (interpret t) (interpret r)
  | _, _, _, .inhale A P r => .inhale A (refill A P) (interpret r)
  | _, _, _, .exhale A P r => .exhale A P (interpret r)
  | _, _, _, .observe A P r => .observe A P (interpret r)
  | _, _, _, .new r => .new (interpret r)
  | _, _, _, .fork P Q c r => .fork P Q (interpret c) (interpret r)
  | _, _, _, .join a r => .join a (interpret r)
  | _, _, _, .detach a r => .detach a (interpret r)
  | _, _, _, .newlock R r => .newlock R (interpret r)
  | _, _, _, .acquire a r => .acquire a (interpret r)
  | _, _, _, .release a r => .release a (interpret r)
  | _, _, _, .destroy a r => .destroy a (interpret r)

/-- Assertion, stoup type, effects, mode and equation flag are fixed. -/
noncomputable def judgment : CJudg (thr 𝔸) (eff 𝔸) → CJudg (thr 𝔸) (eff 𝔸)
  | .reg μ L r P ε => .reg μ L (interpret r) P ε
  | .lab μ L t K => .lab μ L (interpret t) K
  | .eqReg b L r s P => .eqReg b L (interpret r) (interpret s) P
  | .eqLab b L t u K => .eqLab b L (interpret t) (interpret u) K

/-- A reset in the interpretation removes the original part and refills
according to the selected predicate. -/
noncomputable def reset {k : sig.LTy} (Q : Assn (model 𝔸) Γ) (r : CTm (thr 𝔸) Γ k .reg) :
    CTm (thr 𝔸) Γ k .reg :=
  .exhale .unit Q.wk (.inhale .unit (selected Q).wk.wk r.wk.wk)

end SSA.HavocResponse
