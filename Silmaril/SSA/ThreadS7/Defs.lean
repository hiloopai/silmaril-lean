module

public import Silmaril.SSA.Krishnaswami.Conc.MetaCommExhale.Thms
public import Silmaril.SSA.Krishnaswami.Conc.MetaBetaLab.Thms
public import Silmaril.SSA.Krishnaswami.Std.Fml.Thms

/-! # One-sided typing in Neel Krishnaswami's threaded calculus

New Silmaril results for *ssa-v2* at `80df7eaef18731316a51ccf036a32b6eb662b033`.
See `NOTICES/KrishnaswamiSSA`. The port and its rules are unchanged.
-/

@[expose] public section
noncomputable section

namespace SSA.ThreadS7

open Nom SepAlg Ref SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig}

/-- A thread promising to return the handle of `w`. That second
thread has an empty postcondition. -/
def relay (w : Tm sig .pure Γ (.base .tid)) : FmlIn (thr 𝔸) Γ :=
  (BodyIn.emp.hdl w 0).fml 1

/-- A whole level-one lock protecting a whole level-zero lock. -/
def nestedLock (w : Tm sig .pure Γ (.base .lck)) : FmlIn (thr 𝔸) Γ :=
  (BodyIn.emp.lock 1 one_pos (le_refl 1) w 0).fml 1

/-- The caller initially owns just the first handle and its own level token. -/
def input (v w : Tm sig .pure Γ (.base .tid)) : CAssn (thr 𝔸) Γ :=
  (Ref.obsA (thr 𝔸) Γ ⊤ ∅).star (handle v (relay w))

/-- `Delay v s t` indexes the seven outer exchanges with left side
`detach v; s` and right side `t`. Fork moves the detach into the
parent continuation. The two allocating prefixes weaken its argument. -/
inductive Delay {l : sig.LTy} (v : Tm sig .pure Γ (.base .tid)) :
    CTm (thr 𝔸) Γ l .reg → CTm (thr 𝔸) Γ l .reg → Prop
  | fork P Q c r : Delay v (.fork P Q c r) (.fork P Q c (.detach v.wk r))
  | join w r : Delay v (.join w r) (.join w (.detach v r))
  | detach w r : Delay v (.detach w r) (.detach w (.detach v r))
  | newlock R r : Delay v (.newlock R r) (.newlock R (.detach v.wk r))
  | acquire w r : Delay v (.acquire w r) (.acquire w (.detach v r))
  | release w r : Delay v (.release w r) (.release w (.detach v r))
  | destroy w r : Delay v (.destroy w r) (.destroy w (.detach v r))

/-- Observe either of two values, then ignore the result. The pinned
functionality premise asks the values to agree even away from live inputs. -/
def agree {S : Sig} {W : Type} [NomSepAlg 𝔸 W] {I : Ref.Model 𝔸 S W} (T : ThrModel I)
    {Δ : Ctx S} {A : S.Ty} (u v : Tm S .pure Δ A) : CTm T Δ (.arr .unit) .reg :=
  .observe A ((Assn.eqTop u).or (Assn.eqTop v)) (.app .stoup .unit)

/-- Exit with two locations. The first must be fresh for both the
incoming environment and the second location. -/
def apartExit (Γ : Ctx sig) : LTyR (thr 𝔸).parts Γ (.arr (.prod (.base .loc) (.base .loc))) :=
  .arr _ ((Assn.fresh : CAssn (thr 𝔸) (.base .loc :: .base .loc :: Γ)).map
    (fun γ => ((γ.1, γ.2.2), γ.2.1)) (fun _ _ => rfl)) Fx.one

end SSA.ThreadS7
