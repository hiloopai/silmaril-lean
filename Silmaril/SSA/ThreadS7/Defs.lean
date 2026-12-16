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

/-- The caller initially owns just the first handle and its own level token. -/
def input (v w : Tm sig .pure Γ (.base .tid)) : CAssn (thr 𝔸) Γ :=
  (Ref.obsA (thr 𝔸) Γ ⊤ ∅).star (handle v (relay w))

end SSA.ThreadS7
