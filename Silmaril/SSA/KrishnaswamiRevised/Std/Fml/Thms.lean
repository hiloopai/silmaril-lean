module

public import Silmaril.SSA.Krishnaswami.Std.Fml.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Std.Eff.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Std.Assn.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Fml.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig}

/-- The meaning of `lock_q(ℓ, (R, n))` is the assertion `lock_q(ℓ, R)` of the calculus: every
formula of the model is precise. -/
theorem fml_lock_assnRev (R : BodyIn 𝔸 Γ) (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1)
    (ℓ : Tm sig .pure Γ (.base .lck)) (n m : ℕ) :
    ((R.lock q hq hq' ℓ n).fml m).assn = lockARev q hq hq' ℓ (R.fml n) :=
  Assn.ext fun _ => Set.ext fun _ =>
    ⟨fun ⟨h1, h2⟩ => ⟨h1, h2, thr_precise _⟩, fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩⟩

end

end Std

end SSA
