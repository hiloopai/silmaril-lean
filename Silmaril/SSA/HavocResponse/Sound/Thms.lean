module

public import Silmaril.SSA.HavocResponse.Defs
public import Silmaril.SSA.OuterSoundness.Sound
import Silmaril.Proofs.SSA.HavocResponse.Sound

/-!
# A necessary condition for derivability in the original concurrent calculus

New results for [Neel Krishnaswami's SSA](../../../../NOTICES/KrishnaswamiSSA).
Every derivation remains valid after interpreting unit inhales. In particular,
a pool observation that distinguishes the interpreted terms precludes a source
equation, even when the original terms agree in the standard semantics.
-/

public section

namespace SSA.HavocResponse

open Ref SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {k : sig.LTy}
  {L : LTyR (thr 𝔸).parts Γ k} {P : CAssn (thr 𝔸) Γ} {s t : CTm (thr 𝔸) Γ k .reg}

/-- The interpretation removes the original part before restricting the refill. -/
theorem interpret_havoc (Q : Assn (model 𝔸) Γ) (r : CTm (thr 𝔸) Γ k .reg) :
    interpret (CTm.havoc Q r) = reset Q (interpret r) :=
  Proofs.interpret_havoc Q r

/-- The complete primitive table is closed under the interpretation. -/
theorem table (h : ax 𝔸 L s t P) : ax 𝔸 L (interpret s) (interpret t) P :=
  Proofs.table h

/-- All partial and total typings and both flags of both equation judgments. -/
theorem sound {j : CJudg (thr 𝔸) (eff 𝔸)} (h : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) j) :
    (judgment j).Sem (fun _ => poolEq 𝔸) (effSem 𝔸) :=
  Proofs.sound h

/-- Original region equations entail open-pool equality after selection. -/
theorem region {b : Bool} (h : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.eqReg b L s t P)) :
    CValidReg L (interpret s) P ∧ CValidReg L (interpret t) P ∧
      PoolEqAt (interpret s) (interpret t) P :=
  (ceqReg_pool_iff equivariant noInvent Heap.w1 localAct).mp (sound h)

end SSA.HavocResponse
