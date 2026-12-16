module

public import Silmaril.SSA.BlockSyntax.Concurrent
public import Silmaril.SSA.BlockSyntax.CSL
public import Silmaril.SSA.Krishnaswami.Conc.ThreadTot.Thms

/-! # Open CSL rules for the yield and join builders -/

public section

namespace Silmaril.SSA.BlockSyntax.Concurrent

open _root_.SSA SSA.Nom SSA.Ref
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {R : S.Ty}

/-- Yield preserves the owned part and records the identity of the returned value. -/
theorem yield_valid (x : Var Γ R) (P : CAssn T Γ) (φ : Fx) :
    CValidRegT (csl_return%[φ] { returns .var x; owns P }) ((backend T).yield x) P :=
  (CValidRegT.app (CValidLabT.stoup _) (.var x)).conseq fun _ _ hp => ⟨rfl, hp⟩

variable (hw : NomSepAlg.W1 𝔸 W) (worker : Var Γ (.base T.tid)) (x : Var Γ R)
  (Q : FmlIn T Γ) (F : CAssn T Γ) (φ : Fx)

include hw

/-- Open safety consumes the worker's handle and recovers its promised resource. -/
theorem join_yield :
    CValidReg (csl_return%[φ] { returns .var x; owns Q.assn, F })
      (join worker ((backend T).yield x)) csl%{handle (.var worker) Q, F} :=
  CValidReg.join hw (yield_valid x csl%{Q.assn, F} φ).forget

/-- Open total validity also needs an obligation token and the worker level
strictly below the thread's level and every level in its lockset. -/
theorem join_yield_total {m : WithTop ℕ} {O : Finset ℕ} (hb : Below Q.lv m O) :
    CValidRegT (csl_return%[φ] { returns .var x; owns obsA T Γ m O, Q.assn, F })
      (join worker ((backend T).yield x)) csl%{obsA T Γ m O, handle (.var worker) Q, F} :=
  CValidRegT.join hw hb (yield_valid x csl%{obsA T Γ m O, Q.assn, F} φ)

end Silmaril.SSA.BlockSyntax.Concurrent
