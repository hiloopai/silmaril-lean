module

public import Silmaril.SSA.BasePreservation.Context.Thms
public import Silmaril.SSA.RestrictiveExits.Sequential.Thms
import Silmaril.Proofs.SSA.BasePreservation.Real.Bridge

/-! Base S7 for embedded λ_lab code. Applies the Silmaril S8 proof to
Neel Krishnaswami's pinned base calculus. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.BasePreservation

open Nom Ref BaseStructure Conservativity.Sequential

variable {N : Type} [DecidableEq N] [Infinite N] {S : Sig} {W : Type}
  [NomSepAlg N W] {I : Model N S W} {Γ : Ctx S} {l : S.LTy} {X : S.CTy}

/-- A contraction starting at embedded code ends there too, and reflects to λ_lab equality. -/
theorem Contract.reflect {s : RTm I Γ l X} {u : LTm S Γ l X}
    (c : Contract (embed I u) s) : ∃ v, LEqv u v ∧ embed I v = s :=
  Proofs.reflect c

open SSA.Std Silmaril.SSA.RestrictiveExits.Sequential

variable {Δ : Ctx sig} {j k : sig.LTy} {u : Reg sig Δ j} {s : RTm (model N) Δ j .reg}
  {v : Lbl sig Δ j k} {t : RTm (model N) Δ j (.lab k)}
  {L : LTyR (model N) Δ j} {M : LTyR (model N) Δ k} {P : Assn (model N) Δ} {ε : Fx} {m : Mode}

/-- Forward and reverse partial typing preservation at the exact grade, with all base rules. -/
theorem Contract.partial_reg (c : Contract (embed (model N) u) s) :
    Der (specs N) (HeapTypicality.effects N) (.reg .part L (embed (model N) u) P ε) ↔
    Der (specs N) (HeapTypicality.effects N) (.reg .part L s P ε) :=
  Proofs.partial_reg c

/-- Both directions preserve every entry assertion and effect of the partial label type. -/
theorem Contract.partial_lab (c : Contract (embed (model N) v) t) :
    Der (specs N) (HeapTypicality.effects N) (.lab .part L (embed (model N) v) M) ↔
    Der (specs N) (HeapTypicality.effects N) (.lab .part L t M) :=
  Proofs.partial_lab c

/-- In the forward direction with no read-only invariance, keep the mode as well as
the original grade, and derive the equation. -/
theorem Contract.real_reg (c : Contract (embed (model N) u) s)
    (d : On (specs N) (HeapTypicality.effects N) Standard.NoInv (.reg m L (embed (model N) u) P ε)) :
    Der (specs N) (HeapTypicality.effects N) (.reg m L s P ε) ∧
    Der (specs N) (HeapTypicality.effects N) (.eqReg L (embed (model N) u) s P) :=
  Proofs.real_reg c d

/-- In particular, preserve total label typings through equality-based effect transfer. -/
theorem Contract.real_lab (c : Contract (embed (model N) v) t)
    (d : On (specs N) (HeapTypicality.effects N) Standard.NoInv (.lab m L (embed (model N) v) M)) :
    Der (specs N) (HeapTypicality.effects N) (.lab m L t M) ∧
    Der (specs N) (HeapTypicality.effects N) (.eqLab L (embed (model N) v) t M) :=
  Proofs.real_lab c d

end SSA.BasePreservation
