module

public import Silmaril.SSA.BasePreservation.Expansion.Thms
public import Silmaril.SSA.BasePreservation.Real.Thms
import Silmaril.Proofs.SSA.BasePreservation.Expansion.Embedded.Recover

/-! Reverse contextual stoup β for Neel Krishnaswami's embedded λ_lab.
New S7 consequences of effect recovery through S8. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.BasePreservation.Expansion

open Nom Ref BaseStructure Conservativity.Sequential

variable {N : Type} [DecidableEq N] [Infinite N] {S : Sig} {W : Type}
  [NomSepAlg N W] {I : Model N S W} {Γ : Ctx S} {l : S.LTy} {X : S.CTy}

/-- Embedded expansions have no adjacency obligations in either mode. -/
theorem Extract.at_mode {r : RTm I Γ l X} {v : LTm S Γ l X} {μ : Mode}
    (h : Extract μ r (embed I v)) (ν : Mode) : Extract ν r (embed I v) :=
  Proofs.at_mode h ν

open SSA.Std Silmaril.SSA.RestrictiveExits.Sequential

variable {Δ : Ctx sig} {j k : sig.LTy} {u : Reg sig Δ j} {s : RTm (model N) Δ j .reg}
  {v : Lbl sig Δ j k} {t : RTm (model N) Δ j (.lab k)} {μ m : Mode}
  {L : LTyR (model N) Δ j} {M : LTyR (model N) Δ k} {P : Assn (model N) Δ} {ε : Fx}

/-- Keep the original mode and grade on expansion, deriving the equation. -/
theorem Extract.real_reg (h : Extract μ s (embed (model N) u))
    (d : On (specs N) (HeapTypicality.effects N) Standard.NoInv (.reg m L s P ε)) :
    Der (specs N) (HeapTypicality.effects N) (.reg m L (embed (model N) u) P ε) ∧
    Der (specs N) (HeapTypicality.effects N) (.eqReg L s (embed (model N) u) P) :=
  Proofs.real_reg h d

/-- All entries survive even if the proof of the reduct changes effects by equality. -/
theorem Extract.real_lab (h : Extract μ t (embed (model N) v))
    (d : On (specs N) (HeapTypicality.effects N) Standard.NoInv (.lab m L t M)) :
    Der (specs N) (HeapTypicality.effects N) (.lab m L (embed (model N) v) M) ∧
    Der (specs N) (HeapTypicality.effects N) (.eqLab L t (embed (model N) v) M) :=
  Proofs.real_lab h d

end SSA.BasePreservation.Expansion
