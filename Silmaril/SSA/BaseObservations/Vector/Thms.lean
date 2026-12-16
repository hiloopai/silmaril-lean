module

public import Silmaril.SSA.BaseObservations.Vector.Defs
import Silmaril.Proofs.SSA.BaseObservations.Vector

/-! Silmaril proofs for Neel Krishnaswami's λ_lab with assertions.
See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.BaseObservations.Vector

open Nom SepAlg Ref Machine FreshRefill
open scoped Pointwise

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
  {S : Sig} {I : Model N S W} {Γ : Ctx S} {A : S.Ty} {n : ℕ}
  {P : Assn I Γ} {Q : Assn I (A :: context I n Γ)}
  (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 N W)

include he hi hw

/-- A total nonblocking producer agrees with its specification in all frames. -/
theorem agreement {c : RTm I Γ (.arr A) .reg} {ε φ : Fx}
    (hp : ∀ γ, (P.sat γ).Subsingleton) (hq : ∀ δ, (outputs (Q.fam δ)).Subsingleton)
    (ht : ValidReg .tot (.arr A (hidden n Q) φ) c P ε) (hn : ε.nb) :
    AgreeReg c (statement n P Q) P :=
  Proofs.agreement he hi hw hp hq ht hn

/-- Semantic replacement for every finite fresh vector. Only the caller needs a separate partial typing. -/
theorem replace_then {c : RTm I Γ (.arr A) .reg} {ε φ : Fx} {l : S.LTy}
    {L : LTyR I Γ l} {F : Assn I Γ} {r : RTm I (A :: Γ) l .reg}
    (hp : ∀ γ, (P.sat γ).Subsingleton) (hq : ∀ δ, (outputs (Q.fam δ)).Subsingleton)
    (ht : ValidReg .tot (.arr A (hidden n Q) φ) c P ε) (hn : ε.nb)
    (hr : TypReg L.wk r ((hidden n Q).star F.wk)) :
    EqReg L (.slet (.lam r) c) (.slet (.lam r) (statement n P Q)) (P.star F) :=
  Proofs.replace_then he hi hw hp hq ht hn hr

end SSA.BaseObservations.Vector
