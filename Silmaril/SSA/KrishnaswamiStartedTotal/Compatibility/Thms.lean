module

public import Silmaril.SSA.KrishnaswamiStartedTotal.Conc.TotBelow.Thms
import Silmaril.Proofs.SSA.KrishnaswamiStartedTotal.Compatibility

/-! Independent comparisons of Neel Krishnaswami's two hereditary SC semantics. -/

public section

universe u

namespace SSA.StartedTotal

open Pool Nom SepAlg
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {lvl : Fml → ℕ}
  {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml} {D : Finset 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}

/-- Preserve the ordinal and the complete contract of an unguarded stage. -/
theorem stage_of_legacy {α : Ordinal.{u}} (hs : SC.Pool.TotClO M sem lvl α Q Sp D c p m O) :
    V5f8fd950.SC.Pool.TotClO M sem lvl α Q Sp D c p m O :=
  Proofs.stage_of_legacy hs

/-- The rank-zero case has an exact test independent of level, lockset and posts. -/
theorem stage_zero_iff :
    V5f8fd950.SC.Pool.TotClO M sem lvl 0 Q Sp D c p m O ↔
      ¬ HasStart S X sem D p ∧ Supports (↑D : Set 𝔸) c :=
  Proofs.stage_zero_iff

/-- Every legacy hereditary proof works at the same input and posts. -/
theorem of_legacy (h : SC.Pool.TotCl M sem lvl Q Sp D c p m O) :
    V5f8fd950.SC.Pool.TotCl M sem lvl Q Sp D c p m O :=
  h.imp fun _ ha => stage_of_legacy ha

section Calculus

open Designated Designated.Ref Designated.SC

variable {A : Type} [DecidableEq A] [Infinite A] {L : Sig} {B : L.BaseDes} {N : L.ThrDes}
  {V : Type} [NomSepAlg A V] {I : Model A B V} {T : ThrModel I.toInterpretation N}
  {l : L.LTy}

/-- Migrate a calculus validity proof, including its observation token and reservation. -/
theorem validAt_of_legacy {Post : PostL T l} {s : Finset A} {t : T.Tr (I.lab l)}
    {P : Set (LPart A V T.Fml)} (h : (SSA.Ref.scTotCl T).ValidAt Post s t P) :
    (V5f8fd950.Ref.scTotCl T).ValidAt Post s t P :=
  fun q hq D hD hK m O ha => of_legacy (h q hq D hD hK m O ha)

/-- Transfer the same region, precondition and exit type. -/
theorem validReg_of_legacy {Γ : Ctx L} {ξ : Comp Γ} {K : LTyR T.parts Γ l}
    {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} (h : (SSA.Ref.scTotCl T).ValidReg K r P) :
    (V5f8fd950.Ref.scTotCl T).ValidReg K r P :=
  fun γ => validAt_of_legacy (h γ)

end Calculus
end SSA.StartedTotal
