module

public import Silmaril.SSA.RunEffectRules.Derivation.Defs
public import Silmaril.SSA.RunEffectRules.Nonblocking.Thms
public import Silmaril.SSA.RunJudgments.ReadOnly.Thms

import Silmaril.Proofs.SSA.RunEffectRules.Composition

/-! Sufficient conditions for discharging the tree premises of §7.
The read-only case can vary from entry to entry. -/

public section

namespace SSA.RunEffects.Judgment

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
include he hi hw hl

variable {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {j : S.LTy} {N : LTyR T.parts Γ j}
  {t : CTm T Γ ξ l (.lab k)} {s : CTm T Γ ξ k (.lab j)} {r : CTm T Γ ξ k .reg}
  {P : CAssn T Γ} {δ : Fx}

theorem bind_tag {X Y : Type} [Nominal A X] [Nominal A Y] {c : T.Tr X} {d : X → T.Tr Y}
    {π : Pred} (tag : δ.has π) (det : δ.det → Binds T .det c d) : Binds T π c d :=
  Proofs.bind_tag he hi hw hl tag det

theorem sletReg_of_guard (ok : RegionSeq (.slet t r) δ)
    (exit : Reserved.Lab .part L t K) (body : Reserved.Reg .part K r P δ) :
    Reserved.Reg .part L (.slet t r) P δ :=
  Proofs.sletReg_of_guard he hi hw hl ok exit body

theorem sletLab_of_guard (ok : LabelSeq (.slet t s) N)
    (exit : Reserved.Lab .part L t K) (body : Reserved.Lab .part K s N) :
    Reserved.Lab .part L (.slet t s) N :=
  Proofs.sletLab_of_guard he hi hw hl ok exit body

variable {u : CTm T Γ ξ (.prod k j) (.lab j)}

theorem fix_of_guard (ok : Feedback t u N)
    (exit : Reserved.Lab .part L t K) (body : Reserved.Lab .part (.prod K N) u N) :
    Reserved.Lab .part L (.fix t u) N :=
  Proofs.fix_of_guard he hi hw hl ok exit body

theorem fixRank_of_guard {O : S.Ty} {M : LTyR T.parts (O :: Γ) j}
    (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (σ : FinPerm A) m n, ρ m n → ρ (σ • m) (σ • n))
    (ok : Feedback t u M.ex) (exit : Reserved.Lab .part L t K)
    (body : Reserved.Lab .part (.prod K.wk (M.lower ρ hρ)) u.wkG M) :
    Reserved.Lab .part L (.fix t u) M.ex :=
  Proofs.fixRank_of_guard he hi hw hl ρ hρ ok exit body

end SSA.RunEffects.Judgment
