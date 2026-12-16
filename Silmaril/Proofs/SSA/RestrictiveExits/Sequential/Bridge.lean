module

public import Silmaril.Proofs.SSA.RestrictiveExits.Sequential.Endpoint
public import Silmaril.Proofs.SSA.RestrictiveExits.Sequential.Equation
public import Silmaril.Proofs.SSA.RestrictiveExits.Sequential.Small

/-! Equivalence with the allocation β-law for partial typings. -/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Sequential.Proofs

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom
open _root_.SSA.Conservativity.Sequential (embed)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l k : S.LTy} {p : S.CTy}

open _root_.SSA.BaseStructure
open _root_.SSA.Conservativity.Sequential (Grades)
open _root_.SSA.Std

variable {Γ : Ctx sig} {l k : sig.LTy} {p : sig.CTy} {u v : LTm sig Γ l p}
  {E : EffAlg (model 𝔸)} {L : LTyR (model 𝔸) Γ l} {N : Entry (model 𝔸) Γ p} {μ ν : Mode}

theorem grades : Grades (HeapTypicality.effects 𝔸) where
  pure := rfl
  wkOne := rfl
  wkBound := rfl
  joinOne := Fx.le_both (Fx.le_refl _) (Fx.le_refl _)
  joinBound := Fx.le_none _
  oneBound := Fx.le_none _
  opBound _ _ := Fx.le_none _

theorem as_partial (d : Typed (specs 𝔸) E μ L u N) : Typed (specs 𝔸) E .part L u N := by
  cases μ
  · exact d
  cases p with
  | reg => exact ⟨_, Der.forgetReg d.choose_spec⟩
  | lab _ => exact Der.forgetLab d

variable (g : EffectSubst E) (o : OrderLaws E) (a : Grades E)
include g o a

theorem sharp : Lifts (specs 𝔸) E .part .part ↔ FreshBeta (specs 𝔸) E := by
  constructor
  · intro all Γ l L P f v r _ h
    have eq := op_beta v r
    obtain ⟨B, hr⟩ := admits h
    have ht := toDer (typed_reg g o a (move (.symm eq) hr))
    exact all eq ⟨_, ht⟩ h
  · intro beta Γ l p L N u v eq h _
    exact derive g o a (as_on eq) (fun _ => .inr beta) (admits h).choose_spec

end Silmaril.SSA.RestrictiveExits.Sequential.Proofs
