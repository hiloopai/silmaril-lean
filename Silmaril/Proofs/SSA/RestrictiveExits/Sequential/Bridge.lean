module

public import Silmaril.Proofs.SSA.RestrictiveExits.Sequential.Endpoint
public import Silmaril.Proofs.SSA.RestrictiveExits.Sequential.Tighten
public import Silmaril.Proofs.SSA.RestrictiveExits.Sequential.Loose
public import Silmaril.Proofs.SSA.RestrictiveExits.Sequential.Small

/-! Combine the strict and permissive calculations for the standard specifications. -/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Sequential.Proofs

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom
open _root_.SSA.Conservativity.Sequential (embed)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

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

theorem standard {B : sig.Ty} (g : EffectSubst E) (o : OrderLaws E) (a : Grades E)
    (eq : LEqv u v) (h : Admits (specs 𝔸) B L (embed (model 𝔸) u) N) :
    Der (specs 𝔸) E (equation E L u v N) :=
  tighten g o a eq h (loose_unit h)

end Silmaril.SSA.RestrictiveExits.Sequential.Proofs
