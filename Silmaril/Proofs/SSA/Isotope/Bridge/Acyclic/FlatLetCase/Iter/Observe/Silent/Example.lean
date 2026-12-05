module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Silent.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Silent.Thms
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Silent

/-! # Proofs: the silent forwarding chain -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.SilentExample

open RunExample (PollOp)
open InlineExample (exitTy)
open LambdaSSA.Region (packedExitType)
open LetIter.LocallyNameless renaming Tm → ITm
open LetIter.LocallyNameless (HasType Equiv Pure)

local notation "Un" => (Ty.unit : Ty Unit)
local notation "PE" => packedExitType (List.ofFn exitTy)

theorem silG_silent : Silent silG 0 ∧ Silent silG 1 ∧ ¬ Silent silG 2 := by
  unfold Silent
  decide

theorem silG_rank : SilentRank silG rank := by
  unfold SilentRank Silent
  decide

theorem silG_ranksDown : RanksDown rank [0, 1] := by
  unfold RanksDown
  decide

theorem silG_all : ∀ s, Silent silG s → s ∈ ([0, 1] : List (Fin 3)) := by
  unfold Silent
  decide

theorem silG_inlined : (silG.inlineEntries [0, 1]).entry = onePollEntry.reindex (fun _ => (2 : Fin 3)) := rfl

theorem silG_block : silG.block ((fun _ => (2 : Fin 3)) 0) = (onePoll.block 0).reindex (fun _ => (2 : Fin 3)) := rfl

/-- **The silent chain is eliminated**, natively. -/
theorem silG_onePoll :
    Equiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil (graphTm silG silR) (graphTm onePoll fun _ => Un)
      PE :=
  silentPrefix_equiv silW onePollW [0, 1] (fun _ => 2) (fun _ => rfl) (fun k => by fin_cases k; exact silG_block)
    silG_inlined

/-- The pure entry prefix computes to the jump into the polling row. -/
theorem onePoll_chain :
    Equiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil (graphTm onePoll fun _ => Un)
      (graphTm (chainGraph InlineExample.one .unit) ![Un]) PE := by
  rw [graphTm_loopK, graphTm_loopK]
  have hK := loopK_hasType (D := exitTy) (R := fun _ : Fin 1 => Un)
    (fun k => flatTm (onePoll.block k)) (fun k => flatTm_hasType' (onePollW.block k))
    (γ := (BoundCtx.nil : BoundCtx (Ty Unit) 0))
  have hX : HasType PollOp (Ctx.nil : Ctx Empty (Ty Unit)) (((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc Un).snoc
      (Ty.coprod Ty.unit Ty.unit)) (flatTm (.case (.bv 0) (.br 0 .unit) (.br 0 .unit) : Flat PollOp (1 + 1) 2))
      (flatTy (fun _ : Fin 1 => Un) exitTy) :=
    flatTm_hasType' (Body.case (A := Un) (B := Un) ⟨.bv 0, .bv⟩
      (Body.br 0 ⟨.unit, castLD (InlineRowExample.append_units 0).symm .unit⟩)
      (Body.br 0 ⟨.unit, castLD (InlineRowExample.append_units 0).symm .unit⟩))
  have e₁ := Equiv.letBeta (pureEff := (false : Bool)) (Pure.unit) .unit (.let₁ (.inl .unit) hX)
  have e₂ := Equiv.letBeta (pureEff := (false : Bool)) (Pure.inl Pure.unit) (.inl (B := Un) .unit)
    (flatTm_hasType' (Body.case (Φ := PollOp) (L := SSA.FiniteSum.append (fun _ : Fin 1 => Un) exitTy) (A := Un) (B := Un)
      (γ := (BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc (Ty.coprod Ty.unit Ty.unit)) ⟨.bv 0, .bv⟩
      (Body.br 0 ⟨.unit, castLD (InlineRowExample.append_units 0).symm .unit⟩)
      (Body.br 0 ⟨.unit, castLD (InlineRowExample.append_units 0).symm .unit⟩)))
  have hY : HasType PollOp (Ctx.nil : Ctx Empty (Ty Unit)) ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc Un)
      (flatTm (.br 0 .unit : Flat PollOp (1 + 1) 1)) (flatTy (fun _ : Fin 1 => Un) exitTy) :=
    flatTm_hasType' (Body.br 0 ⟨.unit, castLD (InlineRowExample.append_units 0).symm .unit⟩)
  have e₃ := Equiv.caseBetaL (pureEff := (false : Bool)) (B := Un) .unit hY hY
  have e₄ := Equiv.letBeta (pureEff := (false : Bool)) Pure.unit .unit hY
  exact .case (e₁.trans (e₂.trans (e₃.trans e₄))) (.refl .bv) (.refl hK)

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.SilentExample
