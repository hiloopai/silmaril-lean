module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Regroup.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Quotient.Example.Thms
public import Silmaril.SSA.Isotope.LetIter.Regroup.Thms

/-! # Proofs: polling twice per iteration -/

public section

set_option backward.isDefEq.respectTransparency false

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.RegroupExample

open RunExample (PollOp)
open QuotientExample (pollBody0 parityBody0 pollD0 parityD0 Par oneReq parityK)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice choiceModel mrun pending)

local notation "LDer" => LetCase.LocallyNameless.Derivation PollOp (Ctx.nil : Ctx Empty (Ty Unit))
local notation "Un" => (Ty.unit : Ty Unit)

theorem poll_visible : ∀ f : PollOp, ¬ IsPure false f := fun f hf => by
  cases f
  exact absurd hf (by simp [IsPure, instrEff, HasEff.eff])

theorem eval_poll (ch : Choice Unit PollOp) (x : CVal Unit PollOp (instrSrc (τ := Ty Unit) PollOp.poll)) :
    (choiceModel false ch).eval PollOp.poll x = pending PollOp.poll x := by
  unfold choiceModel
  simp only [poll_visible PollOp.poll, ↓reduceIte]

def pollD0' : LDer (((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc Par).snoc Un) pollBody0' (.coprod Un Un) :=
  .let₁ (A := .coprod Un Un) (.op (f := PollOp.poll) .unit) (.case (A := Un) (B := Un) .bv (.inr .unit) (.inl .bv))

def splitD : LDer ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc Par) splitBody (.coprod Un Par) :=
  .case (A := Un) (B := Un) .bv
    (.case (A := Un) (B := Un) pollD0' (.inl .bv) (.inr (.inr .bv)))
    (.case (A := Un) (B := Un) pollD0' (.inl .bv) (.inr (.inl .bv)))

theorem split_step (ch : Choice Unit PollOp) (s : CVal Unit PollOp Par) :
    mrun (choiceModel false ch) splitD (env₀.snoc s) = oneStep oneReq parityK s := by
  simp only [mrun, splitD, pollD0', LetCase.LocallyNameless.Derivation.denote, pure_bind, eval_poll, bind_assoc]
  split
  · rename_i a h
    have hs : s = .inl a := h
    subst hs
    refine bind_congr fun y => ?_
    split
    · rename_i c h₁
      have hy : y = .inl c := h₁
      subst hy
      simp only [pure_bind]
      rfl
    · rename_i c h₁
      have hy : y = .inr c := h₁
      subst hy
      simp only [pure_bind]
      rfl
  · rename_i a h
    have hs : s = .inr a := h
    subst hs
    refine bind_congr fun y => ?_
    split
    · rename_i c h₁
      have hy : y = .inl c := h₁
      subst hy
      simp only [pure_bind]
      rfl
    · rename_i c h₁
      have hy : y = .inr c := h₁
      subst hy
      simp only [pure_bind]
      rfl

theorem parity_step (ch : Choice Unit PollOp) (s : CVal Unit PollOp Par) :
    mrun (choiceModel false ch) parityD0 (env₀.snoc s) = oneStep oneReq parityK s := by
  simp only [mrun, parityD0, LetCase.LocallyNameless.Derivation.denote, pure_bind, eval_poll]
  refine bind_congr fun y => ?_
  rcases y with u | v
  · split
    · split
      · rename_i c h₂
        have hs : s = .inl c := h₂
        subst hs
        simp only [pure_bind]
        rfl
      · rename_i c h₂
        have hs : s = .inr c := h₂
        subst hs
        simp only [pure_bind]
        rfl
    · rename_i b h₁
      exact absurd h₁ Sum.inl_ne_inr
  · rfl

/-- The start `inl ()`. -/
def inlD : LDer (BoundCtx.nil : BoundCtx (Ty Unit) 0) (.inl .unit) Par := .inl (B := Un) .unit

theorem inl_start (ch : Choice Unit PollOp) : mrun (choiceModel false ch) inlD env₀ = pure (.inl ()) := by
  simp only [mrun, inlD, LetCase.LocallyNameless.Derivation.denote, pure_bind]
  rfl

theorem split_parity_obsRuns :
    ObsRuns (false : Bool) (BoundCtx.nil : BoundCtx (Ty Unit) 0)
      (.iter (Morphism.CaseIter.embed (.inl .unit : LetCase.LocallyNameless.Tm Empty PollOp 0))
        (Morphism.CaseIter.embed splitBody))
      (.iter (Morphism.CaseIter.embed (.inl .unit : LetCase.LocallyNameless.Tm Empty PollOp 0))
        (Morphism.CaseIter.embed parityBody0)) Ty.unit := by
  refine (obsRuns_iff_irun (LetIter.LocallyNameless.Derivation.iter (Morphism.CaseIter.derivation inlD)
      (Morphism.CaseIter.derivation splitD))
    (LetIter.LocallyNameless.Derivation.iter (Morphism.CaseIter.derivation inlD)
      (Morphism.CaseIter.derivation parityD0))).mpr fun ch _ ρ _ => ?_
  have hρ : ρ = env₀ := funext fun i => i.elim0
  subst hρ
  rw [irun_iter_oneStep' _ _ (inl_start ch) (split_step ch), irun_iter_oneStep' _ _ (inl_start ch) (parity_step ch)]

/-- The phase-split loop is the parity loop, by the constructed quotient (#7831). -/
theorem split_parity_abortEquiv :
    LetIter.LocallyNameless.AbortEquiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil
      (.iter (Morphism.CaseIter.embed (.inl .unit : LetCase.LocallyNameless.Tm Empty PollOp 0))
        (Morphism.CaseIter.embed splitBody))
      (.iter (Morphism.CaseIter.embed (.inl .unit : LetCase.LocallyNameless.Tm Empty PollOp 0))
        (Morphism.CaseIter.embed parityBody0)) Ty.unit :=
  iter_abortEquiv_of_obsRuns_oneStep poll_visible (.coprod .unit .unit) (.coprod .unit .unit) inlD inlD splitD
    parityD0 inl_start inl_start split_step parity_step split_parity_obsRuns

/-- Polling twice per iteration is its phase-split loop (regrouping). -/
theorem twoPoll_split :
    LetIter.LocallyNameless.AbortEquiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil twoPoll
      (.iter (Morphism.CaseIter.embed (.inl .unit : LetCase.LocallyNameless.Tm Empty PollOp 0))
        (Morphism.CaseIter.embed splitBody)) Ty.unit :=
  LetIter.LocallyNameless.Regroup.regroup_abortEquiv (Morphism.CaseIter.embed_hasType pollD0.toHasType)
    (Morphism.CaseIter.embed_hasType pollD0.toHasType) (Morphism.CaseIter.embed_hasType
      (.unit : LetCase.LocallyNameless.HasType PollOp (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil .unit Ty.unit))

theorem two_one_poll_abortEquiv_proof :
    LetIter.LocallyNameless.AbortEquiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil twoPoll
      (.iter (Morphism.CaseIter.embed (.unit : LetCase.LocallyNameless.Tm Empty PollOp 0))
        (Morphism.CaseIter.embed pollBody0)) Ty.unit :=
  twoPoll_split.trans (split_parity_abortEquiv.trans QuotientExample.parity_poll_abortEquiv.symm)

theorem twoBody_embed : Morphism.CaseIter.embed twoBody =
    LetIter.LocallyNameless.Regroup.body2 (Morphism.CaseIter.embed pollBody0) (Morphism.CaseIter.embed pollBody0)
      (.bv 0) := rfl

open Silmaril.Semantics.NondeterministicTrace in
/-- Every outcome of a one-request step records at most one event. -/
theorem oneStep_length {T R : Type} (req : T → LetCase.Structural.Finite.Stop.PureAtom.CCall Unit PollOp)
    (K : T → LetCase.Structural.Finite.Stop.PureAtom.CEvent Unit PollOp → R ⊕ T) (x : T)
    (o : Except (LetCase.Structural.Finite.Stop.PureAtom.CCall Unit PollOp) (R ⊕ T) ×
      FreeMonoid (LetCase.Structural.Finite.Stop.PureAtom.CEvent Unit PollOp))
    (h : o ∈ (oneStep req K x).outcomes) : o.2.toList.length ≤ 1 := by
  obtain ⟨r, w⟩ := o
  rcases Tagged.mem_bind.mp h with ⟨t, -, ht⟩ | ⟨a, u, v, hu, hv, rfl⟩
  · rcases ht with ht | ⟨y, hy⟩
    · cases ht
      exact Nat.zero_le _
    · cases hy
  · rcases hu with hu | ⟨y, hy⟩
    · cases hu
    · cases hy
      have hv' : (r, v) = (_, 1) := hv
      obtain ⟨-, rfl⟩ := Prod.mk.inj hv'
      simp

open Silmaril.Semantics.NondeterministicTrace in
/-- **`twoPoll` is outside #7831's hypothesis.** One step of its body can
complete two visible exchanges, so it is not `oneStep req K` for any request
map and continuation. -/
theorem twoBody_not_oneStep_proof (ch : Choice Unit PollOp)
    (req : CVal Unit PollOp Un → LetCase.Structural.Finite.Stop.PureAtom.CCall Unit PollOp)
    (K : CVal Unit PollOp Un → LetCase.Structural.Finite.Stop.PureAtom.CEvent Unit PollOp →
      CVal Unit PollOp Un ⊕ CVal Unit PollOp Un) (x : CVal Unit PollOp Un) :
    mrun (choiceModel false ch) twoD (env₀.snoc ()) ≠ oneStep req K x := by
  intro h
  have hm : ((Except.ok (Sum.inr ()), FreeMonoid.of RunExample.evInl * FreeMonoid.of RunExample.evInl) :
      Except (LetCase.Structural.Finite.Stop.PureAtom.CCall Unit PollOp) (CVal Unit PollOp (.coprod Un Un)) ×
        FreeMonoid (LetCase.Structural.Finite.Stop.PureAtom.CEvent Unit PollOp)) ∈
      (mrun (choiceModel false ch) twoD (env₀.snoc ())).outcomes := by
    simp only [mrun, twoD, pollD0, LetCase.LocallyNameless.Derivation.denote, pure_bind, eval_poll, bind_assoc]
    refine Tagged.mem_bind.mpr (Or.inr ⟨Sum.inl (), FreeMonoid.of RunExample.evInl, FreeMonoid.of RunExample.evInl,
      Or.inr ⟨Sum.inl (), rfl⟩, ?_, rfl⟩)
    refine Tagged.mem_bind.mpr (Or.inr ⟨Sum.inr (), 1, FreeMonoid.of RunExample.evInl, rfl, ?_, one_mul _⟩)
    refine Tagged.mem_bind.mpr (Or.inr ⟨Sum.inl (), FreeMonoid.of RunExample.evInl, 1, Or.inr ⟨Sum.inl (), rfl⟩, ?_,
      mul_one _⟩)
    rfl
  rw [h] at hm
  have := oneStep_length req K x _ hm
  simp at this

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.RegroupExample
