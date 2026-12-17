module

import Silmaril.SSA.RunEffectOrder.Thms

/-! The two quantifiers in Krishnaswami's problem. Every allowed
derivation can be sound even when a semantic closure premise fails. -/

open SSA SSA.Designated.Ref SSA.Designated.SC SSA.Designated.SC.Std
open SSA.RunEffects.Judgment SSA.RunEffects.TotalInvariant

example : (∀ j, Der j → j.SemOrder (fun _ => poolEqRuns ℕ)) ∧
    ¬ (scTot T).RoInvAtR .tot :=
  ⟨fun _ d => standard_semOrder d, not_roInvAtR⟩

example : (scRuns T).RoInvAtR .part ∧ ¬ (scPart T).RoInvAtR .part :=
  ⟨scRuns_roInvAtR Heap.w1, not_threadwise_roInvAtR⟩

example : (CEqJ.reg post parallel serial pre).HoldsRuns (poolEqRuns ℕ) :=
  standard_holdsRuns (b := true) equation

example : (CJudg.reg (𝓔 := eff ℕ) .tot post parallel pre Fx.one).SemOrder (fun _ => poolEqRuns ℕ) ∧
    ¬ Der (.reg .tot post parallel pre Fx.one) :=
  ⟨(semOrder_iff SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16).mp receiver,
    not_derivable trivial⟩

-- Any program of the grammar may invoke the fork/join. The overall
-- result type need not be unit. The frame carries no thread tokens.
open scoped SSA.ProdAlg
open SSA.Nom

example {X : Type} [Nominal ℕ X]
    {Φ : Pool.Fill ℕ (model ℕ).sig T.Fml (regHoles (model ℕ) Γ K) → T.Tr X}
    {Q : Finset ℕ → Set (X × Part ℕ (Heap ℕ) T.Fml)} {D : Finset ℕ} {h g w : Heap ℕ}
    (prog : Pool.HoledRuns (model ℕ).Mt T.sem (regTy post pre) Φ Q (fun _ => ∅) D (SSA.Std.statePart h))
    (frame : SepAlg.Join h g w) :
    (model ℕ).Mt.withSched.outPlus (run (St.init (Φ (regFill parallel)).forget)) w =
      (model ℕ).Mt.withSched.outPlus (run (St.init (Φ (regFill serial)).forget)) w :=
  (semOrder_context SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16
    not_blocked (standard_semOrder equation) prog frame).1

-- All semantic partial types transfer across this outer equation.
-- The output stoup need not be the one in its derivation.
example (L : LTyR T.parts Γ K) (ε : Fx) :
    (CJudg.reg (𝓔 := eff ℕ) .part L parallel pre ε).SemOrder (fun _ => poolEqRuns ℕ) ↔
      (CJudg.reg (𝓔 := eff ℕ) .part L serial pre ε).SemOrder (fun _ => poolEqRuns ℕ) :=
  semOrder_reg_iff SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16
    (standard_semOrder equation)

-- Even the relation of judgments that are true cannot be closed
-- under the original roInv step. Its outer transfer step is sound.
private abbrev J (j : CJudg T (eff ℕ)) := j.SemOrder fun _ => poolEqRuns ℕ

example : ¬ (∀ {a}, RunOrder.Ref.CStep (specs ℕ).lift (eff ℕ) (ax ℕ) J .roInv a → J a) := by
  intro rule
  obtain ⟨h, bad⟩ := unsound_extension (J := J) (fun d => standard_semOrder d)
    (fun receiver eq donor =>
      ⟨receiver.1, ((semOrder_reg_iff SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1
        SSA.Std.localActD16 eq).mpr donor).2⟩) rule
  exact bad h

-- Label comparison is pointwise at every incoming value, including
-- names. No progress or determinacy assumption is needed.
section Label

variable {Δ : Ctx SSA.Std.sigD16} {ξ : Comp Δ} {k : SSA.Std.sigD16.LTy}
  (L : LTyR T.parts Δ k)

private abbrev left : CTm T Δ ξ k (.lab k) := .fst (.pair .stoup .stoup)

private theorem equationLab (b : Bool) : Der (.eqLab b L (left (ξ := ξ)) .stoup L) := by
  have h : Der (.lab .part L (CTm.stoup (ξ := ξ)) L) := .stoup trivial .part
  exact .andBeta1 trivial (.fst trivial .part (.pair trivial .part h h)) h

example (H : LTyR T.parts Δ k) :
    J (.lab .part H (left (ξ := ξ)) L) ↔ J (.lab .part H (CTm.stoup (ξ := ξ)) L) :=
  semOrder_lab_iff SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16
    (standard_semOrder (equationLab L false))

example {X : Type} [Nominal ℕ X]
    {Φ : Pool.Fill ℕ (model ℕ).sig T.Fml (Label.holes (model ℕ) Δ k k) → T.Tr X}
    {Q : Finset ℕ → Set (X × Part ℕ (Heap ℕ) T.Fml)} {D : Finset ℕ} {h g w : Heap ℕ}
    (prog : Pool.HoledRuns (model ℕ).Mt T.sem (Label.ty L L) Φ Q (fun _ => ∅) D (SSA.Std.statePart h))
    (frame : SepAlg.Join h g w) :
    (model ℕ).Mt.withSched.outPlus (run (St.init (Φ (Label.fill (left (ξ := ξ)))).forget)) w =
      (model ℕ).Mt.withSched.outPlus (run (St.init (Φ (Label.fill (CTm.stoup (ξ := ξ)))).forget)) w :=
  (Label.semOrder_context SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16
    not_blocked (standard_semOrder (equationLab (ξ := ξ) L true)) prog frame).1

end Label
