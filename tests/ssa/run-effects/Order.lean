module

import Silmaril.SSA.RunEffectOrder.Thms
meta import Lean.Elab.Command
meta import Lean.Util.FoldConsts

/-! The two quantifiers in Krishnaswami's problem. Every allowed
derivation can be sound even when a semantic closure premise fails. -/

-- Guard against selecting an older reading that reduces to the same
-- proposition at a simple return.
open Lean in
run_cmd do
  let env ← getEnv
  let owners : List (Name × Name) := [
    (`SSA.RunOrder.Ref.CDerOn, `KrishnaswamiRunOrder.Conc.MetaRules.Defs),
    (`SSA.RunOrder.Ref.CStep, `KrishnaswamiRunOrder.Conc.MetaRules.Defs),
    (`SSA.SC.EqSemRuns.pool, `KrishnaswamiLoopRuns.Conc.EqPoolRuns.Thms),
    (`SSA.Pool.ValidRuns, `KrishnaswamiValidity.Thread.PoolValid.Defs),
    (`SSA.Pool.HoledRuns, `RunCong.Holed.Defs),
    (`SSA.Pool.EquivRet.outPlus_closed_runs, `RunCong.Closed.Thms),
    (`SSA.Designated.SC.CEffRegR, `KrishnaswamiRunEffects.Conc.EffOrder.Defs),
    (`SSA.Designated.Ref.CJudg.SemOrder, `KrishnaswamiSoundRuns.Conc.SoundRunsOrder.Defs),
    (`SSA.Designated.SC.Std.CDerOn.soundOrder_std, `KrishnaswamiSoundRuns.Std.SoundRunsOrder.Thms),
    (`SSA.RunEffects.Judgment.acquire1, `RunEffectRules.Acquire.Thms),
    (`SSA.RunEffects.Judgment.ExtendedOn, `RunEffectRules.Extended.Defs),
    (`SSA.RunContexts.CtxEq, `RunContexts.Defs)]
  for (decl, owner) in owners do
    let some idx := env.getModuleIdxFor? decl | throwError "Missing declaration {decl}"
    unless some idx == env.getModuleIdx? (`Silmaril.SSA ++ owner) do
      throwError "Unexpected owner for {decl}"
  for (n, target) in [
      (`SSA.RunEffects.Judgment.standard_semOrder, `SSA.RunOrder.Ref.CDerOn),
      (`SSA.RunEffects.Judgment.standard_semOrder, `SSA.Designated.Ref.CJudg.SemOrder),
      (`SSA.RunEffects.Judgment.acquire1, `SSA.Designated.SC.CEffRegR),
      (`SSA.RunEffects.TotalInvariant.unsound_extension, `SSA.RunOrder.Ref.CStep),
      (`SSA.RunEffects.Judgment.ctxEq_std_order, `SSA.RunContexts.CtxEq)] do
    let some c := env.find? n | throwError "Missing declaration {n}"
    unless c.getUsedConstantsAsSet.contains target do throwError "Missing {target} in {n}"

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
  ⟨semantic_receiver, not_derivable trivial⟩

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
  (ctxEq_std_order equation).outPlus prog (Finset.empty_subset D) frame

-- All semantic partial types transfer across this outer equation.
-- The output stoup need not be the one in its derivation.
example (L : LTyR T.parts Γ K) (ε : Fx) :
    (CJudg.reg (𝓔 := eff ℕ) .part L parallel pre ε).SemOrder (fun _ => poolEqRuns ℕ) ↔
      (CJudg.reg (𝓔 := eff ℕ) .part L serial pre ε).SemOrder (fun _ => poolEqRuns ℕ) :=
  semOrder_reg_iff SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16
    (standard_semOrder equation)

private abbrev J (j : CJudg T (eff ℕ)) := j.SemOrder fun _ => poolEqRuns ℕ

example {j : CJudg T (eff ℕ)}
    (d : ExtendedOn (specs ℕ) (eff ℕ) (ax ℕ) (fun _ _ => True) j) : J j :=
  extended_semOrder SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16
    not_blocked specs_valid (eff_actValid ℕ) d

-- A rule set can enable roInv at true without ever using it to
-- justify a typing. Every other typing step then preserves truth.
example : ∀ c a, c ≠ .roInv → a.IsTy → RunOrder.Ref.CStep (specs ℕ).lift (eff ℕ) (ax ℕ) J c a → J a :=
  (typing_steps_iff (fun b c => if b then True else c ≠ .roInv)).mpr (fun h => h rfl)

-- No restriction on how the semantic premises were established,
-- including equations. In partial mode the extra test is automatic.
example {δ : Fx} {c : SSA.Ref.CRuleD16} {r : CTm T Γ (Comp.all Γ) K .reg}
    (s : RunOrder.Ref.CStep (specs ℕ).lift (eff ℕ) (ax ℕ) J c (.reg .part post r pre δ)) :
    J (.reg .part post r pre δ) :=
  standard_typing_step s trivial (fun _ h => by cases h) (fun _ h => h)

example : ¬ Restores parallel start := not_restores

-- Use another equality at the opposite flag. Only this equation's
-- flag must be included in the order.
example (E : Bool → SSA.SC.EqSemRuns T) (h : (E true).InOrder)
    (eq : (CJudg.eqReg (𝓔 := eff ℕ) true post parallel serial pre).SemOrder E) :
    SSA.RunContexts.CtxEq (model ℕ).Mt T.sem (regTy post pre) ∅ (regFill parallel) (regFill serial) :=
  RunContexts.regionEq SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16
    not_blocked (of_inOrder eq (fun _ => h))

-- Semantic truth itself admits outer transfer and cannot be closed
-- under the original invariant step.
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
  let eq := Label.semOrder_context SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16
    not_blocked (standard_semOrder (equationLab (ξ := ξ) L true))
  eq.outPlus prog (Finset.empty_subset D) frame

end Label

-- A single call to the allocation example. The owned world and
-- reservation are empty. The surrounding heap can contain names.
section Allocation

open SSA.Designated

local instance : SepAlg (Part ℕ (Heap ℕ) T.Fml) := NomSepAlg.toSepAlg ℕ

private abbrev valLabel : SSA.Std.sigD16.LTy := .arr (.base .val)
private noncomputable abbrev holes := regHoles (model ℕ) [] valLabel

private noncomputable abbrev invoke (f : Pool.Fill ℕ (model ℕ).sig T.Fml holes) : T.Tr ((model ℕ).lab valLabel) :=
  f PUnit.unit (.unit, .obs ⊤ ∅)

private theorem program :
    Pool.HoledRuns (model ℕ).Mt T.sem (regTy lty7 (Designated.Ref.obsA T [] ⊤ ∅))
      invoke (fun _ => Set.univ) (fun _ => ∅) ∅ (SSA.Std.statePart SepAlg.emp) := by
  refine .hole (ty := regTy lty7 (Designated.Ref.obsA T [] ⊤ ∅)) (k := PUnit.unit) (γ := (.unit, .obs ⊤ ∅))
    (SepAlg.join_emp (SepAlg.emp : Part ℕ (Heap ℕ) T.Fml)) ⟨rfl, rfl⟩
    (show supp ((.unit, .obs ⊤ ∅) : (model ℕ).env [] × Obs) ⊆ ∅ from supp_subset (fun _ _ => rfl))
    ?_ (fun _ => Set.subset_univ _)
  simp only [supp_emp, Finset.Subset.refl]

example (w : Heap ℕ) :
    ∃ O, (model ℕ).Mt.withSched.outPlus (run (St.init (invoke (regFill prog3)).forget)) w = some O ∧
      (model ℕ).Mt.withSched.outPlus (run (St.init (invoke (regFill exit7)).forget)) w = some O := by
  have eq := prog3_ctxEq_order (A := ℕ)
  have frame := SepAlg.join_comm (SepAlg.join_emp w)
  obtain ⟨O, _, yes, _, _⟩ := eq.1.test program (Finset.Subset.refl _) frame
  exact ⟨O, yes, (eq.outPlus program (Finset.Subset.refl _) frame).symm.trans yes⟩

end Allocation
