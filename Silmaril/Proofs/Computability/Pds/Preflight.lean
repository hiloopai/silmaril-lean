module

public import Silmaril.Computability.Pds.Preflight.Defs
public import Silmaril.Computability.Pds.Clause.Thms
public import Silmaril.Computability.Pds.Pack.Thms
public import Silmaril.Computability.Pds.Wire.Thms
public import Silmaril.Computability.Pds.ListStage.Thms
public import Silmaril.Computability.Pds.Raw.Thms
public import Silmaril.Proofs.Computability.Pds.Final

public section

namespace Silmaril.Proofs.Computability.Pds.Preflight

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Grammar
open Silmaril.Computability.Pds.Clause
open Silmaril.Computability.Pds.Table
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Wire
open Silmaril.Computability.Pds.ListStage (Stmt.relabel Cfg.mapLabel Extends)
open Silmaril.Computability.Pds.Preflight
open Turing

/-! ## The validator's side -/

section Machine

variable (D : Downstream)

/-- The validator on the preflight's labels, halting at every downstream label. -/
def vLeft : QLbl ⊕ D.Λ → TM2.Stmt alph (QLbl ⊕ D.Λ) St
  | .inl l => Stmt.relabel Sum.inl (clProgram l)
  | .inr _ => .halt

theorem vLeft_extends : Extends clProgram (vLeft D) Sum.inl := fun _ => rfl

/-- Away from the success label, one preflight transition is one validator transition. -/
theorem step_vcfg {l : QLbl} (hl : l ≠ accLabel) (v : St) (S : ∀ k, List (alph k)) :
    TM2.step (preProgram D) (vcfg D ⟨some l, v, S⟩) =
      (TM2.step clProgram ⟨some l, v, S⟩).map (vcfg D) := by
  have h1 : preProgram D (.inl l) = extStmt D.Δ (vLeft D (.inl l)) := by
    simp [preProgram, hl, vLeft]
  have h2 := Wire.step_extCfg (M := vLeft D) h1 v S (noExt D)
  have h3 := ListStage.step_relabel (vLeft_extends D) (⟨some l, v, S⟩ : TM2.Cfg alph QLbl St)
  change TM2.step (preProgram D) (extCfg (noExt D) ⟨some (.inl l), v, S⟩) = _
  rw [h2]
  change (TM2.step (vLeft D) (Cfg.mapLabel Sum.inl ⟨some l, v, S⟩)).map _ = _
  rw [h3, Option.map_map]
  rfl

/-- The validator's success transition: `acceptStmt`. -/
theorem step_acc (v : St) (S : ∀ k, List (alph k)) :
    TM2.step clProgram ⟨some accLabel, v, S⟩ = some ⟨none, .accept, S⟩ := rfl

/-- **The splice**: at the success label the preflight enters the downstream machine instead,
on the same stacks, in one transition. -/
theorem step_splice (v : St) (S : ∀ k, List (alph k)) :
    TM2.step (preProgram D) (vcfg D ⟨some accLabel, v, S⟩) =
      some (dcfg D (extCfg (noExt D) ⟨some D.entry, .start, S⟩)) := by
  change some (TM2.stepAux (preProgram D (.inl accLabel)) v (extStk S (noExt D))) = _
  simp only [preProgram, ↓reduceIte]
  rfl

/-- **Validator runs carry over exactly**, as long as they do not end in the success halt. -/
theorem runs_vcfg : ∀ (k : Nat) (c c' : TM2.Cfg alph QLbl St),
    runSteps clProgram k c = some c' → (∀ S, c' ≠ ⟨none, .accept, S⟩) →
      runSteps (preProgram D) k (vcfg D c) = some (vcfg D c')
  | 0, c, c', h, _ => by
    cases (Option.some.inj h : c = c')
    rfl
  | k + 1, ⟨none, v, S⟩, c', h, _ => by
    rw [runSteps_succ] at h
    cases h
  | k + 1, ⟨some l, v, S⟩, c', h, hout => by
    rw [runSteps_succ] at h
    by_cases hl : l = accLabel
    · subst hl
      rw [step_acc] at h
      cases k with
      | zero => exact absurd (Option.some.inj h).symm (hout S)
      | succ k =>
        rw [Option.bind_some, runSteps_succ] at h
        cases h
    · rw [runSteps_succ, step_vcfg D hl]
      cases hs : TM2.step clProgram ⟨some l, v, S⟩ with
      | none => rw [hs] at h; cases h
      | some d =>
        rw [hs] at h
        exact runs_vcfg k d c' h hout

theorem downstream_extends : Extends D.m (preProgram D) Sum.inr := fun _ => rfl

/-- **Downstream runs carry over exactly.** -/
theorem runs_dcfg (k : Nat) (c : TM2.Cfg (extAlph alph D.Δ) D.Λ St) :
    runSteps (preProgram D) k (dcfg D c) = (runSteps D.m k c).map (dcfg D) :=
  ListStage.runSteps_relabel (downstream_extends D) k c

theorem initList_preflight (bs : List Bool) :
    Turing.initList (preflight D) bs = vcfg D (cfg .start (.lst .states .l1) bs [] noCtr) := by
  show TM2.Cfg.mk (some (Sum.inl (QLbl.lst .states .l1) : QLbl ⊕ D.Λ)) St.start ((Turing.initList (preflight D) bs).stk) = _
  refine congrArg (TM2.Cfg.mk (some (Sum.inl (QLbl.lst .states .l1) : QLbl ⊕ D.Λ)) St.start) ?_
  funext k
  rcases k with (k | d)
  · cases k with
    | inp => rfl
    | out =>
      simp [Turing.initList, preflight, extStk]
      rfl
    | ctr d =>
      simp [Turing.initList, preflight, extStk]
      rfl
  · simp [Turing.initList, preflight, extStk, noExt]

end Machine

/-! ## Determinism of halting runs -/

theorem halted_det {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    {M : Λ → TM2.Stmt Γ Λ σ} :
    ∀ (k k' : Nat) (c h h' : TM2.Cfg Γ Λ σ), runSteps M k c = some h → Halted M h →
      runSteps M k' c = some h' → Halted M h' → k = k'
  | 0, 0, _, _, _, _, _, _, _ => rfl
  | 0, k' + 1, c, h, h', e, hh, e', _ => by
    cases (Option.some.inj e : c = h)
    rw [runSteps_succ, show TM2.step M c = none from hh] at e'
    cases e'
  | k + 1, 0, c, h, h', e, _, e', hh' => by
    cases (Option.some.inj e' : c = h')
    rw [runSteps_succ, show TM2.step M c = none from hh'] at e
    cases e
  | k + 1, k' + 1, c, h, h', e, hh, e', hh' => by
    rw [runSteps_succ] at e e'
    cases hs : TM2.step M c with
    | none => rw [hs] at e; cases e
    | some d =>
      rw [hs] at e e'
      exact congrArg (· + 1) (halted_det k k' d h h' e hh e' hh')

/-! ## The validator's language is the raw one -/

theorem toTarget_injective : Function.Injective toTarget := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  simp only [toTarget, Target.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem toRule_injective : Function.Injective toRule := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  simp only [toRule, Rule.mk.injEq] at h
  obtain ⟨rfl, rfl, h⟩ := h
  rw [List.map_injective_iff.mpr toTarget_injective h]

theorem toEdge_injective : Function.Injective toEdge := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  simp only [toEdge, Saturation.Edge.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

theorem toQuery_injective : Function.Injective toQuery := by
  rintro ⟨a1, a2, a3, a4, a5, a6, a7⟩ ⟨b1, b2, b3, b4, b5, b6, b7⟩ h
  simp only [toQuery, Query.mk.injEq] at h
  obtain ⟨rfl, rfl, h3, h4, rfl, rfl, rfl⟩ := h
  rw [List.map_injective_iff.mpr toRule_injective h3, List.map_injective_iff.mpr toEdge_injective h4]

/-- **The validator accepts exactly the raw strings that decode to a valid query.** -/
theorem clLang_iff_rawQuery (bs : List Bool) :
    clLang bs = true ↔ ∃ q, Raw.rawQuery bs = some q ∧ Checker.valid q = true := by
  constructor
  · intro h
    obtain ⟨t, ht, hv⟩ := (clLang_valid bs).mp h
    have hb := (fQuery_valid_of readsQuery_cl).sound t bs [] ht
    obtain ⟨t', ht', hq⟩ :=
      (specQuery_decQuery (encQuery (toQuery t)) (toQuery t)).mpr (decQuery_encQuery _)
    cases toQuery_injective hq
    have hb' := (fQuery_valid_of readsQuery_cl).sound t _ [] ht'
    refine ⟨toQuery t, ?_, hv⟩
    rw [hb, ← hb', Raw.rawQuery_encQuery]
  · rintro ⟨q, hq, hv⟩
    rw [Pack.rawQuery_bits hq]
    exact (clLang_tokensBits_valid _).mpr ⟨q, decQuery_encQuery q, hv⟩

theorem clLang_false_of_none {bs : List Bool} (h : Raw.rawQuery bs = none) : clLang bs = false := by
  cases hc : clLang bs
  · rfl
  · obtain ⟨q, hq, _⟩ := (clLang_iff_rawQuery bs).mp hc
    rw [h] at hq
    cases hq

theorem clLang_false_of_invalid {bs : List Bool} {q : Query} (h : Raw.rawQuery bs = some q)
    (hv : Checker.valid q = false) : clLang bs = false := by
  cases hc : clLang bs
  · rfl
  · obtain ⟨q', hq', hv'⟩ := (clLang_iff_rawQuery bs).mp hc
    rw [h] at hq'
    cases hq'
    rw [hv] at hv'
    cases hv'

/-! ## The preflight's runs -/

section Runs

variable (D : Downstream)

/-- The validator's initial configuration. -/
abbrev vStart (bs : List Bool) : TM2.Cfg alph QLbl St := cfg .start (.lst .states .l1) bs [] noCtr

theorem halted_l {c : TM2.Cfg alph QLbl St} (h : Halted clProgram c) : c.l = none := by
  rcases c with ⟨l, v, S⟩
  cases l with
  | none => rfl
  | some l => exact absurd h (by simp [Halted, TM2.step])

/-- **Rejection is unchanged.** Whenever the validator rejects, the preflight halts in the
same configuration, the downstream stacks untouched, after the same number of transitions. -/
theorem preflight_reject (bs : List Bool) (h : clLang bs = false) :
    ∃ (j : Nat) (c : TM2.Cfg alph QLbl St), j ≤ clBound bs.length ∧
      runSteps clProgram j (vStart bs) = some c ∧ Halted clProgram c ∧ accepts c = false ∧
      runSteps (preProgram D) j (Turing.initList (preflight D) bs) = some (vcfg D c) ∧
      Halted (preProgram D) (vcfg D c) := by
  obtain ⟨j, c, hj, hrun, hhalt, hiff, -⟩ := clReader_decides bs
  have hacc : accepts c = false := by
    cases ha : accepts c
    · rfl
    · rw [hiff.mp ha] at h; cases h
  refine ⟨j, c, hj, hrun, hhalt, hacc, ?_, ?_⟩
  · rw [initList_preflight]
    refine runs_vcfg D j _ c hrun fun S hc => ?_
    rw [hc] at hacc
    cases hacc
  · show TM2.step (preProgram D) ⟨(c.l).map Sum.inl, c.var, _⟩ = none
    rw [halted_l hhalt]
    rfl

/-- On a valid input the validator reaches its success label, running, with the encoding
restored and every counter clear. -/
theorem reaches_acc {bs : List Bool} (h : clLang bs = true) :
    ∃ j, runSteps clProgram j (vStart bs) = some (cfg .start accLabel bs [] noCtr) := by
  obtain ⟨t, ht, -⟩ := (clLang_valid bs).mp h
  obtain ⟨j2, c, -, hrun, hfmt, -⟩ := clPassAll ht
  have hc := hfmt h
  subst hc
  have := RunsTo.trans (Proofs.Computability.Pds.Clause.clEnter ht) hrun
  rw [Proofs.Computability.Pds.Table.loc_noCtr] at this
  exact ⟨_, this⟩

/-- **The handover, with the exact count.** If the validator accepts after exactly `j`
transitions, the preflight is at the downstream machine's entry after exactly `j`, with the
bits restored on the shared input stack, the echo, every counter and every downstream stack
empty. -/
theorem preflight_enter {bs : List Bool} {j : Nat}
    (h : runSteps clProgram j (vStart bs) = some (hlt .accept bs [] noCtr)) :
    runSteps (preProgram D) j (Turing.initList (preflight D) bs) = some (dcfg D (entryCfg D bs)) := by
  have hH : Halted clProgram (hlt .accept bs [] noCtr : TM2.Cfg alph QLbl St) := rfl
  have hlang : clLang bs = true := by
    obtain ⟨j', c, -, hrun', hhalt', hiff, -⟩ := clReader_decides bs
    cases halted_det j j' _ _ _ h hH hrun' hhalt'
    rw [h] at hrun'
    cases hrun'
    exact hiff.mp rfl
  obtain ⟨j0, hj0⟩ := reaches_acc hlang
  have hv : runSteps clProgram (j0 + 1) (vStart bs) = some (hlt .accept bs [] noCtr) :=
    RunsTo.trans hj0 (RunsTo.one (step_acc _ _))
  cases halted_det j (j0 + 1) _ _ _ h hH hv hH
  rw [initList_preflight]
  have hpre := runs_vcfg D j0 _ _ hj0 (fun S hc => by cases hc)
  exact RunsTo.trans hpre (RunsTo.one (step_splice D _ _))

/-- **On a valid input**: within the validator's bound, the validator accepts and the preflight
is at the downstream entry, after the same number of transitions. -/
theorem preflight_valid {bs : List Bool} (h : clLang bs = true) :
    ∃ j, j ≤ clBound bs.length ∧
      runSteps clProgram j (vStart bs) = some (hlt .accept bs [] noCtr) ∧
      runSteps (preProgram D) j (Turing.initList (preflight D) bs) =
        some (dcfg D (entryCfg D bs)) := by
  obtain ⟨j, hj, hrun⟩ := clReady h
  exact ⟨j, hj, hrun, preflight_enter D hrun⟩

/-- After the handover the downstream machine runs exactly as it would on its own. -/
theorem preflight_then {bs : List Bool} {j k : Nat} {c' : TM2.Cfg (extAlph alph D.Δ) D.Λ St}
    (h : runSteps (preProgram D) j (Turing.initList (preflight D) bs) =
      some (dcfg D (entryCfg D bs)))
    (hd : runSteps D.m k (entryCfg D bs) = some c') :
    runSteps (preProgram D) (j + k) (Turing.initList (preflight D) bs) = some (dcfg D c') :=
  RunsTo.trans h (by rw [RunsTo, runs_dcfg, hd]; rfl)

end Runs

/-! ## The packer, after the validator -/

theorem entryCfg_packDown (bs : List Bool) :
    entryCfg packDown bs = Pack.pcfg .start Pack.packEntry bs [] noCtr Pack.noRec := rfl

theorem preflight_pack {bs : List Bool} {q : Query} (h : Raw.rawQuery bs = some q)
    (hv : Checker.valid q = true) :
    ∃ j, j ≤ clBound bs.length ∧
      runSteps clProgram j (vStart bs) = some (hlt .accept bs [] noCtr) ∧
      runSteps (preProgram packDown)
          (j + (Pack.packCost q.states q.letters + Pack.ruleCost (q.rules.map Pack.ruleTuple)
            + Pack.edgesCost (q.edges.map Pack.edgeTuple)))
          (Turing.initList (preflight packDown) bs) =
        some (dcfg packDown (Pack.pcfg .start (.q (.lst .final .l1))
          (tokensBits (Pack.finalTailToks q)) [] noCtr (Pack.recs4 q.states q.letters q.rules q.edges))) := by
  obtain ⟨j, hj, hrun, hpre⟩ := preflight_valid packDown ((clLang_iff_rawQuery bs).mpr ⟨q, h, hv⟩)
  exact ⟨j, hj, hrun, preflight_then packDown hpre (Pack.pack4_rawQuery h)⟩

end Silmaril.Proofs.Computability.Pds.Preflight

end
