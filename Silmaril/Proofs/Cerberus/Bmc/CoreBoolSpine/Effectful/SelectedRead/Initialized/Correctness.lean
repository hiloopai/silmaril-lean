module

public import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Defs
import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Thms
import Silmaril.Cerberus.Bmc.InitializedPointerEnv.Thms
import Silmaril.Cerberus.Bmc.PreexecSmt.Located.Thms
import Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Selected.Thms
import Silmaril.Cerberus.Bmc.WitnessSmt.Thms
import Silmaril.Cerberus.Bmc.BaseWitness.Thms
import Silmaril.Cerberus.Bmc.PreexecSmt.Thms

public section
namespace Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Proofs

open Core Core.Dynamics Preexec PreexecCat InitializedPointers
open PreexecSmt.FiniteValuations Silmaril.Logic.Smt

variable {a : Type} (p : Profile a)

theorem generation :
    ScalarParamInit.generate (parameter p.binder) p.input (bindings [p.flag]) p.source.expr deps =
      some p.generated := by
  have hg : CoreGuard.produce (M := Codec.wireModel) (bindings [p.flag])
      (.mk p.guardAnn .boolean (.sym p.flag)) = some (fun v => v 0) := by
    simp [CoreGuard.produce, CoreGuard.certify, bindings]
    split <;> simp_all
    rename_i g h
    rw [ite_eq_left rfl] at h
    exact (Option.some.inj h).symm
  have ht : ScopedBody.certify (bindings [p.flag]) [] p.source.expr =
      .ok ⟨.binary (some (fun v => v 0)) .terminal .terminal, .branch hg .action .pure⟩ := by
    simp only [Profile.source, Source.expr, ScopedBody.certify]
    split
    · rename_i h
      rw [hg] at h
      contradiction
    · rename_i g h
      rw [hg] at h
      cases h
      rfl
  simp only [ScalarParamInit.generate, CoreOccurrenceIds.generate, CoreActionMetadata.generate,
    ScopedBody.lowerPreexec, ht]
  simp only [Source.expr, CoreActionMetadata.occurrences,
    CoreAdapter.lowerPreexec, CoreAdapter.lower, CoreAdapter.certify, Source.load, Profile.source]
  rfl

theorem located (z : Int) :
    PreexecSmt.Located.metadata (p.generated.event (fun _ => 0)) p.spans (p.metadata z).value =
      some (p.metadata z) := by
  apply (PreexecSmt.Located.metadata_eq_some_iff ..).mpr
  refine ⟨rfl, rfl, ?_⟩
  have hs (i : Fin 2) : p.spans i = p.generated.row.span := by
    match i with
    | 0 => rfl
    | 1 =>
      change SameLoc.Span.mk p.input.base ⟨p.input.base.index + (↑p.target.bytes - 1)⟩ =
        ⟨p.input.base, ⟨p.input.base.index + ↑p.input.byteSize - 1⟩⟩
      rw [p.width, ← Int.add_sub_assoc]
  have inside : p.generated.row.span.contains p.generated.row.span.base := by
    change p.input.base.index ≤ p.input.base.index ∧
      p.input.base.index ≤ p.input.base.index + ↑p.input.byteSize - 1
    have := p.input.size_pos
    omega
  intro i j
  change Fin 2 at i j
  rw [hs i, hs j]
  refine ⟨fun _ => iff_of_true rfl rfl, fun _ => iff_of_true rfl (.inl inside),
    fun _ => iff_of_true rfl inside, fun _ => iff_of_true rfl inside, fun h => (h ?_).elim⟩
  match i, j with
  | 0, 0 => exact .inr (.inl ⟨rfl, rfl⟩)
  | 0, 1 => exact .inr (.inr (.inl ⟨rfl, rfl⟩))
  | 1, 0 => exact .inr (.inr (.inr ⟨rfl, rfl⟩))
  | 1, 1 => exact .inl ⟨rfl, rfl⟩

private theorem value_iff (z : Int) :
    (p.metadata z).value.readEqIndexed (1 : Fin 2) (0 : Fin 2) = true ↔ z = p.input.specifiedInteger := by
  let site : ScalarRfSmt.Site := ⟨.int, p.input.base.index, p.target.lo, p.target.hi⟩
  change (decide (site = site ∧ p.target.lo ≤ p.target.hi) &&
    (decide (p.target.lo ≤ z ∧ z ≤ p.target.hi) && z == p.input.specifiedInteger)) = true ↔ _
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨fun h => h.2.2, fun h => ⟨⟨trivial, p.target.ordered⟩, h.symm ▸ p.bounded, h⟩⟩

theorem passes (z : Int) (b : Bool) (h : b = true → z = p.input.specifiedInteger) :
    WitnessSmt.Passes ((p.metadata z).fixed fun _ => b) choices := by
  refine ⟨(BaseWitness.check_iff ..).mpr ?_, [true, true, true, true, true], ?_, rfl⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro r hr
      change Fin 2 at r
      match r with
      | 0 => exact absurd hr.1 Bool.false_ne_true
      | 1 =>
        have hb : b = true := by cases b <;> first | rfl | exact absurd hr.2 Bool.false_ne_true
        exact ⟨rfl, rfl, (value_iff p z).mpr (h hb), rfl⟩
    · intro i j hij
      change Fin 2 at i j
      match i, j with
      | 0, 0 => exact (hij.2.2.2.2.1 rfl).elim
      | 1, _ => exact absurd hij.1 Bool.false_ne_true
      | 0, 1 => exact absurd hij.2.1 Bool.false_ne_true
    · intro i
      change Fin 2 at i
      match i with
      | 0 => exact (rfl : (0 : Int) = 0)
      | 1 => exact (by decide : (0 : Int) < 1)
  · cases b <;> rfl

private theorem decoded {b : Bool} {ρ : Model} (ht : ρ (Selected.tagName 0) = .bool b) :
    Selected.decodeTags 1 ρ = fun _ => b := by
  funext i
  simp [Selected.decodeTags, Selected.readBool, ht]

theorem sourceFacts (file : Program) (fuel : Nat) {b : Bool} {ρ : Model}
    (ht : ρ (Selected.tagName 0) = .bool b) : SourceFacts p file (fuel + 1) b ρ := by
  obtain ⟨r, hr⟩ := SelectedRead.succeeds p.source deps
  have he : (p.env b).lookup p.flag = some (boolean b) := Map.lookup_insert _ _ _
  have hp : InitializedPointerEnv.snapshot (p.env b) p.ptr.key =
      some (.objectPointer (initializerFields p.generated.row)) := by
    rw [p.same, InitializedPointerEnv.snapshot_iff]
    exact (Map.lookup_insert_of_key_ne _ _ p.distinct).trans (Map.lookup_insert _ _ _)
  obtain ⟨proj, rows, _, unique, _⟩ := ScalarParamInit.generate_exact _ _ _ _ _ _ (generation p)
  refine ⟨⟨r, hr, SelectedRead.readout hr file _ fuel he ht⟩, proj, rows, rfl, rfl, unique,
    rfl, rfl, decoded ht, ?_, rfl, ?_, ?_⟩
  · rw [decoded ht]
    cases b <;> rfl
  · simp only [resolve, hp, Profile.cell]
  · have ev := (InitializedPointerEnv.eval_symbol_iff _ _ file fuel _).mpr hp
    simp only [InitializedPointerEnv.symbolOperand, evalUpdate] at ev ⊢
    exact ev

private theorem must_select {z : Int} {w : WitnessSmt.Choices 2}
    (h : WitnessSmt.Passes ((p.metadata z).fixed fun _ => true) w) :
    w.rf 1 = 0 ∧ z = p.input.specifiedInteger := by
  have read := ((BaseWitness.check_iff ..).mp h.1).1 (1 : Fin 2) ⟨rfl, rfl⟩
  change ((p.metadata z).event (w.rf 1)).form.kind.isWrite = true ∧
    _ ∧ (p.metadata z).value.Allows (1 : Fin 2) (w.rf 1) ∧ _ at read
  have hw : w.rf 1 = 0 := by
    have kind := read.1
    match hrf : w.rf 1 with
    | 0 => rfl
    | 1 => rw [hrf] at kind; exact absurd kind Bool.false_ne_true
  have allows := read.2.2.1
  rw [hw] at allows
  exact ⟨hw, (value_iff p z).mp allows⟩

private theorem edge (z : Int) (b : Bool) (w : WitnessSmt.Choices 2)
    (hw : b = true → w.rf 1 = 0) (i j : Fin 2) :
    let x := (p.metadata z).fixed (fun _ => b)
    ((x.witness w).rf.guard x.active) i j = true ↔ b = true ∧ i = 0 ∧ j = 1 := by
  match j with
  | 0 =>
    change (_ && false) = true ↔ _
    simp
  | 1 =>
    cases b
    · change (_ && false && _) = true ↔ _
      simp
    · have ha : ((p.metadata z).fixed fun _ => true).active i = true := by
        match i with
        | 0 => rfl
        | 1 => rfl
      change (((p.metadata z).fixed fun _ => true).active i && true && (w.rf 1 == i)) = true ↔ _
      rw [ha, hw rfl]
      change ((0 : Fin 2) == i) = true ↔ true = true ∧ i = 0 ∧ (1 : Fin 2) = 1
      simp only [beq_iff_eq, true_and, and_true]
      exact eq_comm

theorem outcome {z : Int} {b : Bool} {ρ : Model} (h : p.atInput z b ρ) :
    ∃ hr : @WitnessSmt.InRange 2 ρ, Outcome p z b ρ (WitnessSmt.decode ρ hr) := by
  have fixed := ((Selected.holds_iff _ _).mp h.1).2
  rw [decoded h.2] at fixed
  obtain ⟨hr, rep, pass⟩ := WitnessSmt.decode_of_holds fixed
  have clock := ((BaseWitness.check_iff ..).mp pass.1).2.2
  have sel : b = true → (WitnessSmt.decode ρ hr).rf (1 : Fin 2) = (0 : Fin 2) ∧
      z = p.input.specifiedInteger := by
    rintro rfl
    exact must_select p pass
  exact ⟨hr, rep, pass, ⟨clock (0 : Fin 2), clock (1 : Fin 2)⟩, sel,
    edge p z b _ (fun hb => (sel hb).1),
    fun display => PreexecSmt.checked_of_passes _ _ rfl _ display pass⟩

theorem witness (z : Int) (b : Bool) (h : b = true → z = p.input.specifiedInteger) :
    ∃ ρ, p.atInput z b ρ ∧ ∃ hr : @WitnessSmt.InRange 2 ρ, WitnessSmt.decode ρ hr = choices := by
  have rep := WitnessSmt.encode_represents choices
  have fixed := (rep.script_holds_iff _).mpr (passes p z b h)
  obtain ⟨sat, _, agrees⟩ := Selected.extend (p.metadata z) (v := fun _ => b) fixed
  have idx (j : Nat) : WitnessSmt.nameIndex (Selected.tagName j) = j := by
    simp [WitnessSmt.nameIndex, Selected.tagName, Nat.ofDigitChars_ten_toDigits]
  have hm : p.atInput z b (Selected.encodeTags (WitnessSmt.encode choices) (fun _ : Fin 1 => b)) :=
    ⟨sat, by simp [Selected.encodeTags, idx]⟩
  obtain ⟨hr, out⟩ := outcome p hm
  exact ⟨_, hm, hr, out.represented.unique (rep.of_agrees agrees)⟩

theorem sat_iff (z : Int) (b : Bool) :
    (∃ ρ, p.atInput z b ρ) ↔ (b = true → z = p.input.specifiedInteger) := by
  constructor
  · rintro ⟨ρ, hm⟩ hb
    obtain ⟨_, out⟩ := outcome p hm
    exact (out.selected hb).2
  · intro h
    obtain ⟨ρ, hm, _⟩ := witness p z b h
    exact ⟨ρ, hm⟩

theorem active_witness (file : Program) (fuel : Nat) :
    ∃ ρ, p.atInput p.input.specifiedInteger true ρ ∧ SourceFacts p file (fuel + 1) true ρ ∧
      ∃ hr : @WitnessSmt.InRange 2 ρ, WitnessSmt.decode ρ hr = choices ∧
        Outcome p p.input.specifiedInteger true ρ (WitnessSmt.decode ρ hr) := by
  obtain ⟨ρ, hm, hr, hw⟩ := witness p p.input.specifiedInteger true (fun _ => rfl)
  obtain ⟨_, out⟩ := outcome p hm
  exact ⟨ρ, hm, sourceFacts p file fuel hm.2, hr, hw, out⟩

end Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Proofs
