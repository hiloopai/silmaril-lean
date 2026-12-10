module

public import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Symbolic.Defs
import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Thms
import Silmaril.Cerberus.Bmc.PreexecSmt.Located.Thms
import Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Selected.Thms
import Silmaril.Cerberus.Bmc.CoreCopySmt.Thms
import Silmaril.Cerberus.Bmc.ScalarRfSmt.Thms
import Silmaril.Cerberus.Bmc.CatSmt.Thms
import Silmaril.Cerberus.Bmc.WitnessSmt.Thms

public section
namespace Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Symbolic.Proofs

open Preexec PreexecSmt.FiniteValuations Silmaril.Logic.Smt

variable (p : Profile Unit) (b : Bool)

theorem emits : compile p b = some (query p b) := by
  have loc : PreexecSmt.Located.metadata (p.generated.event (fun _ => 0)) p.spans p.structural.value =
      some p.structural := by
    apply (PreexecSmt.Located.metadata_eq_some_iff ..).mpr
    exact ⟨rfl, rfl, ((PreexecSmt.Located.metadata_eq_some_iff ..).mp (located p 0)).2.2⟩
  unfold compile
  rw [generation]
  change (PreexecSmt.Located.metadata (p.generated.event (fun _ => 0)) p.spans p.structural.value).bind
    (fun m => some (CatSmt.script declarations
      (assertions p.generated.row p.sites b (m.fixed fun _ => b)))) = _
  rw [loc]
  rfl

private theorem old {d : String × Ty} (h : d ∈ WitnessSmt.declarations 2) : d ∈ declarations :=
  List.mem_append_left _ h

private theorem agrees (x : WitnessSmt.Fixed 2) {ρ : Model} {z : Int} (hz : ρ readName = .int z) :
    (inputs p.generated.row x.active).Agrees declarations ρ x.active (p.values z) := by
  have hl := CoreCopySmt.Inputs.literals_agree declarations ρ x.active (p.values z)
  have ev : (Term.var readName).eval declarations ρ = some (.int z) := by
    rw [Term.eval, ite_eq_left (by decide), hz]
  refine ⟨hl.activeEval, ?_, ?_⟩
  · intro i
    refine ⟨i == 1, z, rfl, ev, ?_⟩
    match i with
    | 0 => rfl
    | 1 => rfl
  · intro i
    match i with
    | 0 => exact hl.store 0
    | 1 => exact hl.store 1

private theorem tag_mem : (Selected.tagName 0, Ty.bool) ∈ declarations :=
  List.mem_append_right _ (List.mem_cons_self ..)

private theorem tag_eval {ρ : Model} {c : Bool} (hc : ρ (Selected.tagName 0) = .bool c) :
    (Selected.tagTerm (0 : Fin 1) b).eval declarations ρ = some (.bool (c == b)) := by
  have ev : (Term.var (Selected.tagName 0)).eval declarations ρ = some (.bool c) := by
    rw [Term.eval, ite_eq_left (List.any_eq_true.mpr ⟨_, tag_mem, by simp⟩), hc]
  cases b
  · change (Term.app .not (.cons (.var (Selected.tagName 0)) .nil)).eval declarations ρ = _
    rw [Term.eval, Args.eval, ev]
    cases c <;> rfl
  · exact ev.trans (by cases c <;> rfl)

private theorem split_query (ρ : Model) :
    (query p b).Holds ρ ↔ ρ (Selected.tagName 0) = .bool b ∧
      (∃ z, ρ readName = .int z) ∧
      let x := p.structural.fixed fun _ => b
      (WitnessSmt.script (ScalarRfSmt.gateFixed p.sites x)).Holds ρ ∧
      CoreCopySmt.Holds declarations ρ
        (ScalarRfSmt.rfAssertions p.sites x (inputs p.generated.row x.active)) := by
  rw [query, CatSmt.script_holds_terms]
  dsimp only
  rw [WitnessSmt.script, CatSmt.script_holds_terms]
  constructor
  · rintro ⟨hs, ha⟩
    have ht := hs (Selected.tagName 0, .bool) tag_mem
    have hz := hs (readName, .int) (by decide)
    have tag : ∃ c, ρ (Selected.tagName 0) = .bool c := by
      cases h : ρ (Selected.tagName 0) <;> simp [h, Val.hasSort] at ht ⊢
    obtain ⟨c, hc⟩ := tag
    have he := ha _ (List.mem_cons_self ..)
    rw [tag_eval b hc] at he
    have eq := beq_iff_eq.mp (Val.bool.inj (Option.some.inj he))
    refine ⟨eq ▸ hc, ?_, ⟨fun d hd => hs d (old hd), ?_⟩, ?_⟩
    · cases h : ρ readName <;> simp [h, Val.hasSort] at hz ⊢
    · intro t ht
      rw [← WitnessSmt.eval_assertion_append _ ht extra]
      exact ha t (List.mem_cons_of_mem _ (List.mem_append_left _ ht))
    · exact fun t ht => ha t (List.mem_cons_of_mem _ (List.mem_append_right _ ht))
  · rintro ⟨ht, ⟨z, hz⟩, ⟨hs, hw⟩, hv⟩
    constructor
    · intro d hd
      rcases List.mem_append.mp hd with h | h
      · exact hs d h
      · change d ∈ [(Selected.tagName 0, .bool), (readName, .int)] at h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> simp [ht, hz, Val.hasSort]
    · intro t he
      rcases List.mem_cons.mp he with rfl | h
      · rw [tag_eval b ht, beq_self_eq_true]
      rcases List.mem_append.mp h with h | h
      · rw [declarations, WitnessSmt.eval_assertion_append _ h]
        exact hw t h
      · exact hv t h

private theorem tagged {ρ : Model} {z : Int} {w : WitnessSmt.Choices 2}
    (ht : ρ (Selected.tagName 0) = .bool b) (rep : WitnessSmt.Represents ρ w)
    (pass : WitnessSmt.Passes ((p.metadata z).fixed fun _ => b) w) : p.atInput z b ρ := by
  refine ⟨(Selected.holds_iff _ _).mpr ⟨?_, ?_⟩, ht⟩
  · intro d hd
    change d ∈ [(Selected.tagName 0, .bool)] at hd
    obtain rfl := List.mem_singleton.mp hd
    simp [ht, Val.hasSort]
  · have dec : Selected.decodeTags 1 ρ = fun _ => b := by
      funext i
      simp [Selected.decodeTags, Selected.readBool, ht]
    rw [dec]
    exact (rep.script_holds_iff _).mpr pass

theorem holds_iff (ρ : Model) :
    (query p b).Holds ρ ↔ ∃ z, ρ readName = .int z ∧ p.atInput z b ρ := by
  let x := p.structural.fixed fun _ => b
  rw [split_query]
  constructor
  · rintro ⟨ht, ⟨z, hz⟩, hw, hv⟩
    obtain ⟨_, rep, pass⟩ := WitnessSmt.decode_of_holds hw
    refine ⟨z, hz, tagged p b ht rep ?_⟩
    exact (ScalarRfSmt.passes_iff_gate p.sites x _ (p.values z)).mpr
      ⟨pass, (ScalarRfSmt.rf_holds_iff _ _ (fun _ => old) rep (agrees p x hz)).mp hv⟩
  · rintro ⟨z, hz, hm⟩
    obtain ⟨_, out⟩ := outcome p hm
    obtain ⟨pass, reads⟩ := (ScalarRfSmt.passes_iff_gate p.sites x _ (p.values z)).mp out.passes
    exact ⟨hm.2, ⟨z, hz⟩, (out.represented.script_holds_iff _).mpr pass,
      (ScalarRfSmt.rf_holds_iff _ _ (fun _ => old) out.represented (agrees p x hz)).mpr reads⟩

private theorem fresh (c : Char) (cs : List Char) (hc : c ≠ 'r') : String.ofList (c :: cs) ≠ readName := by
  intro he
  have := congrArg (fun s : String => s.toList.head?) he
  simp [readName, hc] at this

-- Only the existence direction extends a witness with the fresh cell.
theorem sat_value_iff (z : Int) :
    (∃ ρ, (query p b).Holds ρ ∧ ρ readName = .int z) ↔
      (b = true → z = p.input.specifiedInteger) := by
  constructor
  · rintro ⟨ρ, hs, hz⟩
    obtain ⟨z', hz', hm⟩ := (holds_iff p b ρ).mp hs
    cases Val.int.inj (hz'.symm.trans hz)
    exact (sat_iff p z b).mp ⟨ρ, hm⟩
  · intro h
    obtain ⟨ρ, hm, _⟩ := witness p z b h
    obtain ⟨_, out⟩ := outcome p hm
    let τ : Model := fun s => if s = readName then .int z else ρ s
    have tag : τ (Selected.tagName 0) = .bool b := by
      rw [show τ (Selected.tagName 0) = ρ (Selected.tagName 0) from ite_eq_right (fresh 'b' _ (by decide))]
      exact hm.2
    have rep := out.represented.of_agrees (τ := τ) (by
      intro d hd
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
      exact ite_eq_right (fresh 'w' _ (by decide)))
    have hz : τ readName = .int z := by simp [τ]
    exact ⟨τ, (holds_iff p b τ).mpr ⟨z, hz, tagged p b tag rep out.passes⟩, hz⟩

private theorem distinct : (declarations.map Prod.fst).Nodup := by
  rw [declarations, extra, ← List.append_assoc, List.map_append, List.nodup_append]
  refine ⟨Selected.declarations_nodup 2 1, by simp, ?_⟩
  intro a ha c hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
  have eq : c = readName := by simpa using hc
  subst c
  rcases List.mem_append.mp hd with hw | ht
  · obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hw
    exact fresh 'w' _ (by decide)
  · obtain ⟨_, rfl⟩ := List.mem_ofFn.mp ht
    exact fresh 'b' _ (by decide)

private theorem decls : (query p b).decls = declarations := by
  simp [query, CatSmt.script, Script.decls, List.filterMap_append, List.filterMap_map]

theorem wellFormed : (query p b).wellFormed = true := by
  have nd (xs : List String) (h : xs.Nodup) : Script.wellFormed.nodup xs = true := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      obtain ⟨ha, hs⟩ := List.nodup_cons.mp h
      simp [Script.wellFormed.nodup, ha, ih hs]
  have order (Γ : List (String × Ty)) (ts : List Term) :
      Script.wellFormed.go false (CatSmt.script Γ ts).cmds = true := by
    induction Γ with
    | nil => induction ts with
      | nil => rfl
      | cons _ _ ih => exact ih
    | cons _ _ ih => exact ih
  unfold Script.wellFormed
  rw [decls, nd _ distinct, query, order]
  rfl

private theorem default_cell {d : String × Ty} (hd : d ∈ declarations) :
    (query p b).defaultModel d.1 = d.2.default := by
  have lookup {Γ : List (String × Ty)} (hn : (Γ.map Prod.fst).Nodup) (hm : d ∈ Γ) :
      Γ.lookup d.1 = some d.2 := by
    induction Γ with
    | nil => contradiction
    | cons a Γ ih =>
      obtain ⟨ha, hs⟩ := List.nodup_cons.mp hn
      rcases List.mem_cons.mp hm with rfl | hm
      · simp [List.lookup]
      · have ne : d.1 ≠ a.1 := fun eq => ha (eq ▸ List.mem_map_of_mem hm)
        simp [List.lookup, show (d.1 == a.1) = false by simp [ne], ih hs hm]
  simp [Script.defaultModel, decls, lookup distinct hd]

theorem wellSorted : (query p b).wellSorted = true := by
  let ρ := (query p b).defaultModel
  let w : WitnessSmt.Choices 2 := ⟨fun _ => 0, fun _ => 0⟩
  have zero (i : Fin 4) : ρ (WitnessSmt.name i.val) = .int 0 :=
    default_cell p b (d := (_, .int)) (old (List.mem_ofFn.mpr ⟨i, rfl⟩))
  have rep : WitnessSmt.Represents ρ w :=
    ⟨fun i => zero ⟨i.val, by omega⟩, fun i => zero ⟨2+i.val, by omega⟩⟩
  have tag : ρ (Selected.tagName 0) = .bool false := default_cell p b tag_mem
  have read : ρ readName = .int 0 := default_cell p b (d := (readName, .int)) (by decide)
  let x := p.structural.fixed fun _ => b
  have ha : (query p b).asserts = assertions p.generated.row p.sites b x := by
    simp [query, x, CatSmt.script, Script.asserts, List.filterMap_append, List.filterMap_map]
  unfold Script.wellSorted
  rw [ha, decls]
  apply List.all_eq_true.mpr
  intro t ht
  rcases List.mem_cons.mp ht with rfl | h
  · rw [tag_eval b tag]
  rcases List.mem_append.mp h with h | h
  · obtain ⟨c, hc⟩ := WitnessSmt.eval_assertion_bool _ rep.wellTyped rep h
    rw [declarations, WitnessSmt.eval_assertion_append _ h, hc]
  · obtain ⟨r, _, hs⟩ := List.mem_flatMap.mp h
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hs
    rw [ScalarRfSmt.eval_selected _ _ (fun _ => old) rep (agrees p x read)]

end Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Symbolic.Proofs
