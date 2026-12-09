module

public import Silmaril.Cerberus.Bmc.InitializedCandidate.Defs
import Silmaril.Cerberus.Bmc.DirectScalarCandidate.Thms
import Silmaril.Cerberus.Bmc.PreexecCat.Thms
import Silmaril.Cerberus.Bmc.ScalarRfScript.Thms
import Silmaril.Cerberus.Bmc.CoreCopySmt.Thms
import Silmaril.Cerberus.Bmc.BaseWitness.Thms

@[expose] public section

namespace Silmaril.Proofs.Cerberus.Bmc.InitializedCandidate

open Silmaril.Cerberus Core
open Bmc Bmc.CoreVariadic Bmc.Preexec Bmc.PreexecCat Bmc.InitializedCandidate
open Silmaril.Logic.Smt

variable {σ : Type} {M : MemoryModel} {a : Type} {param : ScalarParamInit.Parameter}
  {input : ScalarParamInit.ScalarInputs param} {keys : CoreDirectData.InputKeys} {e : E M a}

private theorem idOf_ne_zero {p : CoreAdapter.Path} {n : Nat} (h : CoreOccurrenceIds.idOf p = some n) : n ≠ 0 := by
  induction p generalizing n with
  | nil =>
    have he : (1 : Nat) = n := Option.some.inj h
    omega
  | cons k ps ih =>
    by_cases hk : k < 2
    · obtain ⟨j, hj, he⟩ := Option.map_eq_some_iff.mp (by simpa [CoreOccurrenceIds.idOf, hk] using h)
      have hn := ih hj
      change 2 * j + k = n at he
      intro hz
      rw [hz] at he
      have hpos : 0 < 2 * j + k :=
        Nat.lt_of_lt_of_le (Nat.mul_pos (by decide) (Nat.zero_lt_of_ne_zero hn)) (Nat.le_add_right _ _)
      exact Nat.ne_of_gt hpos he
    · simp [CoreOccurrenceIds.idOf, hk] at h

private theorem rows_ne_zero {os : List (Occurrence M a)} {rs : List Row} (h : List.Forall₂ RowMatches os rs) :
    ∀ r ∈ rs, r.2.id ≠ ScalarParamInit.initId := by
  induction h with
  | nil => simp
  | @cons o r _ _ hr _ ih =>
    intro row hm
    rcases List.mem_cons.mp hm with rfl | hm
    · have hi : pathId o.1 = row.2.id := Option.some.inj hr.2.1
      rw [← hi]
      exact idOf_ne_zero (pathId_encoding o.1)
    · exact ih row hm

theorem body_ids_fresh (p : Profile σ param input keys e) : ScalarParamInit.initId ∉ ids p.body.metadata.preexec := by
  intro h
  obtain ⟨a, ha, he⟩ := List.mem_map.mp h
  have hm : (a.id, a.polarity) ∈ p.body.metadata.rows.map (CoreActionMetadata.Entry.signature ∘ Prod.snd) :=
    p.body.metadata.aligned.symm ▸ List.mem_map_of_mem ha
  obtain ⟨r, hr, hv⟩ := List.mem_map.mp hm
  have hid : r.2.id = ScalarParamInit.initId := (congrArg Prod.fst hv).trans he
  exact rows_ne_zero (generate_direct_exact _ _ _ p.body.checked).2.1.rows r hr hid

theorem carrier (p : Profile σ param input keys e) :
    p.metadata.preexec.initialActions = [p.row.action] ∧
    ids p.metadata.preexec = ScalarParamInit.initId :: ids p.body.metadata.preexec ∧
    idsUnique p.metadata.preexec := by
  have hn := (source_carrier p.body.generated.val.body.plan (CoreDirectData.candidates p.body.generated.val.data)).1
  refine ⟨?_, rfl, List.nodup_cons.mpr ⟨body_ids_fresh p, p.body.generated.property⟩⟩
  change p.row.action :: p.body.generated.val.preexec.initialActions = [p.row.action]
  rw [show p.body.generated.val.preexec.initialActions = [] from hn]

theorem lift_active (p : Profile σ param input keys e) (v : σ) (i : Vertex p.body.metadata.preexec) :
    activeB p.metadata.preexec v (actionId p.metadata.preexec (p.lift i)) =
      activeB p.body.metadata.preexec v (actionId p.body.metadata.preexec i) := by
  have hf : actionId p.body.metadata.preexec i ≠ ScalarParamInit.initId :=
    fun h => body_ids_fresh p (h ▸ actionId_mem p.body.metadata.preexec i)
  rw [show actionId p.metadata.preexec (p.lift i) = actionId p.body.metadata.preexec i from rfl]
  change ((p.row.action :: allActions p.body.metadata.preexec).any _) = _
  simp [activeB, ScalarParamInit.Row.action, ScalarParamInit.Row.entry, beq_eq_decide, Ne.symm hf]

theorem no_init_copy (p : Profile σ param input keys e) (q : Vertex p.metadata.preexec × Vertex p.metadata.preexec)
    (h : q ∈ p.table.pairs) : q.1 ≠ p.init ∧ q.2 ≠ p.init := by
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp h
  exact ⟨fun h => Nat.noConfusion (congrArg Fin.val h), fun h => Nat.noConfusion (congrArg Fin.val h)⟩

theorem ordinary_store_coverage (p : Profile σ param input keys e) (r : Vertex p.metadata.preexec)
    (hr : r ≠ p.init) (hk : (p.metadata.entry r).form.kind = .store) :
    ∃ l, (l, r) ∈ p.table.pairs := by
  refine Fin.cases ?_ (fun i => ?_) r hr hk
  · intro h _
    exact (h rfl).elim
  · intro _ h
    obtain ⟨l, hl, _⟩ := p.body.store_coverage i h
    exact ⟨p.lift l, List.mem_map_of_mem hl⟩

private theorem cat_decls (Γ : List (String × Ty)) (ts : List Term) : (CatSmt.script Γ ts).decls = Γ := by
  simp [CatSmt.script, Script.decls, List.filterMap_append, List.filterMap_map]

private theorem cat_asserts (Γ : List (String × Ty)) (ts : List Term) : (CatSmt.script Γ ts).asserts = ts := by
  simp [CatSmt.script, Script.asserts, List.filterMap_append, List.filterMap_map]

theorem initPayload_eval (p : Profile σ param input keys e) {ρ : Model}
    (ht : ScalarRfScript.Sorted (ids p.metadata.preexec).length ρ) :
    p.initPayloadTerm.eval (ScalarRfScript.declarations (ids p.metadata.preexec).length) ρ =
      some (.bool (decide ((ScalarRfScript.decodeValues _ ρ).storePayload p.init = some p.row.input.specifiedInteger))) := by
  let n := (ids p.metadata.preexec).length
  let Γ := ScalarRfScript.declarations n
  let active : Fin n → Bool := fun _ => true
  let values : ScalarValues n := ⟨fun _ => some p.row.input.specifiedInteger,
    (ScalarRfScript.decodeValues n ρ).storePayload⟩
  have hd := ScalarRfScript.decode_agrees ht active
  have hc := CoreCopySmt.Inputs.literals_agree Γ ρ active values
  have ha : ({ ScalarRfScript.inputs active with
    readPresent := fun _ => .bool true
    readResult := fun _ => CoreCopySmt.integer p.row.input.specifiedInteger } : CoreCopySmt.Inputs n).Agrees Γ ρ active values :=
    ⟨hd.activeEval, hc.read, hd.store⟩
  rw [Profile.initPayloadTerm, CoreCopySmt.eval_copy ha]
  change some (Val.bool (ScalarValues.checkCopy values active (p.init, p.init))) = _
  cases he : (ScalarRfScript.decodeValues n ρ).storePayload p.init with
  | none => simp [ScalarValues.checkCopy, active, values, he]
  | some z =>
    simp only [ScalarValues.checkCopy, active, values, he, ite_true, Bool.true_and, Option.some.injEq,
      Val.bool.injEq, beq_eq_decide]
    by_cases hz : z = p.row.input.specifiedInteger
    · simp [hz]
    · simp [hz, Ne.symm hz]

theorem base_decls (p : Profile σ param input keys e) (v : σ) (obs : Inputs p)
    (loc : Cat.Matrix (ids p.metadata.preexec).length) :
    (p.base v obs loc).decls = ScalarRfScript.declarations (ids p.metadata.preexec).length :=
  cat_decls _ _

theorem holds_base_iff (p : Profile σ param input keys e) (v : σ) (obs : Inputs p)
    (loc : Cat.Matrix (ids p.metadata.preexec).length) (ρ : Model) : (p.scriptAt v obs loc).Holds ρ ↔
    (p.base v obs loc).Holds ρ ∧ (ScalarRfScript.decodeValues _ ρ).storePayload p.init = some p.row.input.specifiedInteger := by
  unfold Profile.scriptAt Script.Holds
  rw [cat_decls, cat_asserts, base_decls]
  simp only [List.all_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨ht, ha⟩
    have h := ha p.initPayloadTerm (List.mem_append_right _ (List.mem_singleton_self _))
    rw [initPayload_eval p (List.all_eq_true.mpr ht)] at h
    exact ⟨⟨ht, fun t hm => ha t (List.mem_append_left _ hm)⟩, by simpa using h⟩
  · rintro ⟨⟨ht, ha⟩, hp⟩
    refine ⟨ht, fun t hm => ?_⟩
    rcases List.mem_append.mp hm with hm | hm
    · exact ha t hm
    · have he := List.mem_singleton.mp hm
      subst t
      simp [initPayload_eval p (List.all_eq_true.mpr ht), hp]

theorem wellSorted (p : Profile σ param input keys e) (v : σ) (obs : Inputs p)
    (loc : Cat.Matrix (ids p.metadata.preexec).length) : (p.scriptAt v obs loc).wellSorted = true := by
  let n := (ids p.metadata.preexec).length
  let base := p.base v obs loc
  let script := p.scriptAt v obs loc
  have hdecl : script.decls = ScalarRfScript.declarations n := cat_decls _ _
  have hd : base.decls = ScalarRfScript.declarations n := base_decls p v obs loc
  have hm : script.defaultModel = base.defaultModel := by
    funext s
    simp [Script.defaultModel, hdecl, hd]
  have ht : ScalarRfScript.Sorted n script.defaultModel := ScalarRfScript.context_default_sorted _ _
  have hb := ScalarRfScript.script_wellSorted p.table (p.sites obs) (p.fixed v obs loc)
  change base.wellSorted = true at hb
  unfold Script.wellSorted at hb ⊢
  change (script.asserts.all _) = true
  rw [show script.asserts = base.asserts ++ [p.initPayloadTerm] from cat_asserts _ _, hdecl]
  apply List.all_eq_true.mpr
  intro t hmem
  rcases List.mem_append.mp hmem with h | h
  · rw [hm, ← hd]
    exact List.all_eq_true.mp hb _ h
  · have he := List.mem_singleton.mp h
    subst t
    rw [initPayload_eval p ht]

theorem copy_from_init (p : Profile σ param input keys e) (v : σ) (obs : Inputs p)
    (loc : Cat.Matrix (ids p.metadata.preexec).length) (w : WitnessSmt.Choices (ids p.metadata.preexec).length)
    (values : ScalarValues (ids p.metadata.preexec).length) (r s : Vertex p.metadata.preexec)
    (hm : (r, s) ∈ p.table.pairs) (ha : (p.fixed v obs loc).active s = true) (hrf : w.rf r = p.init)
    (hp : WitnessSmt.Passes (ScalarRfSmt.decodedFixed (p.sites obs) (p.fixed v obs loc) values) w)
    (hc : values.Copies (p.fixed v obs loc).active p.table.pairs)
    (hi : values.storePayload p.init = some p.row.input.specifiedInteger) :
    values.readResult r = some p.row.input.specifiedInteger ∧
      values.storePayload s = some p.row.input.specifiedInteger := by
  let x := p.fixed v obs loc
  let xd := ScalarRfSmt.decodedFixed (p.sites obs) x values
  obtain ⟨hr, z, hz, hs⟩ := hc (r, s) hm ha
  have kind_eq (i : Vertex p.metadata.preexec) : x.kind i = (p.metadata.entry i).form.kind := by
    cases i using Fin.cases <;> rfl
  have hk : (xd.witness w).kind r = .load := (kind_eq r).trans (p.table.kinds (r, s) hm).1
  have hcheck := ((BaseWitness.check_iff (xd.witness w) xd.active xd.initial).mp hp.1).1 r
    ⟨by rw [hk]; rfl, hr⟩
  change _ ∧ _ ∧ (xd.witness w).value.Allows r (w.rf r) ∧ _ at hcheck
  have hval := hcheck.2.2.1
  rw [hrf] at hval
  change (ScalarRfSmt.eligible (p.sites obs) x r p.init &&
    ScalarRfSmt.pairValue (p.sites obs) values r p.init) = true at hval
  simp only [Bool.and_eq_true] at hval
  have hv := hval.2
  change values.readResult r = some z at hz
  rw [ScalarRfSmt.pairValue, hz, hi] at hv
  simp only [Bool.and_eq_true, beq_iff_eq] at hv
  have he : z = p.row.input.specifiedInteger := hv.2
  exact ⟨hz.trans (congrArg some he), hs.trans (congrArg some he)⟩

end Silmaril.Proofs.Cerberus.Bmc.InitializedCandidate
