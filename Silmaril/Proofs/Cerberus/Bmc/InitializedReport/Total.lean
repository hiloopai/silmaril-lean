module

public import Silmaril.Cerberus.Bmc.InitializedReport.Defs
import Silmaril.Proofs.Cerberus.Bmc.InitializedReport.Correctness
import Silmaril.Cerberus.Bmc.InitializedPointers.Thms
import Silmaril.Cerberus.Bmc.InitializedThreads.Thms
import Silmaril.Cerberus.Bmc.InitializedCandidate.Thms
import Silmaril.Cerberus.Bmc.BaseWitness.Thms

@[expose] public section

namespace Silmaril.Proofs.Cerberus.Bmc.InitializedReport

open Silmaril.Cerberus Core
open Bmc Bmc.Preexec Bmc.PreexecCat Bmc.CoreVariadic Bmc.InitializedPointers Bmc.InitializedThreads Bmc.InitializedReport

variable {σ : Type} {M : MemoryModel} {a : Type} {param : ScalarParamInit.Parameter}
  {input : ScalarParamInit.ScalarInputs param} {keys : CoreDirectData.InputKeys} {e : E M a}
  {p : InitializedCandidate.Profile σ param input keys e} {env : Snapshot} {t : TargetInt}

private theorem within_target (c : Projection p env t) (flags : Flags p) (i : Vertex p.metadata.preexec)
    (z : Int) (h : ScalarRfSmt.within (p.sites (observations c flags)) i z = true) : t.lo ≤ z ∧ z ≤ t.hi := by
  cases i using Fin.cases with
  | zero => exact of_decide_eq_true h
  | succ j =>
    have he : (p.sites (observations c flags)) (p.lift j) =
        (c.cells j).site t := by
      change ((c.cells j).site t).filter (fun s => s.base == ((c.cells j).addressSpan t p.row.span).base.index) = _
      cases c.cells j <;> simp [Cell.site, Cell.addressSpan]
    change ScalarRfSmt.within (p.sites (observations c flags)) (p.lift j) z = true at h
    unfold ScalarRfSmt.within at h
    rw [he] at h
    cases hc : c.cells j with
    | fence => simp [Cell.site, hc] at h
    | memory o => exact of_decide_eq_true (by simpa only [hc, Cell.site] using h)

private theorem read_cell (c : Projection p env t) (flags : Flags p) (v : σ)
    (loc : Cat.Matrix (ids p.metadata.preexec).length) (w : WitnessSmt.Choices (ids p.metadata.preexec).length)
    (values : ScalarValues (ids p.metadata.preexec).length) (h : p.Bounded v (observations c flags) loc w values)
    (i : Vertex p.metadata.preexec) (ha : (p.fixed v (observations c flags) loc).active i = true)
    (hk : (p.fixed v (observations c flags) loc).kind i = .load) :
    ∃ z, values.readResult i = some z ∧ t.lo ≤ z ∧ z ≤ t.hi := by
  let x := p.fixed v (observations c flags) loc
  let y := ScalarRfSmt.decodedFixed (p.sites (observations c flags)) x values
  have hv' := (BaseWitness.check_iff (y.witness w) y.active y.initial).mp h.1.1
  have hw := hv'.1 i ⟨by change (x.kind i).isRead = true; simp [x, hk, BaseWitness.Kind.isRead], ha⟩
  have hv : ScalarRfSmt.eligible (p.sites (observations c flags)) x i (w.rf i) = true ∧
      ScalarRfSmt.pairValue (p.sites (observations c flags)) values i (w.rf i) = true := by
    simpa [y, WitnessSmt.Fixed.witness, ScalarRfSmt.decodedFixed, BaseWitness.ValueFacts.Allows] using hw.2.2.1
  cases hr : values.readResult i with
  | none => simp [ScalarRfSmt.pairValue, hr] at hv
  | some z =>
    have hz : ScalarRfSmt.within (p.sites (observations c flags)) i z = true := by
      cases hs : values.storePayload (w.rf i) with
      | none => simp [ScalarRfSmt.pairValue, hr, hs] at hv
      | some u =>
        simp only [ScalarRfSmt.pairValue, hr, hs, Bool.and_eq_true] at hv
        exact hv.2.1
    exact ⟨z, rfl, within_target c flags i z hz⟩

private theorem store_cell (c : Projection p env t) (flags : Flags p) (v : σ)
    (loc : Cat.Matrix (ids p.metadata.preexec).length) (w : WitnessSmt.Choices (ids p.metadata.preexec).length)
    (values : ScalarValues (ids p.metadata.preexec).length) (h : p.Bounded v (observations c flags) loc w values)
    (i : Vertex p.metadata.preexec) (hi : i ≠ p.init) (ha : (p.fixed v (observations c flags) loc).active i = true)
    (hk : (p.metadata.entry i).form.kind = .store) :
    ∃ z, values.storePayload i = some z ∧ t.lo ≤ z ∧ z ≤ t.hi := by
  obtain ⟨r, hr⟩ := p.ordinary_store_coverage i hi hk
  obtain ⟨har, z, hread, hstore⟩ := h.2.1 (r, i) hr ha
  have hkr := (p.table.kinds (r, i) hr).1
  obtain ⟨j, rfl⟩ := exists_lift p r (p.no_init_copy (r, i) hr).1
  obtain ⟨z', he, hlo, hhi⟩ := read_cell c flags v loc w values h (p.lift j) har hkr
  have : z' = z := Option.some.inj (he.symm.trans hread)
  exact ⟨z, hstore, this ▸ hlo, this ▸ hhi⟩

private def compatible : ConcreteRC11.Form → Cell → Prop
  | .load _, .memory _ | .store _, .memory _ | .fence _, .fence => True
  | _, _ => False

private theorem operand_class {act : PolarizedAction M a BaseType Sym} {entry : CoreActionMetadata.Entry}
    {id : ActionId} {cell : Cell} {op : AddressOperand}
    (hk : CoreActionMetadata.Classifies id act entry) (ho : operand act = some op)
    (hc : resolve env op = some cell) : compatible entry.form cell := by
  cases hk
  case fence =>
    cases Option.some.inj ho
    cases Option.some.inj hc
    trivial
  case load =>
    simp only [operand, CoreDirectData.storeShape] at ho
    split at ho <;> try contradiction
    next =>
      cases Option.some.inj ho
      rw [resolve] at hc
      split at hc <;> cases hc; trivial
  case store =>
    simp only [operand, CoreDirectData.loadShape] at ho
    split at ho <;> try contradiction
    next =>
      cases Option.some.inj ho
      rw [resolve] at hc
      split at hc <;> cases hc; trivial

private theorem visible_source (c : Projection p env t) (flags : Flags p) (v : σ)
    (loc : Cat.Matrix (ids p.metadata.preexec).length) (w : WitnessSmt.Choices (ids p.metadata.preexec).length)
    (values : ScalarValues (ids p.metadata.preexec).length) (display : Bool)
    (entry : Vertex p.metadata.preexec × GenericExtraction.ActionView)
    (h : entry ∈ visible c flags v loc w values display) :
    ∃ j, entry.1 = p.lift j ∧ entry.2.form = (p.body.metadata.entry j).form ∧
      (p.fixed v (observations c flags) loc).active (p.lift j) = true := by
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp h
  split at hi
  · rename_i ha
    dsimp only at hi
    split at hi
    · contradiction
    · rename_i th
      have he := (Option.some.inj hi).symm
      have hne : i ≠ p.init := by
        rintro rfl
        exact ConcreteRC11.Thread.noConfusion (show ConcreteRC11.Thread.initial = .ordinary _ from th)
      obtain ⟨j, rfl⟩ := exists_lift p i hne
      exact ⟨j, congrArg Prod.fst he, congrArg (fun x => x.2.form) he, (Bool.and_eq_true_iff.mp ha).1⟩
  · contradiction

private theorem detail_lift (c : Projection p env t) (values : ScalarValues (ids p.metadata.preexec).length)
    (form : ConcreteRC11.Form) (j : Vertex p.body.metadata.preexec) :
    detailAt c values form (p.lift j) = (match form, c.cells j with
      | .load _, .memory o => (specified t (values.readResult (p.lift j))).map (Detail.signedIntLoad o)
      | .store _, .memory o => (specified t (values.storePayload (p.lift j))).map (Detail.signedIntStore o)
      | .fence _, .fence => some Detail.fence
      | _, _ => none) := rfl

theorem rows_total (c : Projection p env t) (flags : Flags p) (v : σ)
    (loc : Cat.Matrix (ids p.metadata.preexec).length) (w : WitnessSmt.Choices (ids p.metadata.preexec).length)
    (values : ScalarValues (ids p.metadata.preexec).length) (display : Bool)
    (h : p.Bounded v (observations c flags) loc w values) :
    (rows c flags v loc w values display).isSome = true := by
  apply (rows_iff c flags v loc w values display).mpr
  intro entry hentry
  obtain ⟨j, hi, hf, ha⟩ := visible_source c flags v loc w values display entry hentry
  obtain ⟨o, _, hclass, op, hop, hc⟩ := c.source_operand j
  have hshape := operand_class hclass hop hc
  clear hc hclass
  rw [hi, hf]
  cases hform : (p.body.metadata.entry j).form <;> cases hcell : c.cells j <;>
    simp only [hform, hcell, compatible] at hshape
  case load.memory order fields =>
    have hk : (p.fixed v (observations c flags) loc).kind (p.lift j) = .load :=
      congrArg ConcreteRC11.Form.kind hform
    obtain ⟨z, hz, hlo, hhi⟩ := read_cell c flags v loc w values h (p.lift j) ha hk
    have hs := (specified_iff t _ z).mpr ⟨hz, hlo, hhi⟩
    simp [detail_lift, hcell, hs]
  case store.memory order fields =>
    have hk : (p.metadata.entry (p.lift j)).form.kind = .store := congrArg ConcreteRC11.Form.kind hform
    have hn : p.lift j ≠ p.init := fun he => Nat.succ_ne_zero _ (congrArg Fin.val he)
    obtain ⟨z, hz, hlo, hhi⟩ := store_cell c flags v loc w values h (p.lift j) hn ha hk
    have hs := (specified_iff t _ z).mpr ⟨hz, hlo, hhi⟩
    simp [detail_lift, hcell, hs]
  case fence.fence order => simp [detail_lift, hcell]

private theorem extraction_actions (pre : Preexecution σ) (v : σ)
    (c : ConcreteRC11.Candidate (ids pre).length) (display : Bool) (view : GenericExtraction.ExecutionView)
    (h : GenericExtraction.extract pre v c display = .ok (.execution view)) :
    view.preexec.actions = GenericExtraction.projectedActions pre v c display := by
  unfold GenericExtraction.extract GenericExtraction.extractWith at h
  cases hr : ConcreteRC11.run pre v c display with
  | error => simp [hr, Bind.bind, Except.bind] at h
  | ok r =>
    cases r with
    | partitionMismatch => simp [hr, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    | witnessRejected => simp [hr, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    | checked rep =>
      cases hc : rep.consistent <;> simp [hr, hc, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
      cases h
      rfl

open Silmaril.Logic.Smt in
theorem extract_decoded (c : Projection p env t) (flags : Flags p) (v : σ) (s : Script)
    (hs : script c v flags = some s) (ρ : Model) (hm : s.Holds ρ) (display : Bool) :
    ∃ loc, p.location (observations c flags) = some loc ∧
      ∃ (hr : @WitnessSmt.InRange (ids p.metadata.preexec).length ρ)
        (view : GenericExtraction.ExecutionView) (enriched : List Bmc.InitializedReport.Row),
        let w := WitnessSmt.decode ρ hr
        let values := ScalarRfScript.decodeValues _ ρ
        WitnessSmt.Represents ρ w ∧ p.Bounded v (observations c flags) loc w values ∧
          GenericExtraction.extract p.metadata.preexec v
            ((p.decodedMetadata v (observations c flags) loc values).candidate w) display = .ok (.execution view) ∧
          decodeRows c flags v ρ hr display = some enriched ∧ enriched.map Bmc.InitializedReport.Row.erase = view.preexec.actions := by
  obtain ⟨loc, hl, hr, view, hrep, hb, hx⟩ := p.extract_decoded v (observations c flags) s hs ρ hm display
  obtain ⟨enriched, he⟩ := Option.isSome_iff_exists.mp
    (rows_total c flags v loc (WitnessSmt.decode ρ hr) (ScalarRfScript.decodeValues _ ρ) display hb)
  refine ⟨loc, hl, hr, view, enriched, hrep, hb, hx, ?_, ?_⟩
  · simpa [decodeRows, hl, Bind.bind, Option.bind] using he
  · exact (erase_rows c flags v loc _ _ display enriched he).trans (extraction_actions _ _ _ _ _ hx).symm

end Silmaril.Proofs.Cerberus.Bmc.InitializedReport
