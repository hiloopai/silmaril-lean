module

public import Silmaril.Cerberus.Bmc.InitializedModelReadout.Defs
import Silmaril.Cerberus.Bmc.CoreVariadic.Thms
import Silmaril.Cerberus.Bmc.DirectScalarCandidate.Thms
import Silmaril.Cerberus.Bmc.GenericExtraction.Thms
import Silmaril.Cerberus.Bmc.InitializedCandidate.Thms
import Silmaril.Cerberus.Bmc.InitializedGuardReadout.Thms
import Silmaril.Cerberus.Bmc.InitializedGuardReadout.Trace.Thms
import Silmaril.Cerberus.Bmc.InitializedPointerEnv.Thms
import Silmaril.Cerberus.Bmc.InitializedReport.Thms
import Silmaril.Cerberus.Bmc.InitializedThreads.Thms

@[expose] public section

namespace Silmaril.Proofs.Cerberus.Bmc.InitializedModelReadout

open Silmaril.Cerberus Core Core.Dynamics
open Bmc Bmc.CoreAdapter Bmc.CoreVariadic Bmc.Preexec Bmc.PreexecCat Bmc.InitializedModelReadout
open Bmc.InitializedGuardReadout (ordinaryIds sequenceEnv Collects Ready Trace Visit)
open Bmc.DirectScalarCandidate (sequenceSites armSequenceSites SeqSite bindResult)
open Bmc.InitializedPointers (Projection TargetInt)
open Bmc.InitializedThreads (Flags observations script)
open Silmaril.Logic.Smt

variable {σ a : Type} {param : ScalarParamInit.Parameter} {input : ScalarParamInit.ScalarInputs param}
  {keys : CoreDirectData.InputKeys} {e : E Codec.wireModel a}
  {p : InitializedCandidate.Profile σ param input keys e}

private def SiteCoverage {M : MemoryModel} (keys : CoreDirectData.InputKeys) (sites : List (SeqSite M a))
    (ds : Edges) : Prop :=
  ∀ q pann s x y, (q, .mk pann (.base (some s, .loaded .integer)), x, y) ∈ sites →
    CoreDirectData.Link keys s x y ∧ (pathId (child q 0), pathId (child q 1)) ∈ ds

private theorem SiteCoverage.append {M : MemoryModel} {ls rs : List (SeqSite M a)} {l r : Edges}
    (hl : SiteCoverage keys ls l) (hr : SiteCoverage keys rs r) : SiteCoverage keys (ls ++ rs) (l ++ r) := by
  intro q ann s x y hm
  rcases List.mem_append.mp hm with hm | hm
  · obtain ⟨hl, hd⟩ := hl _ _ _ _ _ hm
    exact ⟨hl, List.mem_append_left _ hd⟩
  · obtain ⟨hr, hd⟩ := hr _ _ _ _ _ hm
    exact ⟨hr, List.mem_append_right _ hd⟩

private theorem load_no_sites {M : MemoryModel} {p : Path} {x : E M a} {shape : IntegerBaseType × Sym}
    (hx : CoreDirectData.loadShape x = some shape) : sequenceSites p x = [] := by
  unfold CoreDirectData.loadShape at hx
  split at hx
  · simp [sequenceSites]
  · contradiction

private theorem store_no_sites {M : MemoryModel} {p : Path} {y : E M a} {shape : IntegerBaseType × Sym × Sym}
    (hy : CoreDirectData.storeShape y = some shape) : sequenceSites p y = [] := by
  unfold CoreDirectData.storeShape at hy
  split at hy
  · simp [sequenceSites]
  · contradiction

private theorem closed_sites {M : MemoryModel} {bs : BoolKeys} {p : Path} {e : E M a} {ds : Edges}
    (h : ClosedAt keys bs p e ds) : SiteCoverage keys (sequenceSites p e) ds := by
  refine ClosedAt.rec
    (motive_1 := fun _ p e ds _ => SiteCoverage keys (sequenceSites p e) ds)
    (motive_2 := fun _ p i xs ds _ => SiteCoverage keys (armSequenceSites p i xs) ds)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intros; simp [sequenceSites, SiteCoverage]
  · intros; simp [sequenceSites, SiteCoverage]
  · intro _ p ann pann ty x y l r mode _ _ hl hr
    have hc := hl.append hr
    cases mode <;> rw [CoreDirectData.seqNode, sequenceSites] <;>
      intro q anns s u v hm <;> exact hc _ _ _ _ _ (by simpa using hm)
  · intro _ p ann pann s x y mode hlink _
    have h := hlink
    unfold CoreDirectData.Link at h
    split at h
    next hx hy =>
      have he : sequenceSites p (.mk ann (CoreDirectData.seqNode mode (.mk pann (.base (some s, .loaded .integer))) x y)) =
          [(p, .mk pann (.base (some s, .loaded .integer)), x, y)] := by
        cases mode <;> rw [CoreDirectData.seqNode, sequenceSites, load_no_sites hx, store_no_sites hy] <;> rfl
      rw [he]
      intro q pn b u v hm
      have h := List.mem_singleton.mp hm
      simp only [Prod.mk.injEq, Pattern.mk.injEq, PatternNode.base.injEq, Option.some.injEq] at h
      obtain ⟨rfl, ⟨rfl, rfl, _⟩, rfl, rfl⟩ := h
      exact ⟨hlink, List.mem_cons_self⟩
    next => contradiction
  · intro _ p ann c x y l r _ _ _ hl hr
    rw [sequenceSites]
    exact hl.append hr
  · intro _ p ann pann s rhs x ds _ _ _ ih
    rw [sequenceSites]; exact ih
  · intro _ p ann x ds _ ih
    rw [sequenceSites]; exact ih
  · intro _ p ann xs ds _ _ ih
    rw [sequenceSites]; exact ih
  · intros; simp [armSequenceSites, SiteCoverage]
  · intro _ p i x xs l r _ _ hl hr
    rw [armSequenceSites]
    exact hl.append hr

private theorem pair_exists (p : InitializedCandidate.Profile σ param input keys e) (q : Path)
    (hm : (pathId (child q 0), pathId (child q 1)) ∈ p.body.generated.val.data) :
    ∃ l r, pairAt p q = some (l, r) := by
  rw [← p.table.exactIds] at hm
  obtain ⟨pair, hp, he⟩ := List.mem_map.mp hm
  have hf : (pairAt p q).isSome := by
    unfold pairAt
    exact List.find?_isSome.mpr ⟨pair, hp, by simpa using he⟩
  cases h : pairAt p q with
  | none => simp [h] at hf
  | some v => exact ⟨v.1, v.2, rfl⟩

private theorem pair_found (p : InitializedCandidate.Profile σ param input keys e) (q : Path)
    {l r : Vertex p.metadata.preexec} (h : pairAt p q = some (l, r)) :
    (l, r) ∈ p.table.pairs ∧ actionId p.metadata.preexec l = pathId (child q 0) ∧
      actionId p.metadata.preexec r = pathId (child q 1) := by
  unfold pairAt at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

private theorem bound_at_store {s : Sym} {x y : E Codec.wireModel a} (h : CoreDirectData.Link keys s x y)
    (q : Path) (pann : List Annot) (z : Int) :
    ∃ act, (child q 1, act) ∈ occurrences (child q 1) y ∧
      ∀ file env, Bmc.DirectScalarCandidate.BoundOperand (.mk pann (.base (some s, .loaded .integer))) file env act z := by
  have hs := h
  unfold CoreDirectData.Link at hs
  split at hs
  next _ hy =>
    have hex : ∃ act, (child q 1, act) ∈ occurrences (child q 1) y := by
      unfold CoreDirectData.storeShape at hy
      split at hy
      · rw [occurrences]
        exact ⟨_, List.mem_cons_self⟩
      · contradiction
    obtain ⟨act, hm⟩ := hex
    exact ⟨act, hm, fun file env => Bmc.DirectScalarCandidate.bound_store_rhs h hm pann file env z⟩
  next => contradiction

theorem motifs_agree (p : InitializedCandidate.Profile σ param input keys e) (v : σ)
    (obs : InitializedCandidate.Inputs p) (loc : Cat.Matrix (ids p.metadata.preexec).length)
    (w : WitnessSmt.Choices (ids p.metadata.preexec).length) (values : ScalarValues (ids p.metadata.preexec).length)
    (h : p.Bounded v obs loc w values) : MotifsAgree p v (p.fixed v obs loc).active w values := by
  intro q pann s x y hsite hact
  have hd := (generate_direct_closed _ _ _ p.body.checked).2
  obtain ⟨hlink, hraw⟩ := closed_sites hd _ _ _ _ _ hsite
  obtain ⟨l, r, hp⟩ := pair_exists p q hraw
  obtain ⟨hm, hl, hr⟩ := pair_found p q hp
  obtain ⟨i, hi⟩ := InitializedThreads.exists_lift p r (p.no_init_copy _ hm).2
  have ha : (p.fixed v obs loc).active r = true := by
    rw [← hi] at hr ⊢
    exact (InitializedGuardReadout.ordinary_active_iff p v obs loc i).mp (hr ▸ hact)
  obtain ⟨hlact, z, hread, hstore⟩ := h.2.1 (l, r) hm ha
  have hc : cells p (p.fixed v obs loc).active values q = some z := by
    simp [cells, hp, ha, hlact, hread, hstore, Bind.bind, Option.bind]
  have hinit (hrf : w.rf l = p.init) : z = input.specifiedInteger := by
    have he : p.row.input.specifiedInteger = input.specifiedInteger := by rw [p.initializer_exact]
    have hv := (p.copy_from_init v obs loc w values l r hm ha hrf h.1 h.2.1 (by simpa [he] using h.2.2)).1
    exact Option.some.inj (hread.symm.trans (he ▸ hv))
  refine ⟨l, r, z, hp, hm, hl, hr, hlact, ha, hread, hstore, hc, hinit, ?_⟩
  obtain ⟨act, hm, hb⟩ := bound_at_store hlink q pann z
  exact ⟨act, hm, fun file env => ⟨by rw [sequenceEnv, hc]; rfl, hb file env⟩⟩

private theorem direct_actions {s : Sym} {x y : E Codec.wireModel a} (h : CoreDirectData.Link keys s x y) :
    (∃ ann act, x = .mk ann (.action act)) ∧ (∃ ann act, y = .mk ann (.action act)) := by
  unfold CoreDirectData.Link at h
  split at h
  next hx hy =>
    constructor
    · unfold CoreDirectData.loadShape at hx
      split at hx
      · exact ⟨_, _, rfl⟩
      · contradiction
    · unfold CoreDirectData.storeShape at hy
      split at hy
      · exact ⟨_, _, rfl⟩
      · contradiction
  next => contradiction

private theorem ordinary_ids_nodup (p : InitializedCandidate.Profile σ param input keys e) (v : σ) :
    (ordinaryIds p v).Nodup := by
  have hu := p.carrier.2.2
  rw [idsUnique, ids, allActions, List.map_append] at hu
  exact (List.filter_sublist.map Preexec.Action.id).nodup (List.nodup_append.mp hu).2.1

private theorem visit_id_unique {rows : List (Visit a)} {x y : Visit a}
    (h : (rows.map (fun row => pathId row.1.1)).Nodup) (hx : x ∈ rows) (hy : y ∈ rows)
    (he : pathId x.1.1 = pathId y.1.1) : x = y := by
  obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨j, hj, hjy⟩ := List.mem_iff_getElem.mp hy
  have hij := h.getElem_inj_iff (hi := by simpa using hi) (hj := by simpa using hj)
  have hh : i = j := hij.mp (by simpa [hix, hjy] using he)
  subst j
  exact hix.symm.trans hjy

theorem motif_operands (p : InitializedCandidate.Profile σ param input keys e) (v : σ)
    (obs : InitializedCandidate.Inputs p) (loc : Cat.Matrix (ids p.metadata.preexec).length)
    (w : WitnessSmt.Choices (ids p.metadata.preexec).length) (values : ScalarValues (ids p.metadata.preexec).length)
    (hb : p.Bounded v obs loc w values) {file : Program} {fuel : Nat} {env : Env} {rows : List (Visit a)}
    (ht : Trace file fuel (cells p (p.fixed v obs loc).active values) env [] e rows)
    (hids : rows.map (fun row => pathId row.1.1) = ordinaryIds p v)
    {q : Path} {pann : List Annot} {binder : Sym} {x y : E Codec.wireModel a}
    (hs : (q, .mk pann (.base (some binder, .loaded .integer)), x, y) ∈ sequenceSites [] e)
    (hsel : pathId (child q 1) ∈ ordinaryIds p v) :
    Nonempty (MotifOperands p (p.fixed v obs loc).active w values file rows q
      (.mk pann (.base (some binder, .loaded .integer))) x y) := by
  have hd := (generate_direct_closed _ _ _ p.body.checked).2
  obtain ⟨hlink, _⟩ := closed_sites hd _ _ _ _ _ hs
  obtain ⟨⟨lann, loadAct, rfl⟩, ⟨rann, storeAct, rfl⟩⟩ := direct_actions hlink
  obtain ⟨l, r, z, hp, hm, hlId, hrId, hla, hra, hread, hwrite, hz, hinit, _⟩ :=
    motifs_agree p v obs loc w values hb _ _ _ _ _ hs hsel
  rw [← hids] at hsel
  obtain ⟨store, hsm, hsid⟩ := List.mem_map.mp hsel
  have hsp := pathId_injective _ _ hsid
  obtain ⟨hsa, before, hlm, hscope⟩ := Trace.direct_pair ht hs store hsm hsp
  obtain ⟨after, rhs, hbind, hop, heval, hvalue⟩ := Bmc.DirectScalarCandidate.bound_store_rhs hlink
    (show (child q 1, storeAct) ∈ occurrences (child q 1) (.mk rann (.action storeAct)) by
      rw [occurrences]; exact List.mem_cons_self) pann file before z
  have hbind' : bindResult (.mk pann (.base (some binder, .loaded .integer))) z before = some store.2 := by
    rw [sequenceEnv, hz] at hscope
    exact hscope
  have hen : after = store.2 := Option.some.inj (hbind.symm.trans hbind')
  have hnd : (rows.map (fun row => pathId row.1.1)).Nodup := hids ▸ ordinary_ids_nodup p v
  refine ⟨{
    readVertex := l, writeVertex := r, load := ((child q 0, loadAct), before), store := store, integer := z
    pair_eq := hp, pair_mem := hm, load_path := rfl, store_path := hsp
    load_source := ⟨lann, rfl⟩, store_source := ⟨rann, by rw [hsa]⟩
    load_mem := hlm, store_mem := hsm, read_id := hlId, write_id := hrId
    vertices_unique := ?_, load_unique := ?_, store_unique := ?_
    read_active := hla, write_active := hra, read_eq := hread, write_eq := hwrite, cell_eq := hz, bind_eq := hbind'
    evaluates := ⟨rhs, by rw [hsa]; exact hop, by rw [hsa, ← hen]; exact ⟨heval, hvalue⟩⟩
    from_init := hinit }⟩
  · intro i j hi hj
    exact ⟨Fin.ext (p.carrier.2.2.getElem_inj_iff.mp (hi.trans hlId.symm)),
      Fin.ext (p.carrier.2.2.getElem_inj_iff.mp (hj.trans hrId.symm))⟩
  · exact fun row hrow he => visit_id_unique hnd hrow hlm he
  · exact fun row hrow he => visit_id_unique hnd hrow hsm (he.trans hsid.symm)

private theorem report_selected (p : InitializedCandidate.Profile σ param input keys e) (v : σ)
    (obs : InitializedCandidate.Inputs p) (loc : Cat.Matrix (ids p.metadata.preexec).length)
    (w : WitnessSmt.Choices (ids p.metadata.preexec).length) (values : ScalarValues (ids p.metadata.preexec).length)
    (display : Bool) (row : GenericExtraction.ActionView)
    (h : row ∈ GenericExtraction.projectedActions p.metadata.preexec v
      ((p.decodedMetadata v obs loc values).candidate w) display) : row.id ∈ ordinaryIds p v := by
  rw [GenericExtraction.projectedActions_filter] at h
  obtain ⟨r, _, hm⟩ := List.mem_filterMap.mp h
  dsimp only at hm
  split at hm
  · rename_i hactive
    split at hm
    · contradiction
    · rename_i tid ht
      cases Option.some.inj hm
      have hne : r ≠ p.init := fun he => by
        subst r
        change ConcreteRC11.Thread.initial = .ordinary tid at ht
        contradiction
      obtain ⟨i, rfl⟩ := InitializedThreads.exists_lift p r hne
      exact (InitializedGuardReadout.ordinary_active_iff p v obs loc i).mpr (Bool.and_eq_true_iff.mp hactive).1
  · contradiction

theorem extract_readout {env : Env} {t : TargetInt} (c : Projection p (InitializedPointerEnv.snapshot env) t)
    (flags : Flags p) (v : σ) (s : Script) (hs : script c v flags = some s) (ρ : Model) (hm : s.Holds ρ)
    (display : Bool) (file : Program) :
    ∃ loc, p.location (observations c flags) = some loc ∧
      ∃ (hr : @WitnessSmt.InRange (ids p.metadata.preexec).length ρ)
        (view : GenericExtraction.ExecutionView) (enriched : List InitializedReport.Row),
        let w := WitnessSmt.decode ρ hr
        let values := ScalarRfScript.decodeValues _ ρ
        let obs := observations c flags
        let x := p.fixed v obs loc
        let candidate := (p.decodedMetadata v obs loc values).candidate w
        WitnessSmt.Represents ρ w ∧ p.Bounded v obs loc w values ∧
          GenericExtraction.extract p.metadata.preexec v candidate display = .ok (.execution view) ∧
          InitializedReport.decodeRows c flags v ρ hr display = some enriched ∧
          enriched.map InitializedReport.Row.erase = view.preexec.actions ∧
          MotifsAgree p v x.active w values ∧
          (∃ n, ∀ fuel, n ≤ fuel → Collects file fuel (cells p x.active values) env [] e (ordinaryIds p v)) ∧
          enriched.map InitializedReport.Row.erase = GenericExtraction.projectedActions p.metadata.preexec v candidate display ∧
          ∀ row ∈ enriched, row.erase.id ∈ ordinaryIds p v := by
  obtain ⟨loc, hl, hr, view, enriched, hrep, hb, hview, hrows, herase⟩ :=
    InitializedReport.extract_decoded c flags v s hs ρ hm display
  have hmotifs := motifs_agree p v (observations c flags) loc _ _ hb
  have hproject := InitializedReport.erase_decodeRows c flags v ρ hr display loc hl enriched hrows
  refine ⟨loc, hl, hr, view, enriched, hrep, hb, hview, hrows, herase, hmotifs, ?_, hproject, ?_⟩
  · obtain ⟨n, hn⟩ := InitializedGuardReadout.readout_of_ready p
    refine ⟨n, fun fuel hnf => hn file env v fuel _ hnf ?_⟩
    intro q ann sym x y hsite hsel
    obtain ⟨_, _, z, _, _, _, _, _, _, _, _, hc, _⟩ := hmotifs q ann sym x y hsite hsel
    exact ⟨z, hc⟩
  · intro row hrow
    have hp : row.erase ∈ enriched.map InitializedReport.Row.erase := List.mem_map_of_mem hrow
    rw [hproject] at hp
    exact report_selected p v (observations c flags) loc _ _ display row.erase hp

end Silmaril.Proofs.Cerberus.Bmc.InitializedModelReadout
