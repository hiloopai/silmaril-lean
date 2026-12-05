module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Smt.Defs
public import Silmaril.Cerberus.Bmc.GenericExtraction.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Smt.Staged.Defs
import Silmaril.Cerberus.Bmc.CatSmt.Thms
import Silmaril.Cerberus.Bmc.CatSmt.Staged.Ordinary.Thms
import Silmaril.Logic.Smt.FiniteGuarded.Staged.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Thms
import Silmaril.Cerberus.Bmc.CoreCopySmt.Thms
import Silmaril.Cerberus.Bmc.ScalarRfSmt.Thms
import Silmaril.Cerberus.Bmc.WitnessSmt.Thms
import Silmaril.Cerberus.Bmc.Cat.Closure.Thms
import Silmaril.Cerberus.Bmc.PreexecCat.Thms
import Silmaril.Cerberus.Bmc.PreexecSmt.Thms
import Silmaril.Cerberus.Bmc.ConcreteRC11.Thms

@[expose] public section

namespace Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.BodyRead.Smt

open Silmaril.Cerberus Bmc Bmc.Preexec Bmc.GlobalScalarInit Bmc.GlobalScalarInit.BodyRead Bmc.GlobalScalarInit.BodyRead.Smt
open Silmaril.Logic.Smt

variable {file : TypedFile} {conversion fn : Sym} {o : Observations} {ambient : Core.Dynamics.Env}
  {p : Prepared file conversion fn o ambient} {thread : Nat}

private theorem old_decl {n : Nat} {d : String × Ty} (h : d ∈ WitnessSmt.declarations n) : d ∈ declarations n :=
  List.mem_append_left _ h

private theorem typed {n : Nat} {ρ : Model} (h : Sorted n ρ) : WitnessSmt.WellTyped n ρ :=
  List.all_eq_true.mpr fun d hd => List.all_eq_true.mp h d (old_decl hd)

private theorem read_ne (i : Nat) : WitnessSmt.name i ≠ readName := by
  intro h
  have ht := congrArg (fun s : String => s.toList.head?) h
  simp [WitnessSmt.name, readName] at ht

private theorem read_eval {n : Nat} {ρ : Model} (hs : Sorted n ρ) :
    (Term.var readName).eval (declarations n) ρ = some (.int (WitnessSmt.readInt ρ readName)) := by
  have h := List.all_eq_true.mp hs (readName, .int) (List.mem_append_right _ (List.mem_singleton_self _))
  have hv : ∃ z, ρ readName = .int z := by
    cases hρ : ρ readName <;> simp_all [Val.hasSort]
  obtain ⟨z, hz⟩ := hv
  have hm : (readName, .int) ∈ declarations n := List.mem_append_right _ (List.mem_singleton_self _)
  have ha : (declarations n).any (·.1 == readName) = true :=
    List.any_eq_true.mpr ⟨(readName, .int), hm, by simp⟩
  simp [Term.eval, ha, hz, WitnessSmt.readInt]

private theorem agrees (g : Profile p thread) {ρ : Model} (h : Sorted (Rows p thread) ρ) :
    (inputs p thread g.fixed.active).Agrees (declarations (Rows p thread)) ρ g.fixed.active
      (values p thread (WitnessSmt.readInt ρ readName)) := by
  let Γ := declarations (Rows p thread)
  let zs := values p thread 0
  have hl := CoreCopySmt.Inputs.literals_agree Γ ρ g.fixed.active zs
  refine ⟨hl.activeEval, ?_, hl.store⟩
  intro i
  refine ⟨(zs.readResult i).isSome, WitnessSmt.readInt ρ readName, rfl, read_eval h, ?_⟩
  by_cases hi : i.val = 2 <;> simp [zs, values, hi]

private theorem holds_cat (Γ : List (String × Ty)) (ts : List Term) (ρ : Model) :
    (CatSmt.script Γ ts).Holds ρ ↔
      (Γ.all (fun d => (ρ d.1).hasSort d.2) = true) ∧ CoreCopySmt.Holds Γ ρ ts := by
  simp [CatSmt.script, Script.Holds, Script.decls, Script.asserts, CoreCopySmt.Holds,
    List.filterMap_map, List.filterMap_append, List.all_eq_true, beq_iff_eq]

private theorem blocks (g : Profile p thread) (ρ : Model) : g.script.Holds ρ ↔
    Sorted (Rows p thread) ρ ∧ (WitnessSmt.script (ScalarRfSmt.gateFixed (sites p thread) g.fixed)).Holds ρ ∧
      CoreCopySmt.Holds (declarations (Rows p thread)) ρ
        (ScalarRfSmt.rfAssertions (sites p thread) g.fixed (inputs p thread g.fixed.active)) := by
  rw [Profile.script, holds_cat, WitnessSmt.script, holds_cat, Profile.assertions]
  constructor
  · rintro ⟨hs, h⟩
    refine ⟨hs, ⟨typed hs, ?_⟩, fun t ht => h t (List.mem_append_right _ ht)⟩
    intro t ht
    rw [← WitnessSmt.eval_assertion_append _ ht readDecl]
    exact h t (List.mem_append_left _ ht)
  · rintro ⟨hs, ⟨_, hw⟩, hv⟩
    refine ⟨hs, fun t ht => ?_⟩
    rcases List.mem_append.mp ht with hl | hr
    · rw [declarations, WitnessSmt.eval_assertion_append _ hl]
      exact hw t hl
    · exact hv t hr

private theorem script_decls (g : Profile p thread) : g.script.decls = declarations (Rows p thread) := by
  simp [Profile.script, CatSmt.script, Script.decls, List.filterMap_append, List.filterMap_map]

theorem wellFormed (g : Profile p thread) : g.script.wellFormed = true := by
  have hd : ((declarations (Rows p thread)).map Prod.fst).Nodup := by
    rw [declarations, List.map_append, List.nodup_append]
    refine ⟨WitnessSmt.declarations_nodup _, by simp [readDecl], ?_⟩
    intro a ha b hb
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
    have he : b = readName := by simpa [readDecl] using hb
    exact he ▸ read_ne i.val
  have nodup (xs : List String) (hx : xs.Nodup) : Script.wellFormed.nodup xs = true := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      obtain ⟨ha, hs⟩ := List.nodup_cons.mp hx
      simp [Script.wellFormed.nodup, ha, ih hs]
  have cmd (Γ : List (String × Ty)) (ts : List Term) :
      Script.wellFormed.go false (CatSmt.script Γ ts).cmds = true := by
    induction Γ with
    | nil => induction ts with
      | nil => rfl
      | cons _ _ ih => exact ih
    | cons _ _ ih => exact ih
  unfold Script.wellFormed
  rw [script_decls, nodup _ hd, Profile.script, cmd]
  rfl

theorem wellSorted (g : Profile p thread) : g.script.wellSorted = true := by
  let n := Rows p thread
  let ρ := g.script.defaultModel
  have lookup {Γ : List (String × Ty)} (ht : ∀ d ∈ Γ, d.2 = .int) {s : String}
      (h : (s, .int) ∈ Γ) : Γ.lookup s = some .int := by
    induction Γ with
    | nil => contradiction
    | cons d ds ih =>
      rcases d with ⟨k, t⟩
      have he : t = .int := ht (k,t) (by simp)
      subst t
      by_cases hk : s = k
      · subst k; simp
      · have hb : (s == k) = false := by simp [hk]
        simp [List.lookup, hb, ih (fun d hm => ht d (List.mem_cons_of_mem _ hm))
          ((List.mem_cons.mp h).resolve_left (fun e => hk (congrArg Prod.fst e)))]
  have sorts (d : String × Ty) (hd : d ∈ declarations n) : d.2 = .int := by
    rcases List.mem_append.mp hd with h | h
    · obtain ⟨_, rfl⟩ := List.mem_ofFn.mp h
      rfl
    · obtain rfl := List.mem_singleton.mp h
      rfl
  have zero {s : String} (hm : (s, .int) ∈ declarations n) : ρ s = .int 0 := by
    unfold ρ Script.defaultModel
    rw [script_decls]
    change (Option.map Ty.default ((declarations n).lookup s)).getD (.bool false) = _
    rw [lookup sorts hm]
    rfl
  have hs : Sorted n ρ := List.all_eq_true.mpr fun ⟨s, t⟩ hm => by
    have he : t = .int := sorts (s, t) hm
    subst t
    simp [zero hm, Val.hasSort]
  let w : WitnessSmt.Choices n := ⟨fun i => ⟨0, Nat.zero_lt_of_lt i.isLt⟩, fun _ => 0⟩
  have zw (k : Nat) (hk : k < n+n) : ρ (WitnessSmt.name k) = .int 0 :=
    zero (old_decl (List.mem_ofFn.mpr ⟨⟨k, hk⟩, rfl⟩))
  have hr : WitnessSmt.Represents ρ w := ⟨fun i => zw i.val (by omega), fun i => zw (n+i.val) (by omega)⟩
  have ha : g.script.asserts = g.assertions := by
    simp [Profile.script, CatSmt.script, Script.asserts, List.filterMap_append, List.filterMap_map]
  unfold Script.wellSorted
  rw [ha, script_decls]
  apply List.all_eq_true.mpr
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · obtain ⟨b, hb⟩ := WitnessSmt.eval_assertion_bool _ (typed hs) hr h
    rw [declarations, WitnessSmt.eval_assertion_append _ h, hb]
  · obtain ⟨r, _, hm⟩ := List.mem_flatMap.mp h
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hm
    rw [ScalarRfSmt.eval_selected _ _ (fun _ => old_decl) hr (agrees g hs)]

theorem holds_iff (g : Profile p thread) (ρ : Model) :
    g.script.Holds ρ ↔ Sorted (Rows p thread) ρ ∧ ∃ hr : @WitnessSmt.InRange (Rows p thread) ρ,
      g.Bounded (WitnessSmt.decode ρ hr) (WitnessSmt.readInt ρ readName) := by
  rw [blocks]
  constructor
  · rintro ⟨hs, hw, hv⟩
    obtain ⟨hr, hm, hp⟩ := WitnessSmt.decode_of_holds hw
    exact ⟨hs, hr, (ScalarRfSmt.passes_iff_gate ..).mpr ⟨hp,
      (ScalarRfSmt.rf_holds_iff _ _ (fun _ => old_decl) hm (agrees g hs)).mp hv⟩⟩
  · rintro ⟨hs, hr, h⟩
    have hm := WitnessSmt.decode_represents (typed hs) hr
    obtain ⟨hp, hv⟩ := (ScalarRfSmt.passes_iff_gate ..).mp h
    exact ⟨hs, (WitnessSmt.script_holds_iff _ (typed hs) hm).mpr hp,
      (ScalarRfSmt.rf_holds_iff _ _ (fun _ => old_decl) hm (agrees g hs)).mpr hv⟩

private theorem encode_represents {n : Nat} (w : WitnessSmt.Choices n) (z : Int) :
    WitnessSmt.Represents (encode w z) w :=
  ⟨fun i => by simpa only [encode, ite_eq_right (read_ne _)] using (WitnessSmt.encode_represents w).rf i,
    fun i => by simpa only [encode, ite_eq_right (read_ne _)] using (WitnessSmt.encode_represents w).clock i⟩

theorem encode_inRange {n : Nat} (w : WitnessSmt.Choices n) (z : Int) :
    @WitnessSmt.InRange n (encode w z) := by
  intro i
  simp [WitnessSmt.readInt, (encode_represents w z).rf i, (w.rf i).isLt]

private theorem encode_sorted {n : Nat} (w : WitnessSmt.Choices n) (z : Int) : Sorted n (encode w z) := by
  apply List.all_eq_true.mpr
  intro d hd
  rcases List.mem_append.mp hd with hl | hr
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    simpa only [encode, ite_eq_right (read_ne _)] using List.all_eq_true.mp (WitnessSmt.encode_wellTyped w) _ hl
  · obtain rfl := List.mem_singleton.mp hr
    simp [encode, Val.hasSort]

theorem holds_encode_iff (g : Profile p thread) (w : WitnessSmt.Choices (Rows p thread)) (z : Int) :
    g.script.Holds (encode w z) ↔ g.Bounded w z := by
  rw [blocks, and_iff_right (encode_sorted w z), WitnessSmt.script_holds_iff _ (typed (encode_sorted w z)) (encode_represents w z),
    ScalarRfSmt.rf_holds_iff _ _ (fun _ => old_decl) (encode_represents w z) (agrees g (encode_sorted w z))]
  unfold Profile.Bounded
  rw [ScalarRfSmt.passes_iff_gate]
  simp [WitnessSmt.readInt, encode]

theorem carrier_ids (p : Prepared file conversion fn o ambient) (thread : Nat) :
    ids (p.preexec thread) = [p.global.aid .create, p.global.aid .store, p.id] := by
  obtain ⟨hi, ho, _⟩ := BodyRead.carrier p thread
  simp [ids, allActions, hi, ho, Projected.action, Projected.entry, Prepared.bodyAction, Load.entry]

theorem partition (g : Profile p thread) (z : Int) : (g.decodedMetadata z).checkPartition = true := by
  apply (ConcreteRC11.checkPartition_iff _ _).mpr
  intro i
  have hg : [p.global.aid .create, p.global.aid .store, p.id][i.val]? =
      some (PreexecCat.actionId (p.preexec thread) i) :=
    (congrArg (fun l : List ActionId => l[i.val]?) (carrier_ids p thread).symm).trans
      (List.getElem?_eq_getElem i.isLt)
  have hb : i.val < 3 := Nat.lt_of_lt_of_eq i.isLt (congrArg List.length (carrier_ids p thread))
  obtain ⟨hi, _, _⟩ := BodyRead.carrier p thread
  change (event p thread i).thread = .initial ↔ _
  rw [hi]
  have hs : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  have hc : p.global.aid .create ≠ p.global.aid .store := p.global.checked.1
  rcases hs with h | h | h <;>
    simp only [h, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hg <;>
    simp [event, h, hg.symm, Projected.action, Projected.entry, Projected.event, Load.event, hc, Ne.symm p.fresh.1]

private theorem active (g : Profile p thread) (r : Fin (Rows p thread)) : g.fixed.active r = true := by
  let id := PreexecCat.actionId (p.preexec thread) r
  have hm : id ∈ ids (p.preexec thread) := PreexecCat.actionId_mem _ _
  obtain ⟨hi, ho, _⟩ := BodyRead.carrier p thread
  rw [carrier_ids] at hm
  change activeB (p.preexec thread) () id = true
  simp [activeB, allActions, hi, ho, Projected.action, Projected.entry, Prepared.bodyAction, Load.entry] at hm ⊢
  rcases hm with h | h | h <;> simp [h]

theorem bounded_read (g : Profile p thread) (w : WitnessSmt.Choices (Rows p thread)) (z : Int)
    (h : g.Bounded w z) (r : Fin (Rows p thread)) (hr : r.val = 2) :
    (w.rf r).val = 1 ∧ z = p.global.sourceDecl.shape.literal := by
  let x := ScalarRfSmt.decodedFixed (sites p thread) g.fixed (values p thread z)
  change WitnessSmt.Passes x w at h
  have hc := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h.1).1).1 r (Cat.mem_vertices r)
  have hk : (g.fixed.kind r).isRead = true := by
    change (event p thread r).form.kind.isRead = true
    simp [event, hr, Load.event, Load.entry, ConcreteRC11.Form.kind, BaseWitness.Kind.isRead]
  have ha : ((x.kind r).isRead && x.active r) = true := Bool.and_eq_true_iff.mpr ⟨hk, active g r⟩
  rw [BaseWitness.Witness.checkRead, ite_eq_left (show (((x.witness w).kind r).isRead && x.active r) = true from ha)] at hc
  have hv := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).2
  change (ScalarRfSmt.eligible (sites p thread) g.fixed r (w.rf r) &&
    ScalarRfSmt.pairValue (sites p thread) (values p thread z) r (w.rf r)) = true at hv
  obtain ⟨he, hv⟩ := Bool.and_eq_true_iff.mp hv
  have hs : (w.rf r).val = 1 := by
    unfold ScalarRfSmt.eligible at he
    have hk := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp he).1).1).1).2
    change ((event p thread (w.rf r)).form.kind == .store) = true at hk
    by_contra hn
    by_cases hz : (w.rf r).val = 0
    · have hu := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp he).1).2
      simp [BaseWitness.ValueFacts.unspecified, Profile.fixed, Profile.metadata, PreexecSmt.Metadata.fixed, hz] at hu
    · simp [event, hn, hz, Load.event, Load.entry, ConcreteRC11.Form.kind] at hk
  have hp : p.global.payload .store = some p.global.sourceDecl.shape.literal := p.global.payloads.2
  have heq : (ScalarRfSmt.within (sites p thread) r z && (z == p.global.sourceDecl.shape.literal)) = true := by
    simpa only [ScalarRfSmt.pairValue, values, hr, hs, ite_true, hp] using hv
  exact ⟨hs, beq_iff_eq.mp (Bool.and_eq_true_iff.mp heq).2⟩

theorem readout (g : Profile p thread) {ρ : Model} (h : g.script.Holds ρ) :
    ∃ hr : @WitnessSmt.InRange (Rows p thread) ρ,
      let w := WitnessSmt.decode ρ hr
      let z := WitnessSmt.readInt ρ readName
      g.Bounded w z ∧ z = p.global.sourceDecl.shape.literal ∧
        ∃ r : Fin (Rows p thread), r.val = 2 ∧ (w.rf r).val = 1 := by
  obtain ⟨_, hr, hb⟩ := (holds_iff g ρ).mp h
  have hl : 2 < Rows p thread := by
    unfold Rows
    rw [carrier_ids]
    exact Nat.lt_succ_self 2
  obtain ⟨hs, hz⟩ := bounded_read g _ _ hb ⟨2, hl⟩ rfl
  exact ⟨hr, hb, hz, ⟨2, hl⟩, rfl, hs⟩

theorem extract_decoded (g : Profile p thread) (display : Bool) {ρ : Model} (h : g.script.Holds ρ) :
    ∃ (hr : @WitnessSmt.InRange (Rows p thread) ρ) (view : GenericExtraction.ExecutionView),
      let w := WitnessSmt.decode ρ hr
      let z := WitnessSmt.readInt ρ readName
      z = p.global.sourceDecl.shape.literal ∧
      GenericExtraction.extract (p.preexec thread) () (g.candidate w z) display = .ok (.execution view) := by
  obtain ⟨hr, hb, hz, _⟩ := readout g h
  have hm : WitnessSmt.Passes ((g.decodedMetadata (WitnessSmt.readInt ρ readName)).fixed ())
      (WitnessSmt.decode ρ hr) := hb
  obtain ⟨view, hv⟩ := PreexecSmt.extract_of_passes _ () (partition g _) display _ hm
  exact ⟨hr, view, hz, hv⟩


open FiniteGuarded.Staged (Agrees eval_append)

private theorem holds_append (Γ : List (String × Ty)) (ρ : Model) (as bs : List Term) :
    (CatSmt.script Γ (as ++ bs)).Holds ρ ↔
      CoreCopySmt.Holds Γ ρ as ∧ (CatSmt.script Γ bs).Holds ρ := by
  simp only [holds_cat, CoreCopySmt.Holds, List.mem_append, or_imp, forall_and]
  tauto

private theorem scope (g : Profile p thread) (c : Staged.Compiled g) :
    ∃ Δ, c.trace.final.decls = declarations (Rows p thread) ++ Δ :=
  (CatSmt.Staged.Ordinary.declarations_prefix c).elim fun Δ h => ⟨Δ, h.symm⟩

private theorem witness_scope (g : Profile p thread) {ρ : Model} {t : Term}
    (ht : t ∈ WitnessSmt.ranges (Rows p thread) ++ WitnessSmt.baseTerms (Staged.gate g))
    (Δ : List (String × Ty)) :
    t.eval (declarations (Rows p thread) ++ Δ) ρ = t.eval (WitnessSmt.declarations (Rows p thread)) ρ := by
  rw [declarations, List.append_assoc]
  exact WitnessSmt.eval_assertion_append (Staged.gate g) (List.mem_append_left _ ht) _ ρ

private theorem parts (g : Profile p thread) {ρ : Model} (hs : Sorted (Rows p thread) ρ)
    (hr : @WitnessSmt.InRange (Rows p thread) ρ) :
    g.script.Holds ρ ↔
      CoreCopySmt.Holds (declarations (Rows p thread)) ρ (Staged.localAssertions g) ∧
      ∃ bs, Cat.RC11.program.evalChecks ((Staged.gate g).env (WitnessSmt.decode ρ hr)) = .ok bs ∧
        bs.all id = true := by
  let x := Staged.gate g
  have hi := WitnessSmt.interprets_append (WitnessSmt.decode_represents (typed hs) hr) x []
  simp only [List.append_nil] at hi
  have hc : CatSmt.compileChecks Cat.RC11.program (WitnessSmt.catInputs x) = .ok (WitnessSmt.catTerms x) := rfl
  have hcat := CatSmt.script_holds_iff hi hc
  rw [holds_cat] at hcat
  have ht := typed hs
  change ((WitnessSmt.declarations (Rows p thread)).all _) = true at ht
  simp only [ht, true_and] at hcat
  simp only [blocks, hs, true_and, WitnessSmt.script, WitnessSmt.assertions, holds_append, Staged.localAssertions]
  have he (t : Term) (h : t ∈ WitnessSmt.ranges (Rows p thread) ++ WitnessSmt.baseTerms x) :
      t.eval (declarations (Rows p thread)) ρ = t.eval (WitnessSmt.declarations (Rows p thread)) ρ := by
    simpa only [List.append_nil] using witness_scope g h [] (ρ := ρ)
  simp only [holds_cat, ht, true_and]
  dsimp only [x, Staged.gate] at hcat
  rw [hcat]
  have hbase : CoreCopySmt.Holds (declarations (Rows p thread)) ρ
      (WitnessSmt.ranges (Rows p thread) ++ WitnessSmt.baseTerms x) ↔
      CoreCopySmt.Holds (WitnessSmt.declarations (Rows p thread)) ρ
        (WitnessSmt.ranges (Rows p thread) ++ WitnessSmt.baseTerms x) :=
    ⟨fun h t ht => he t ht ▸ h t ht, fun h t ht => (he t ht).symm ▸ h t ht⟩
  have ha (ts us : List Term) : CoreCopySmt.Holds (declarations (Rows p thread)) ρ (ts ++ us) ↔
      CoreCopySmt.Holds (declarations (Rows p thread)) ρ ts ∧
        CoreCopySmt.Holds (declarations (Rows p thread)) ρ us := by
    simp only [CoreCopySmt.Holds, List.mem_append, or_imp, forall_and]
  rw [ha, hbase]
  exact ⟨fun ⟨⟨ha, hc⟩, hb⟩ => ⟨⟨ha, hb⟩, hc⟩, fun ⟨⟨ha, hb⟩, hc⟩ => ⟨⟨ha, hc⟩, hb⟩⟩

private theorem local_transfer (g : Profile p thread) {ρ : Model} (hs : Sorted (Rows p thread) ρ)
    (hr : @WitnessSmt.InRange (Rows p thread) ρ) (Δ : List (String × Ty)) :
    CoreCopySmt.Holds (declarations (Rows p thread) ++ Δ) ρ (Staged.localAssertions g) ↔
      CoreCopySmt.Holds (declarations (Rows p thread)) ρ (Staged.localAssertions g) := by
  have he (t : Term) (ht : t ∈ Staged.localAssertions g) :
      t.eval (declarations (Rows p thread) ++ Δ) ρ = t.eval (declarations (Rows p thread)) ρ := by
    rcases List.mem_append.mp ht with h | h
    · have h₀ := witness_scope g h [] (ρ := ρ)
      rw [List.append_nil] at h₀
      exact (witness_scope g h Δ).trans h₀.symm
    · obtain ⟨r, _, hm⟩ := List.mem_flatMap.mp h
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hm
      have hv := ScalarRfSmt.eval_selected (sites p thread) g.fixed (fun _ => old_decl)
        (WitnessSmt.decode_represents (typed hs) hr) (agrees g hs) r s
      exact (eval_append (Δ := Δ) (fun _ _ => rfl) hv).trans hv.symm
  exact ⟨fun h t ht => he t ht ▸ h t ht, fun h t ht => (he t ht).symm ▸ h t ht⟩

theorem staged_project (g : Profile p thread) (c : Staged.Compiled g) {ρ : Model}
    (h : (Staged.script g c).Holds ρ) : g.script.Holds ρ := by
  obtain ⟨Δ, hd⟩ := scope g c
  obtain ⟨hl, hc⟩ := (holds_append ..).mp h
  have hs : Sorted (Rows p thread) ρ := List.all_eq_true.mpr fun d hm =>
    List.all_eq_true.mp (holds_cat .. |>.mp hc).1 d (hd ▸ List.mem_append_left Δ hm)
  have hr : @WitnessSmt.InRange (Rows p thread) ρ := (WitnessSmt.ranges_holds_iff (typed hs)).mp fun t ht =>
    witness_scope g (List.mem_append_left _ ht) Δ ▸
      (hd ▸ hl : CoreCopySmt.Holds _ ρ _) t (List.mem_append_left _ (List.mem_append_left _ ht))
  have hi := WitnessSmt.interprets_append (WitnessSmt.decode_represents (typed hs) hr) (Staged.gate g) readDecl
  exact (parts g hs hr).mpr ⟨(local_transfer g hs hr Δ).mp (hd ▸ hl),
    ((CatSmt.Staged.Ordinary.script_holds_iff c hi).mp hc).2⟩

theorem staged_complete (g : Profile p thread) (c : Staged.Compiled g) {ρ : Model} (h : g.script.Holds ρ) :
    ∃ τ, (Staged.script g c).Holds τ ∧ Agrees (declarations (Rows p thread)) ρ τ := by
  obtain ⟨hs, hr, _⟩ := (holds_iff g ρ).mp h
  obtain ⟨hl, hc⟩ := (parts g hs hr).mp h
  have hi := WitnessSmt.interprets_append (WitnessSmt.decode_represents (typed hs) hr) (Staged.gate g) readDecl
  obtain ⟨he, ha⟩ := CatSmt.Staged.Ordinary.script_extension c (List.all_eq_true.mp hs) hi hc
  obtain ⟨Δ, hd⟩ := scope g c
  refine ⟨_, (holds_append ..).mpr ⟨?_, he⟩, ha⟩
  rw [hd]
  exact fun t ht => eval_append ha (hl t ht)

end Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.BodyRead.Smt
