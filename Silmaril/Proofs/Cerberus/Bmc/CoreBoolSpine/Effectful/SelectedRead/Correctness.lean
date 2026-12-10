module

public import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Defs
public import Silmaril.Logic.Smt.FiniteGuarded.Staged.Defs
import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.Metadata.Thms
import Silmaril.Cerberus.Bmc.InitializedGuardReadout.Trace.Thms
import Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Selected.Thms
import Silmaril.Cerberus.Bmc.WitnessSmt.Thms
import Silmaril.Cerberus.Bmc.BaseWitness.Thms

public section
namespace Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Proofs

open Core Core.Dynamics Preexec PreexecCat CoreActionMetadata CheckedMetadata
open PreexecSmt.FiniteValuations Silmaril.Logic.Smt

variable {a : Type} {s : Source a} {deps : DependencyCandidates} {r : Result Codec.wireModel a}

private theorem origin (s : Source a) : occurrences [] s.expr = [([0], s.load)] := by
  simp [Source.expr, occurrences, CoreAdapter.child]

private theorem admit_input (s : Source a) :
    admit [s.input] 0 (.mk (M := Codec.wireModel) s.guardAnn .boolean (.sym s.input)) =
      some ⟨[s.input], fun v => v 0⟩ := by
  simp [admit, inputKeys, freeRefs, guardRefs, hasKey, compile, CoreGuard.produce,
    CoreGuard.certify, bindings]
  split <;> simp_all
  rename_i g hg
  rw [ite_eq_left rfl] at hg
  exact (Option.some.inj hg).symm

private structure Facts (s : Source a) (r : Result Codec.wireModel a) : Prop where
  keys : r.plan.keys = [s.input]
  rows : r.generated.rows = [([0], ⟨0, polarityTag s.pol, .load (orderTag s.order)⟩)]
  inventory : ids r.generated.preexec = [0]
  initial : r.generated.preexec.initialActions = []
  guard : ∀ b, r.plan.guard (fun _ => b) = b
  active : ∀ b, activeB r.generated.preexec (fun _ => b) 0 = b

-- Reduce the two recursive syntax traversals at their public equations.
-- The remaining computation is the ordinary checked generator itself.
private theorem generated (s : Source a) (deps : DependencyCandidates) :
    ∃ r, CheckedMetadata.generate [s.input] 0 s.expr deps = some r ∧ Facts s r := by
  rw [CheckedMetadata.generate, origin]
  simp only [Effectful.lower, prepare, Source.expr, view, Option.bind_eq_bind, Option.bind_some, admit_input]
  cases s with
  | mk input ptr ty order pol loc payload otherwise branchAnn guardAnn loadAnn typeAnn ptrAnn pureAnn =>
    cases pol <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun b => by cases b <;> rfl⟩

private theorem facts (h : CheckedMetadata.generate [s.input] 0 s.expr deps = some r) : Facts s r := by
  obtain ⟨_, hg, f⟩ := generated s deps
  exact Option.some.inj (hg.symm.trans h) ▸ f

theorem succeeds (s : Source a) (deps : DependencyCandidates) :
    ∃ r, CheckedMetadata.generate [s.input] 0 s.expr deps = some r :=
  (generated s deps).imp fun _ h => h.1

private theorem tag_iff {k : Nat} (hk : k = 1) (ρ : Model) (b : Bool) :
    ρ (Selected.tagName 0) = .bool b ↔
      FiniteGuarded.Staged.Sorted (Selected.tagDecls k) ρ ∧ Selected.decodeTags k ρ = fun _ => b := by
  subst k
  constructor
  · intro h
    constructor
    · intro d hd
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
      simp [h, Silmaril.Logic.Smt.Val.hasSort]
    · funext i
      simp [Selected.decodeTags, Selected.readBool, h]
  · rintro ⟨hs, hd⟩
    have sort := hs (Selected.tagName 0, .bool) (List.mem_ofFn.mpr ⟨0, rfl⟩)
    have bit := congrFun hd 0
    change Selected.readBool ρ (Selected.tagName 0) = b at bit
    cases hc : ρ (Selected.tagName 0) <;> simp_all [Selected.readBool, Silmaril.Logic.Smt.Val.hasSort]

private theorem vertex (f : Facts s r) (i : Vertex r.generated.preexec) :
    actionId r.generated.preexec i = 0 ∧
    r.generated.entry i = ⟨0, polarityTag s.pol, .load (orderTag s.order)⟩ := by
  have hi : i.val = 0 := by
    have hl : i.val < 1 := lt_of_lt_of_eq i.isLt (congrArg List.length f.inventory)
    exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hl)
  constructor
  · simp [actionId, hi, f.inventory]
  · simp [Generated.entry, Generated.row, hi, f.rows]

theorem readout (h : CheckedMetadata.generate [s.input] 0 s.expr deps = some r)
    (file : Program) (env : Env) (fuel : Nat) {b : Bool} {ρ : Model}
    (he : env.lookup s.input = some (boolean b)) (ht : ρ (Selected.tagName 0) = .bool b) :
    Readout s r file env (fuel + 1) b ρ := by
  have f := facts h
  have hd := ((tag_iff (congrArg List.length f.keys) ρ b).mp ht).2
  have ev : evalUpdate ∅ (fuel + 1) file (.mk s.guardAnn () (.sym s.input)) env = .ok (boolean b) := by
    simp [evalUpdate, he]
    rfl
  refine ⟨f.keys, hd, by rw [hd, f.guard], ev, ?_, origin s, f.rows, f.inventory, ?_, ?_⟩
  · intro visits
    have t : InitializedGuardReadout.Trace file (fuel + 1) (fun _ => none) env [] s.expr
        (if b then [(([0], s.load), env)] else []) := by
      refine .branch (b := b) ⟨_, .sym _ _, ev⟩ ?_
      cases b
      · exact .pure
      · exact .action
    exact ⟨fun hv => InitializedGuardReadout.Trace.unique hv t, fun eq => eq ▸ t⟩
  · rw [f.inventory, hd]
    rw [List.filter_cons, f.active]
    simp
  · intro i
    obtain ⟨hid, hentry⟩ := vertex f i
    refine ⟨hid, hentry, fun loc val => ⟨?_, ?_⟩⟩
    · simp [Result.metadata, hentry]
    · change activeB r.generated.preexec _ (actionId r.generated.preexec i) = b
      rw [hid, hd, f.active]

variable (loc : Cat.Matrix (ids r.generated.preexec).length)
  (val : BaseWitness.ValueFacts (ids r.generated.preexec).length)

theorem partition (h : CheckedMetadata.generate [s.input] 0 s.expr deps = some r) :
    (r.metadata loc val).checkPartition = true := by
  have f := facts h
  apply List.all_eq_true.mpr
  intro i _
  simp [PreexecSmt.Metadata.candidate, Result.metadata, f.initial]

theorem holds_iff (h : CheckedMetadata.generate [s.input] 0 s.expr deps = some r)
    (file : Program) (env : Env) (fuel : Nat) {b : Bool}
    (he : env.lookup s.input = some (boolean b)) (ρ : Model) :
    AtInput r loc val b ρ ↔
      FiniteGuarded.Staged.Sorted (Selected.tagDecls r.plan.keys.length) ρ ∧
      Readout s r file env (fuel + 1) b ρ ∧
      ∃ hr : @WitnessSmt.InRange (ids r.generated.preexec).length ρ,
        WitnessSmt.Represents ρ (WitnessSmt.decode ρ hr) ∧
        WitnessSmt.Passes ((r.metadata loc val).fixed (fun _ => b)) (WitnessSmt.decode ρ hr) := by
  constructor
  · rintro ⟨hm, ht⟩
    have out := readout h file env fuel he ht
    obtain ⟨hs, hf⟩ := (Selected.holds_iff _ _).mp hm
    rw [out.decoded] at hf
    exact ⟨hs, out, WitnessSmt.decode_of_holds hf⟩
  · rintro ⟨hs, out, hr, rep, pass⟩
    refine ⟨(Selected.holds_iff _ _).mpr ⟨hs, ?_⟩,
      (tag_iff (congrArg List.length out.keys) ρ b).mpr ⟨hs, out.decoded⟩⟩
    rw [out.decoded]
    exact (rep.script_holds_iff _).mpr pass

theorem sat_iff (h : CheckedMetadata.generate [s.input] 0 s.expr deps = some r) (b : Bool) :
    (∃ ρ, AtInput r loc val b ρ) ↔
      ∃ w, WitnessSmt.Passes ((r.metadata loc val).fixed (fun _ => b)) w := by
  have hk : r.plan.keys.length = 1 := congrArg List.length (facts h).keys
  let m := r.metadata loc val
  constructor
  · rintro ⟨ρ, hm, ht⟩
    have hf := ((Selected.holds_iff m ρ).mp hm).2
    rw [((tag_iff hk ρ b).mp ht).2] at hf
    exact (WitnessSmt.script_sat_iff _).mp ⟨ρ, hf⟩
  · rintro ⟨w, hw⟩
    have hf : (m.script (fun _ => b)).Holds (WitnessSmt.encode w) :=
      ((WitnessSmt.encode_represents w).script_holds_iff _).mpr hw
    obtain ⟨hm, hd, _⟩ := Selected.extend m hf
    exact ⟨_, hm, (tag_iff hk _ b).mpr ⟨((Selected.holds_iff m _).mp hm).1, hd⟩⟩

theorem no_writer (h : CheckedMetadata.generate [s.input] 0 s.expr deps = some r) :
    ¬ ∃ ρ, AtInput r loc val true ρ := by
  rw [sat_iff loc val h]
  rintro ⟨w, hw⟩
  have f := facts h
  let i : Vertex r.generated.preexec := ⟨0, by simp [f.inventory]⟩
  let x := (r.metadata loc val).fixed (fun _ => true)
  have kind (j : Vertex r.generated.preexec) : x.kind j = .load := by
    change (r.generated.entry j).form.kind = _
    rw [(vertex f j).2]
    rfl
  have act : x.active i = true := by
    change activeB r.generated.preexec (fun _ => true) (actionId r.generated.preexec i) = true
    rw [(vertex f i).1, f.active]
  have valid := (BaseWitness.check_iff (x.witness w) x.active x.initial).mp hw.1
  have src := (valid.1 i ⟨by change (x.kind i).isRead = true; rw [kind]; rfl, act⟩).1
  change (x.kind (w.rf i)).isWrite = true at src
  rw [kind] at src
  contradiction

theorem realizes (h : CheckedMetadata.generate [s.input] 0 s.expr deps = some r)
    {ρ : Model} (hm : (Selected.script (r.metadata loc val)).Holds ρ) :
    ρ (Selected.tagName 0) = .bool false ∧
    ∃ env : Env, env.lookup s.input = some (boolean false) ∧
      ∀ file fuel, Readout s r file env (fuel + 1) false ρ := by
  have lower := (CheckedMetadata.generate_exact _ _ _ _ _ h).1
  obtain ⟨_, env, _, _, _, bound, _⟩ := selected_guard_realizes lower (r.metadata loc val) hm
  have keys := (facts h).keys
  have hk : r.plan.keys.length = 1 := congrArg List.length keys
  let i : Fin r.plan.keys.length := ⟨0, by omega⟩
  have hs := ((Selected.holds_iff _ _).mp hm).1
  have sort := hs (Selected.tagName 0, .bool) (List.mem_ofFn.mpr ⟨i, rfl⟩)
  have ht : ρ (Selected.tagName 0) = .bool false := by
    cases hc : ρ (Selected.tagName 0) with
    | bool b =>
      cases b
      · rfl
      · exact (no_writer loc val h ⟨ρ, hm, hc⟩).elim
    | int _ | bv _ _ => simp [hc, Silmaril.Logic.Smt.Val.hasSort] at sort
  have key : r.plan.keys.get i = s.input :=
    List.mem_singleton.mp (keys ▸ List.get_mem r.plan.keys i)
  have he := bound i
  rw [key, ((tag_iff hk ρ false).mp ht).2] at he
  exact ⟨ht, env, he, fun file fuel => readout h file env fuel he ht⟩

end Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Proofs
