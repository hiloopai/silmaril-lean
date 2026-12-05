module

public import Silmaril.Cerberus.Bmc.CatSmt.Staged.Ordinary.Defs
import Silmaril.Cerberus.Bmc.CatSmt.Thms
import Silmaril.Cerberus.Bmc.CatSmt.Staged.Thms
import Silmaril.Logic.Smt.FiniteGuarded.Staged.Thms

@[expose] public section

namespace Silmaril.Proofs.Cerberus.Bmc.CatSmt.Staged.Ordinary

open Silmaril.Logic.Smt Silmaril.Cerberus.Bmc Cat CatSmt CatSmt.Staged CatSmt.Staged.Ordinary
open FiniteGuarded.Staged (Sorted Agrees Evaluates eval_append)

variable {n : Nat} {ι : Inputs n} {η : Env n} {s : State n} {i : Instruction} {is : List Instruction}
  {ρ τ : Model} {bs : Bindings n} {p : Program} {Γ : List (String × Ty)}

private def Matches (s : State n) (ρ : Model) (ι : Inputs n) (η : Env n) (bs : Bindings n) : Prop :=
  Interprets s.context.decls ρ ι η ∧ ∀ k, Evaluates s.context.decls ρ (s.ref k) (boolRef bs k)

private theorem initial (h : Interprets Γ ρ ι η) : Matches (State.start Γ n) ρ ι η [] :=
  ⟨h, fun _ _ _ => rfl⟩

private theorem congr_model (h : Matches s ρ ι η bs) (ha : Agrees s.context.decls ρ τ) : Matches s τ ι η bs := by
  have lift {t : Term} {v : Val} (he : t.eval s.context.decls ρ = some v) : t.eval s.context.decls τ = some v := by
    simpa only [List.append_nil] using eval_append (Δ := []) ha he
  exact ⟨⟨fun k => lift (h.1.active k), fun q k => lift (h.1.set q k), fun r a b => lift (h.1.rel r a b)⟩,
    fun k a b => lift (h.2 k a b)⟩

private theorem input_eval (h : Matches s ρ ι η bs) (i : Instruction) :
    Evaluates s.context.decls ρ (i.input ι s) (i.value η bs) := by
  cases i with
  | bind k => exact eval_bindingInput h.1 h.2 k.body
  | check k => exact eval_checkInput h.1 h.2 k.body

private theorem next_match (h : Matches s ρ ι η bs) (b : Step ι s i) (hb : b.Holds ρ) :
    Matches (advance b) ρ ι η (boolAdvance η bs i) := by
  refine ⟨push_interprets b (fun _ _ => rfl) h.1, ?_⟩
  intro name
  cases i with
  | check k => exact fun a z => push_eval b (fun _ _ => rfl) (h.2 name a z)
  | bind k =>
    have hn := eval_bindingOutput h.1 h.2 k.body b hb
    simp only [advance, State.ref, boolRef, boolAdvance, readRef, List.lookup_cons]
    cases name == k.name
    · exact fun a z => push_eval b (fun _ _ => rfl) (h.2 name a z)
    · exact hn

private theorem head_verdict (h : Matches s ρ ι η bs) (b : Step ι s i) (hb : b.Holds ρ) :
    (verdict b).map (Term.eval (advance b).context.decls ρ) = (boolVerdict η bs i).map (some ∘ Val.bool) := by
  cases i with
  | bind k => rfl
  | check k =>
    have hv := eval_checkOutput h.1 h.2 k.kind k.body b hb
    exact congrArg (fun v => [v]) hv

private theorem prefixes (t : Trace ι s is) : s.context.decls <+: t.final.decls ∧
    s.context.definitions <+: t.final.definitions := by
  induction t with
  | done s => exact ⟨List.prefix_refl _, List.prefix_refl _⟩
  | step b tail ih =>
    exact ⟨(List.prefix_append _ _).trans ih.1, (List.prefix_append _ _).trans ih.2⟩

private theorem lift_eval {c d : Context} (hp : c.decls <+: d.decls) (ha : Agrees c.decls ρ τ) {t : Term} {x : Val}
    (h : t.eval c.decls ρ = some x) : t.eval d.decls τ = some x := by
  obtain ⟨_, he⟩ := hp
  rw [← he]
  exact eval_append ha h

private theorem lift_verdicts {c d : Context} (hp : c.decls <+: d.decls) (ha : Agrees c.decls ρ τ)
    {ts : List Term} {vals : List Bool} (h : ts.map (Term.eval c.decls ρ) = vals.map (some ∘ Val.bool)) :
    ts.map (Term.eval d.decls τ) = vals.map (some ∘ Val.bool) := by
  rw [← h]
  apply List.map_congr_left
  intro t ht
  have hm := List.mem_map_of_mem (f := Term.eval c.decls ρ) ht
  rw [h] at hm
  obtain ⟨v, _, he⟩ := List.mem_map.mp hm
  rw [← he]
  exact lift_eval hp ha he.symm

-- Establish local truth in the final model from local *sorts* and earlier
-- reference interpretations. This does not assume any intermediate model holds.
private theorem local_holds (b : Step ι s i) (t : Trace ι (advance b) is) (h : Matches s ρ ι η bs)
    (hf : t.final.Holds ρ) : b.Holds ρ := by
  have hd : b.decls <+: t.final.decls := (prefixes t).1
  have hs : Sorted b.decls ρ := fun d hm => hf.1 d (hd.subset hm)
  refine ⟨hs, fun term hm => ?_⟩
  have he := hf.2 term ((prefixes t).2.subset (List.mem_append_right _ hm))
  obtain ⟨v, hv⟩ := FiniteGuarded.Staged.assertions_boolean b hs (input_eval h i) term hm
  rw [lift_eval (c := (advance b).context) (d := t.final) hd (fun _ _ => rfl) hv] at he
  exact hv.trans he

private theorem project_trace (t : Trace ι s is) (h : Matches s ρ ι η bs) (hf : t.final.Holds ρ) :
    t.checks.map (Term.eval t.final.decls ρ) = (ordered η bs is).map (some ∘ Val.bool) := by
  induction t generalizing bs with
  | done s => rfl
  | @step s i is b tail ih =>
    have hb := local_holds b tail h hf
    rw [Trace.final, Trace.checks, ordered, List.map_append, List.map_append, ih (next_match h b hb) hf]
    exact congrArg (· ++ _) (lift_verdicts (prefixes tail).1 (fun _ _ => rfl) (head_verdict h b hb))

private theorem extend_trace (t : Trace ι s is) (hc : s.context.Holds ρ) (h : Matches s ρ ι η bs) :
    let τ := t.extend η bs ρ
    t.final.Holds τ ∧ Agrees s.context.decls ρ τ ∧
      t.checks.map (Term.eval t.final.decls τ) = (ordered η bs is).map (some ∘ Val.bool) := by
  induction t generalizing bs ρ with
  | done s => exact ⟨hc, fun _ _ => rfl, rfl⟩
  | @step s i is b tail ih =>
    have hi := input_eval h i
    obtain ⟨hm, ha⟩ := push_extend b hc hi
    have hn := congr_model h ha
    have hb := FiniteGuarded.Staged.extend_holds b hc.1 hi
    obtain ⟨hf, hmore, he⟩ := ih hm (next_match hn b hb)
    refine ⟨hf, fun d hd => (hmore d (List.mem_append_left _ hd)).trans (ha d hd), ?_⟩
    rw [Trace.final, Trace.extend, Trace.checks, ordered, List.map_append, List.map_append, he]
    exact congrArg (· ++ _) (lift_verdicts (prefixes tail).1 hmore (head_verdict hn b hb))

private theorem ordered_checks (η : Env n) (bs : Bindings n) (cs : List Constraint) :
    ordered η bs (cs.map .check) = cs.map (fun c => c.kind.test ((c.body.eval η (boolRef bs)).guard η.active)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [ordered, boolVerdict, boolAdvance, ih]

private theorem ordered_binds (η : Env n) (bs : Bindings n) (xs : List Binding) (tail : List Instruction) :
    ordered η bs (xs.map .bind ++ tail) = ordered η (xs.foldl (fun bs b => boolAdvance η bs (.bind b)) bs) tail := by
  induction xs generalizing bs with
  | nil => rfl
  | cons b xs ih => exact ih _

theorem preflight_correct (p : Program) (η : Env n) :
    p.evalChecks η = (preflight p).map (fun _ => ordered η [] (instructions p)) := by
  unfold instructions
  rw [ordered_binds, ordered_checks, CatSmt.evalChecks_preflight]
  unfold preflight
  cases p.checkWith (fun _ => ()) (fun _ _ => ()) <;> rfl

theorem cat_error (p : Program) (Γ : List (String × Ty)) (ι : Inputs n) (names : Allocator n) (e : Cat.Error) :
    compile p Γ ι names = .error (.cat e) ↔ preflight p = .error e := by
  unfold compile
  split
  · simp_all
  · cases compileTrace ι names 0 (State.start Γ n) (instructions p) <;> simp_all

theorem project (c : Compiled p Γ ι) (h : Interprets Γ ρ ι η) (hf : c.trace.final.Holds ρ) :
    Sorted Γ ρ ∧ ∃ bs, p.evalChecks η = .ok bs ∧
      c.trace.checks.map (Term.eval c.trace.final.decls ρ) = bs.map (some ∘ Val.bool) := by
  refine ⟨fun d hm => hf.1 d ((prefixes c.trace).1.subset hm), ordered η [] (instructions p), ?_, ?_⟩
  · rw [preflight_correct, c.resolves]; rfl
  · exact project_trace c.trace (initial h) hf

theorem extend (c : Compiled p Γ ι) (hs : Sorted Γ ρ) (h : Interprets Γ ρ ι η) :
    let τ := c.trace.extend η [] ρ
    c.trace.final.Holds τ ∧ Agrees Γ ρ τ ∧ Interprets Γ τ ι η ∧
      ∃ bs, p.evalChecks η = .ok bs ∧ c.trace.checks.map (Term.eval c.trace.final.decls τ) = bs.map (some ∘ Val.bool) := by
  have hi : (State.start Γ n).context.Holds ρ := ⟨hs, fun _ hm => False.elim (List.not_mem_nil hm)⟩
  obtain ⟨hf, ha, he⟩ := extend_trace c.trace hi (initial h)
  refine ⟨hf, ha, (congr_model (initial h) ha).1, ordered η [] (instructions p), ?_, he⟩
  rw [preflight_correct, c.resolves]; rfl

theorem cat_error_iff (p : Program) (Γ : List (String × Ty)) (ι : Inputs n) (names : Allocator n) (e : Cat.Error)
    (η : Env n) : compile p Γ ι names = .error (.cat e) ↔ p.evalChecks η = .error e := by
  rw [cat_error, preflight_correct]
  cases preflight p <;> simp [Except.map]

private theorem script_blocks (c : Compiled p Γ ι) : c.script.Holds ρ ↔
    c.trace.final.Holds ρ ∧ ∀ t ∈ c.trace.checks, t.eval c.trace.final.decls ρ = some (.bool true) := by
  have hnil (xs : List Term) : xs.filterMap (fun _ => (none : Option (String × Ty))) = [] :=
    List.filterMap_eq_nil_iff.mpr fun _ _ => rfl
  simp [Compiled.script, CatSmt.script, Script.Holds, Script.decls, Script.asserts, Context.Holds, Sorted,
    List.filterMap_map, List.filterMap_append, List.all_eq_true, Function.comp_def, hnil, and_assoc]

theorem script_holds_iff (c : Compiled p Γ ι) (h : Interprets Γ ρ ι η) : c.script.Holds ρ ↔
    c.trace.final.Holds ρ ∧ ∃ bs, p.evalChecks η = .ok bs ∧ bs.all id = true := by
  rw [script_blocks]
  apply and_congr_right
  intro hf
  obtain ⟨_, bs, hb, he⟩ := project c h hf
  rw [hb]
  have he' := congrArg (fun vs : List (Option Val) => vs.all (· == some (.bool true))) he
  have hs (b : Bool) : ((some (.bool b) : Option Val) == some (.bool true)) = b := by cases b <;> rfl
  simp only [List.all_map, Function.comp_def, hs] at he'
  simp only [Except.ok.injEq, exists_eq_left']
  change _ ↔ (bs.all fun x => x) = true
  rw [← he', List.all_eq_true]
  simp only [beq_iff_eq]

theorem script_extension (c : Compiled p Γ ι) (hs : Sorted Γ ρ) (h : Interprets Γ ρ ι η)
    (hp : ∃ bs, p.evalChecks η = .ok bs ∧ bs.all id = true) :
    (c.script.Holds (c.trace.extend η [] ρ)) ∧ Agrees Γ ρ (c.trace.extend η [] ρ) := by
  obtain ⟨hf, ha, hi, _⟩ := extend c hs h
  exact ⟨(script_holds_iff c hi).mpr ⟨hf,hp⟩, ha⟩

end Silmaril.Proofs.Cerberus.Bmc.CatSmt.Staged.Ordinary
