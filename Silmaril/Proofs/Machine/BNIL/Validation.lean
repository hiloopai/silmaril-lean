module

public import Silmaril.Proofs.Machine.BNIL.Locals

@[expose] public section

namespace Silmaril.Proofs.Machine.BNIL.Simulation

open Silmaril.Machine.BNIL

def CallWF (p : Program) (fn : Function) (id : Nat) (args : List Expr) : Prop :=
  (∃ callee, p.functions[id]? = some callee ∧ callee.params.length = args.length) ∧
  ∀ e ∈ args, e.validate fn.locals = .ok ()

def StmtWF (p : Program) (fn : Function) : Stmt → Prop
  | .assign dst e => dst < fn.locals ∧ e.validate fn.locals = .ok ()
  | .load dst w _ addr => dst < fn.locals ∧ 0 < w ∧ w ≤ 8 ∧
      addr.validate fn.locals = .ok () ∧ addr.width = 64
  | .store w _ addr e => 0 < w ∧ w ≤ 8 ∧ addr.validate fn.locals = .ok () ∧
      addr.width = 64 ∧ e.validate fn.locals = .ok () ∧ e.width = 8 * w
  | .call dst id args => dst < fn.locals ∧ CallWF p fn id args

def TermWF (p : Program) (fn : Function) : Term → Prop
  | .condBr e _ _ => e.validate fn.locals = .ok () ∧ e.width = 1
  | .ret e => e.validate fn.locals = .ok ()
  | .tailCall id args => CallWF p fn id args
  | .br _ | .trap => True

/-- Each successor is found by the exact search used by the interpreter.
    The selected phi input is in bounds for every incoming edge. -/
def EdgeWF (fn : Function) (prev dst : Nat) : Prop :=
  ∃ target, fn.blocks.find? (·.label == dst) = some target ∧
    ValidPhis fn.locals prev target.phis

structure BlockWF (p : Program) (fn : Function) (b : Block) : Prop where
  stmts : ∀ stmt ∈ b.body, StmtWF p fn stmt
  term : TermWF p fn b.term
  edges : ∀ pc ∈ b.term.successors, EdgeWF fn b.label pc

structure FunctionWF (p : Program) (fn : Function) : Prop where
  params : ∀ i ∈ fn.params, i < fn.locals
  first : ∃ first, fn.blocks[0]? = some first ∧
    fn.blocks.find? (·.label == first.label) = some first ∧ first.phis = []
  blocks : ∀ b ∈ fn.blocks, BlockWF p fn b

private theorem check_bind {α : Type} {m : Except String PUnit} {k : PUnit → Except String α}
    {r : α} : (m >>= k) = .ok r ↔ m = .ok () ∧ k () = .ok r := by
  cases m with
  | error => simp [bind, Except.bind]
  | ok v => cases v; simp [bind, Except.bind]

private theorem throw_error {α : Type} (msg : String) :
    (throw msg : Except String α) = .error msg := rfl

private theorem error_bind {α β : Type} {k : α → Except String β} {msg : String} :
    ((Except.error msg : Except String α) >>= k) = .error msg := rfl

private theorem ok_if {α : Type} {c : Prop} [Decidable c] {m : Except String α}
    {msg : String} {x : α} :
    (if c then m else .error msg) = .ok x ↔ c ∧ m = .ok x := by
  by_cases hc : c <;> simp [hc]

private theorem ok_unless {α : Type} {c : Prop} [Decidable c] {m : Except String α}
    {msg : String} {x : α} :
    (if c then .error msg else m) = .ok x ↔ ¬c ∧ m = .ok x := by
  by_cases hc : c <;> simp [hc]

private theorem ok_pure {α : Type} {v x : α} :
    (pure v : Except String α) = .ok x ↔ v = x := by
  simp [pure, Except.pure]

private theorem checked_list {α : Type} {xs : List α}
    {body : α → PUnit → Except String (ForInStep PUnit)} (P : α → Prop)
    (valid : forIn xs () body = .ok ())
    (each : ∀ x ∈ xs, ∀ r, body x () = .ok r → r = .yield () ∧ P x) :
    ∀ x ∈ xs, P x := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.forIn_cons] at valid
    cases h : body a () with
    | error => rw [h] at valid; cases valid
    | ok r =>
      obtain ⟨rfl, pa⟩ := each a List.mem_cons_self r h
      rw [h] at valid
      have rest := ih valid (fun x hx => each x (List.mem_cons_of_mem _ hx))
      exact List.forall_mem_cons.mpr ⟨pa, rest⟩

private theorem checked_array {α : Type} {xs : Array α}
    {body : α → PUnit → Except String (ForInStep PUnit)} (P : α → Prop)
    (valid : forIn xs () body = .ok ())
    (each : ∀ x ∈ xs, ∀ r, body x () = .ok r → r = .yield () ∧ P x) :
    ∀ x ∈ xs, P x := by
  rw [← Array.forIn_toList] at valid
  simpa using checked_list P valid (by simpa using each)

private theorem checked_args {args : List Expr} {n : Nat}
    (h : args.forM (Expr.validate n) = (.ok () : Except String PUnit)) :
    ∀ e ∈ args, e.validate n = .ok () := by
  induction args with
  | nil => simp
  | cons e es ih =>
    rw [List.forM, check_bind] at h
    exact List.forall_mem_cons.mpr ⟨h.1, ih h.2⟩

private structure CheckedBlock (p : Program) (fn : Function) (b : Block) : Prop where
  entry : b.label = fn.blocks[0]!.label → b.phis = []
  phis : ∀ pred ∈ fn.blocks, b.label ∈ pred.term.successors →
    ValidPhis fn.locals pred.label b.phis
  stmts : ∀ stmt ∈ b.body, StmtWF p fn stmt
  targets : ∀ pc ∈ b.term.successors, pc ∈ fn.blocks.toList.map (·.label)
  term : TermWF p fn b.term

private theorem checked_function {p : Program} {fn : Function}
    (existsBlock : (!(fn.blocks.toList.map (·.label)).isEmpty) = true)
    (params : ∀ i ∈ fn.params, i < fn.locals)
    (blocks : ∀ b ∈ fn.blocks, CheckedBlock p fn b) : FunctionWF p fn := by
  refine ⟨params, ?_, ?_⟩
  · cases h : fn.blocks.toList with
    | nil => simp [h] at existsBlock
    | cons first rest =>
      have firstAt : fn.blocks[0]? = some first := by
        rw [← Array.getElem?_toList, h]
        rfl
      have entry := (blocks first (Array.mem_iff_getElem?.mpr ⟨0, firstAt⟩)).entry
      refine ⟨first, firstAt, ?_, entry ?_⟩
      · simp [← Array.find?_toList, h]
      · rw [getElem!_def, firstAt]
  · intro b hb
    have info := blocks b hb
    refine ⟨info.stmts, info.term, ?_⟩
    intro pc edge
    cases found : fn.blocks.find? (·.label == pc) with
    | none =>
      obtain ⟨dst, mem, label⟩ := List.mem_map.mp (info.targets pc edge)
      exact False.elim (Array.find?_eq_none.mp found dst (by simpa using mem) (by simp [label]))
    | some dst =>
      have label : dst.label = pc := by simpa using Array.find?_some found
      exact ⟨dst, found, (blocks dst (Array.mem_of_find?_eq_some found)).phis b hb (label ▸ edge)⟩

private theorem checked_phi {phi : Phi} {pred n : Nat}
    (present : phi.incoming.any (·.1 == pred) = true)
    (bound : ∀ x ∈ phi.incoming, x.2 < n) :
    ∃ src, phi.incoming.find? (·.1 == pred) = some (pred, src) ∧ src < n := by
  cases find : phi.incoming.find? (·.1 == pred) with
  | none =>
    obtain ⟨x, hx, eq⟩ := List.any_eq_true.mp present
    exact False.elim (List.find?_eq_none.mp find x hx eq)
  | some x =>
    obtain ⟨i, src⟩ := x
    have hi : i = pred := by simpa using List.find?_some find
    exact ⟨src, by rw [hi], bound _ (List.mem_of_find?_eq_some find)⟩

private theorem checked_call {p : Program} {fn : Function} {id : Nat} {args : List Expr}
    (h : (match p.functions[id]? with
      | some callee =>
        if args.length = callee.params.length then args.forM (Expr.validate fn.locals)
        else .error "wrong argument count"
      | _ => .error "unknown callee") = (.ok () : Except String PUnit)) :
    CallWF p fn id args := by
  cases lookup : p.functions[id]? with
  | none => rw [lookup] at h; cases h
  | some callee =>
    simp only [lookup, ok_if] at h
    exact ⟨⟨callee, lookup, h.1.symm⟩, checked_args h.2⟩

/-- Validation of one target gives the function and every block a static
    interface, independently of execution and the initial memory. -/
theorem functionWF {p : Program} {id : Nat} {fn : Function}
    (valid : p.validate = .ok ()) (lookup : p.functions[id]? = some fn) : FunctionWF p fn := by
  simp only [Program.validate, check_bind, throw_error, error_bind, ok_pure] at valid
  refine checked_array (FunctionWF p) valid.1 ?_ fn (Array.mem_iff_getElem?.mpr ⟨id, lookup⟩)
  intro f hf r h
  simp only [check_bind, ok_if, ok_pure, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at h
  clear valid
  obtain ⟨⟨existsBlock, _⟩, ⟨_, params⟩, checked, rfl⟩ := h
  refine ⟨rfl, checked_function existsBlock params ?_⟩
  refine checked_array (CheckedBlock p f) checked ?_
  intro b hb step h
  clear checked
  simp only [check_bind, ok_if, ok_unless] at h
  obtain ⟨⟨_, dests⟩, entry, phis, stmts, targets, term⟩ := h
  have validated : ∀ stmt ∈ b.body, StmtWF p f stmt := by
    refine checked_list (StmtWF p f) stmts ?_
    intro stmt _ out hs
    clear phis stmts term
    cases stmt <;> simp only [ok_if, check_bind, ok_pure] at hs
    · obtain ⟨dst, valid, rfl⟩ := hs
      exact ⟨rfl, dst, valid⟩
    · obtain ⟨dst, ⟨addr, ⟨⟨width, pos⟩, bound⟩, _⟩, rfl⟩ := hs
      exact ⟨rfl, dst, pos, bound, addr, width⟩
    · obtain ⟨⟨addr, ⟨⟨width, pos⟩, bound⟩, _⟩, value, payload, rfl⟩ := hs
      exact ⟨rfl, pos, bound, addr, width, value, payload⟩
    · obtain ⟨dst, call, rfl⟩ := hs
      exact ⟨rfl, dst, checked_call call⟩
  have ht : step = .yield () ∧ TermWF p f b.term := by
    cases eq : b.term <;> simp only [eq, check_bind, ok_if, ok_pure] at term
    · exact ⟨term.symm, trivial⟩
    · exact ⟨term.2.2.symm, term.1, term.2.1⟩
    · exact ⟨term.2.symm, term.1⟩
    · exact ⟨term.2.symm, checked_call term.1⟩
    · exact ⟨term.symm, trivial⟩
  refine ⟨ht.1, ?_, ?_, validated, ?_, ht.2⟩
  · intro label
    apply List.isEmpty_iff.mp
    cases he : b.phis.isEmpty with
    | false => exact False.elim (entry ⟨label, by rw [he]; rfl⟩)
    | true => rfl
  · intro pred mem edge
    unfold ValidPhis
    refine checked_list _ phis ?_
    intro phi hp result h
    simp only [ok_if, ok_pure] at h
    obtain ⟨⟨⟨_, inputs⟩, bound⟩, rfl⟩ := h
    refine ⟨rfl, dests _ (List.mem_map.mpr ⟨phi, hp, rfl⟩), checked_phi (inputs pred.label ?_) bound⟩
    exact List.mem_filterMap.mpr ⟨pred, by simpa using mem, by simp [edge]⟩
  · exact fun pc edge => List.contains_iff_mem.mp (targets pc edge)

/-- A validated store permits the emitter's explicit truncation to the
    payload width. Equality of the two widths is allowed by the source. -/
theorem store_cast_valid {w n : Nat} {e : Expr} (pos : 0 < w) (bound : w ≤ 8)
    (valid : e.validate n = .ok ()) (width : e.width = 8 * w) :
    (Expr.cast .trunc (8 * w) e).validate n = .ok () := by
  have lower : 0 < 8 * w := by omega
  have upper : 8 * w ≤ 64 := by omega
  simp [Expr.validate, valid, lower, upper, width, bind, Except.bind]
  rfl

end Silmaril.Proofs.Machine.BNIL.Simulation
