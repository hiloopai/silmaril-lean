module

public import Silmaril.Wasm.Execution.ForthEngine.Source.Providers
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Source.Actions
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Source.Providers
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Source.Control
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Source.Layout
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Source.Execution
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Source.Extension

/-! # Correctness of resident Forth assembly and execution -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Source

variable {p : Program} {r : Resident} {ws : Words.Table} {text : String} {limit : Nat}
variable {k : Cont} {i : Nat} {s : State} {t : Machine.State}

/-- Assembly emits precisely the size used to compute definition addresses. -/
theorem Block.length_emit (d : Directory) (b : Block) (i : Nat) :
    (b.emit d i).length = b.width :=
  Proofs.length_emit d b i

/-- A block works in any larger program at any position with a valid
continuation. This covers nested loops without an unfolding bound. -/
theorem Block.located_start (b : Block)
    (h : Span r i (b.emit r.directory i)) (ok : b.check r.directory.size = .ok ())
    (rest : Located r k (i+b.width)) : Located r (b.start k) i :=
  Proofs.located_start b h ok rest

theorem Located.fetch (h : Located r k i) : Fetch r k.view i := Proofs.fetch h

theorem Located.lt_length (h : Located r k i) : i < r.code.length := Proofs.located_lt h

/-- No live or saved instruction index is truncated by i32 encoding. -/
theorem Located.addr_toNat (h : Located r k i) (l : Layout p r) : (addr i).toNat = i :=
  Proofs.addr_nat l h

/-- With valid ordinals the only assembly limit is the number of emitted
instructions. Recursion and possible stack faults do not affect acceptance. -/
theorem assemble_success_iff (p : Program) (limit : Nat) :
    (∃ r, assemble p limit = .ok r) ↔
      p.size ≤ min limit maxSlots.toNat ∧ checkAll p.blocks.length p.blocks = .ok () :=
  Proofs.assemble_success_iff p limit

theorem assemble_layout (ok : assemble p limit = .ok r) :
    Layout p r ∧ r.code.length ≤ limit :=
  Proofs.assemble_layout ok

theorem compile_layout (ok : compile ws text limit = .ok r) :
    ∃ p, parse ws text = .ok p ∧ Layout p r ∧ r.code.length ≤ limit :=
  Proofs.compile_layout ok

/-- Including previously bound ordinals whose source name has since been redefined. -/
theorem Layout.resolved (l : Layout p r) {n : Nat} (hn : n < r.directory.size) :
    ∃ name b, p.blocks[n]? = some (name, b) ∧ Located r (b.start .ret) (position r.directory n) :=
  Proofs.resolved l hn

/-- Both lookups miss or both select corresponding definitions. -/
theorem Layout.named (l : Layout p r) (name : String) :
    (p.body? name = none ∧ r.entry? name = none) ∨
    ∃ b j, p.body? name = some b ∧ r.entry? name = some (addr j) ∧ Located r (b.start .ret) j :=
  Proofs.named l name

/-- Re-enter any named word, even after suspension or failure. Only code
identity is required. Data survives and the saved return stack is cleared. -/
theorem Layout.enter_named (l : Layout p r) {name : String} {pc : Cell}
    (hn : r.entry? name = some pc) (hc : t.code = r.code) :
    ∃ body, p.body? name = some body ∧ (Machine.enter t pc).2 = .ok ∧
      Related r (body.enter t.data) (Machine.enter t pc).1 :=
  Proofs.enter_named l hn hc

theorem Layout.start (l : Layout p r) (input : List Cell) :
    Related r (p.main.enter input) ⟨r.code, r.entry, input, []⟩ :=
  ⟨rfl, rfl, l.main, .nil⟩

/-- The machine checks the whole source action before committing a new stack. -/
theorem dispatch_data (b : Bounds) (env : Machine.Env) (t : Machine.State)
    (a : Action) (h : a.op ≠ .builtin) :
    Machine.dispatch b env t a.op a.imm = .done (applyResult t (dataStep b env a t.data)) :=
  Proofs.dispatch_data b env t a h

/-- This step does not invoke the provider. Both sides expose the same
request and accept every corresponding reply. Observations may vary by step. -/
theorem Layout.open_agrees (l : Layout p r) (h : Related r s t) (b : Bounds) (env : Machine.Env) :
    OpenAgree r s t (openStep p b env s) (Machine.openStep b env t) :=
  Proofs.open_agrees l h b env

theorem Layout.step_agrees (l : Layout p r) (h : Related r s t) (b : Bounds) (env : Machine.Env) :
    Agree r (step p b env s) (Machine.step b env t) :=
  Proofs.step_agrees l h b env

/-- For every budget, including zero, equality of statuses and stacks
and correspondence of all saved continuations. Faults preserve the
failing instruction's state. The resulting relation supports resumption. -/
theorem Layout.run_agrees (l : Layout p r) (h : Related r s t) (b : Bounds) (env : Machine.Env)
    (fuel : Nat) : Agree r (run p b env fuel s) (Machine.run b env fuel t) :=
  Proofs.run_agrees l h b env fuel

/-- Assembly excludes malformed instruction fetches, targets and returns.
The guarantee also holds for states reached after earlier suspensions. -/
theorem Layout.run_control (l : Layout p r) (h : Related r s t) (b : Bounds)
    (env : Machine.Env) (fuel : Nat) :
    (Machine.run b env fuel t).2 ≠ .badPC ∧ (Machine.run b env fuel t).2 ≠ .badOp :=
  Proofs.run_control l h fuel

/-- Compilation is independent of the input, return and data capacities,
allocation decisions, provider interpretation and execution budget. -/
theorem compile_correct (ok : compile ws text limit = .ok r) :
    ∃ p, parse ws text = .ok p ∧ ∀ b env fuel input,
      Agree r (run p b env fuel (p.main.enter input))
        (Machine.run b env fuel ⟨r.code, r.entry, input, []⟩) := by
  obtain ⟨p, hp, l, _⟩ := compile_layout ok
  exact ⟨p, hp, fun b env fuel input => l.run_agrees (l.start input) b env fuel⟩

/-- Equality of finite results in both directions. Taking the negation
for every nonzero status also characterizes continued execution. -/
theorem Layout.result_iff (l : Layout p r) (h : Related r s t) (b : Bounds) (env : Machine.Env)
    (status : Status) (xs : List Cell) :
    (∃ n, (run p b env n s).2 = status ∧ (run p b env n s).1.data = xs) ↔
    (∃ n, (Machine.run b env n t).2 = status ∧ (Machine.run b env n t).1.data = xs) := by
  have h' := l.run_agrees h b env
  simp only [fun n => (h' n).1, fun n => (h' n).2.data]

/-- Strong bisimulation for varying allocation decisions, registration and
provider state. Both directions preserve the signal (including thrown payloads),
actual page count, provider world and related logical states. -/
theorem Layout.bisimulation {W E : Type} {c : Config W} {d : Machine.Config W}
    (l : Layout p r) (h : ConfigRel r c d)
    (b : Bounds) (arity : W → Cell → Option (Nat × Nat)) (provider : Machine.Provider W E)
    (permit : Nat → Bool) (sig : Machine.Signal E) :
    (∀ c', Transition p b arity provider permit c c' sig →
      ∃ d', Machine.Transition b arity provider permit d d' sig ∧ ConfigRel r c' d') ∧
    (∀ d', Machine.Transition b arity provider permit d d' sig →
      ∃ c', Transition p b arity provider permit c c' sig ∧ ConfigRel r c' d') :=
  Proofs.bisimulation l h b arity provider permit sig

section Incremental

variable {old new : Resident} {q : Program} {x : Extension}

/-- Earlier calls, joins and back edges keep their addresses. -/
theorem Extends.located (h : Extends old new) (l : Located old k i) : Located new k i :=
  Proofs.extend_located h l

/-- Appending the exact suffix preserves a suspended state, including
its return stack. No relocated or recomputed return addresses are needed. -/
theorem Extends.related (h : Extends old new) (l : Related old s t) :
    Related new s { t with code := new.code } :=
  ⟨rfl, l.data, h.located l.current, l.saved.imp (fun _ _ hk => h.located hk)⟩

theorem Layout.assembleMore_sound (l : Layout p old) (ok : old.assembleMore q limit = .ok x) :
    Appended p q old x limit :=
  Proofs.assembleMore_sound l ok

/-- The postcondition supplies a new layout, so this result applies
inductively to any number of successful extensions. -/
theorem Layout.extend_sound (l : Layout p old) (h : old.extend ws text limit = .ok x) :
    ∃ q, readAfter (old.directory.toList.map Prod.fst) ws text = .ok q ∧ Appended p q old x limit :=
  Proofs.extend_sound l h

/-- After loading the suffix, the new top level can be entered on the
current data stack. It runs in the combined dictionary. -/
theorem Appended.enter (h : Appended p q old x limit) (hc : t.code = x.resident.code) :
    (Machine.enter t x.entry).2 = .ok ∧
      Related x.resident (q.main.enter t.data) (Machine.enter t x.entry).1 := by
  simp only [Machine.enter, hc, h.entry.lt_length, ↓reduceIte]
  exact ⟨True.intro, rfl, rfl, h.entry, .nil⟩

theorem Appended.run_agrees (h : Appended p q old x limit) (hc : t.code = x.resident.code)
    (b : Bounds) (env : Machine.Env) (fuel : Nat) :
    Agree x.resident (run (p.join q) b env fuel (q.main.enter t.data))
      (Machine.run b env fuel (Machine.enter t x.entry).1) :=
  h.layout.run_agrees (h.enter hc).2 b env fuel

/-- On refusal exactly a proper prefix may have been installed. -/
theorem load_result (b : Bounds) (env : Machine.State → Machine.Env) (t : Machine.State)
    (pairs : List InstrPair) : LoadResult t pairs (load b env t pairs) :=
  Proofs.load_result b env t pairs

theorem load_ok {b : Bounds} {env : Machine.State → Machine.Env} {u : Machine.State}
    {pairs : List InstrPair} (ok : load b env t pairs = (u, .ok)) :
    u = { t with code := t.code ++ pairs } :=
  Proofs.load_ok ok

/-- Successful logical append preserves a paused computation. This also
supplies the code identity needed by `Appended.enter`. -/
theorem Appended.loaded {b : Bounds} {env : Machine.State → Machine.Env} {u : Machine.State}
    (a : Appended p q old x limit) (h : Related old s t)
    (ok : load b env t x.delta = (u, .ok)) : Related x.resident s u := by
  rw [load_ok ok, h.code, ← a.delta]
  exact a.extends_.related h

end Incremental

end Silmaril.Wasm.Execution.ForthEngine.Source
