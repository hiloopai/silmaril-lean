module

public import Silmaril.Calculi.Forth.Embedding.Defs
public import Silmaril.Calculi.Forth.Concrete.Thms
public import Silmaril.Calculi.Forsp.Thms
import Silmaril.Proofs.Calculi.Forth.Embedding.Execution

/-! # Preservation and reflection in the shared Forsp semantics -/

public section

namespace Silmaril.Calculi.Forth.Embedding

variable {A N P : Type}

theorem encode_append (u v : Code A N P) : encode (u ++ v) = u.foldr emit (encode v) :=
  List.foldr_append

theorem encode_injective {u v : Code A N P} (h : encode u = encode v) : u = v :=
  Proofs.encodeInj h

theorem unpack_cells (s : List A) : unpack (N := N) (P := P) (cells s) = some s :=
  Proofs.unpackCells s

namespace Target

variable [DecidableEq N] {T : Target A N P} {M : Machine A N P}

theorem lookup_env (n : N) : Forsp.lookup (.name n) T.env = (lookup n T.entries).map encode :=
  Proofs.envLookup T n

theorem lift_implements (es : Entries A N P) (h : ∀ n, lookup n es = M.dict n) :
    (lift es M).Implements M :=
  ⟨h, by intros; simp [lift, unpack_cells], rfl⟩

theorem stack_implements (es : Entries A N StackOp) (test : A → Bool) :
    (stack es test).Implements ⟨fun n => lookup n es, StackOp.apply, test⟩ :=
  ⟨fun _ => rfl, fun p s => StackOp.apply_map Forsp.Obj.data p s, rfl⟩

namespace Implements

variable (h : T.Implements M) {c : State A N P} {o : Outcome A} {n : Nat}

include h

/-- One Forth step takes at most five Forsp transitions. -/
theorem forward (hn : M.run n c = some o) : T.Represents o (T.run (5 * n) c) :=
  Proofs.forward h hn

/-- A terminal target result within n transitions requires at most n source steps. -/
theorem backward (ht : (T.run n c).terminal) :
    ∃ o, M.run n c = some o ∧ T.Represents o (T.run n c) :=
  Proofs.backward h ht

/-- Exact agreement of finite evaluations, including faults, with relational Forsp runs. -/
theorem eval_iff :
    Eval M c o ↔ ∃ k r, Forsp.Runs rules (Forsp.graph T.handler) k (T.config c) r ∧
      T.Represents o r :=
  Proofs.evalIff h

theorem success_iff (s : List A) :
    Eval M c (.ok s) ↔ ∃ n, T.run n c = .done (T.store s) :=
  Proofs.successIff h s

/-- The right side quantifies over *every* budget. -/
theorem diverges_iff :
    Forsp.Diverges rules (Forsp.graph T.handler) (T.config c) ↔ ∀ n, M.run n c = none :=
  Proofs.divergesIff h

/-- Self-recursion alone suffices for a genuine infinite target execution. -/
theorem diverges_of_self_call {x : N} (hx : M.dict x = some [.call x])
    (s : List A) (rest : Code A N P) (ks : List (Code A N P)) :
    Forsp.Diverges rules (Forsp.graph T.handler) (T.config ⟨.call x :: rest, s, ks⟩) :=
  Proofs.selfCall h hx s rest ks

end Implements
end Target

theorem compile_implements (p : Concrete.Program) : (compile p).Implements p.machine :=
  Target.lift_implements p.entries (fun _ => rfl)

/-- Covers the complete integer dialect, including recursive definitions and nested branches. -/
theorem interpret_iff (src : String) (input output : List Int) :
    (∃ n, Concrete.interpret src n input = .ok output) ↔
      ∃ p, Concrete.parse src = .ok p ∧
        ∃ k, (compile p).run k ⟨p.main, input, []⟩ = .done ((compile p).store output) := by
  rw [Concrete.interpret_ok_iff]
  exact exists_congr fun p => and_congr_right fun _ => (compile_implements p).success_iff output

end Silmaril.Calculi.Forth.Embedding
