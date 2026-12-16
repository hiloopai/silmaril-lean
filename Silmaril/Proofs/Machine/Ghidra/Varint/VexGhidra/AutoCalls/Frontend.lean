module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Defs
import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Expression

public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Proofs
open Vex Calls
variable (l : Codec.Layout) (ts ks : List Nat) (g : Guest) (t : TempEnv)

private theorem nil (k : AutoCalls.Code) : lift [] k = k := rfl

private theorem iteBind {α β ε : Type} (p : Prop) [Decidable p]
    (x y : Except ε α) (f : α → Except ε β) :
    ((if p then x else y) >>= f) = if p then x >>= f else y >>= f := by split <;> rfl

private theorem mappedPure {α : Type} (a : α) :
    (pure a : Except Fault α).mapError Error.vex = pure a := rfl

private theorem mappedOk {α : Type} (a : α) :
    (Except.ok a : Except Fault α).mapError Error.vex = pure a := rfl

set_option maxHeartbeats 4000000

private theorem one (a : Raw.Stmt) (k : AutoCalls.Code) (s : Codec.State) :
    AutoCalls.run l ts ks (statement a k) g t s [] =
      Calls.body l ts ks (fun (h,u,v) => AutoCalls.run l ts ks k h u v []) [a] (g,t,s) := by
  cases a
  case' wrTmp i e =>
    by_cases hw : ∃ addr, e = .load .le 64 addr
    case' pos => obtain ⟨_,rfl⟩ := hw
    case' neg =>
      simp at hw
      simp [statement, Calls.body, effect, hw]
    all_goals cases hx : ts[i]?
  all_goals simp only [statement, expression, Calls.body, effect, AutoVP.body, execStmts,
    expr, cons, nil, AutoCalls.run, *]
  all_goals try simp only [mapped, mappedIf, mappedPure, mappedOk, iteBind, bind_assoc, pure_bind]
  all_goals try rfl
  all_goals repeat' first
    | rfl
    | contradiction
    | simp_all only [cons, nil, expr, AutoCalls.run, mappedIf, mappedPure, mappedOk,
        iteBind, pure_bind]
    | split
  case pos.some.isTrue.isFalse.isTrue =>
    congr 1; funext x
    split <;> try rfl
    cases loadWord l x.2.2 x.2.1 <;> rfl
  case store.isTrue.isTrue.isTrue =>
    congr 1; funext x
    split <;> try rfl
    congr 1; funext y
    split <;> try rfl
    cases Codec.store l y.2.2 x.2.1 (y.1 / 8) y.2.1 <;> rfl

private theorem chain (ss : List Raw.Stmt) (k : AutoCalls.Code) (s : Codec.State) :
    AutoCalls.run l ts ks (ss.foldr statement k) g t s [] =
      Calls.body l ts ks (fun (h,u,v) => AutoCalls.run l ts ks k h u v []) ss (g,t,s) := by
  induction ss generalizing g t s with
  | nil => rfl
  | cons a rest ih =>
    rw [List.foldr_cons, one]
    cases a <;> simp only [Calls.body, ih] <;> rfl

theorem frontend (b : Calls.Block) (s : Machine) :
    AutoCalls.run l b.raw.types s.expected (code b) s.guest [] s.memory [] =
    Calls.body l b.raw.types s.expected (fun f => do
      let h ← hint b.raw.jumpKind b.continuation
      transfer l h b.raw.next s.expected f) b.raw.statements (s.guest, [], s.memory) := by
  rw [code, chain]
  congr 1
  funext f
  rcases f with ⟨g,t,m⟩
  unfold terminal
  cases hint b.raw.jumpKind b.continuation <;>
    simp only [expression, expr, nil, AutoCalls.run] <;> rfl

end Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoCalls.Proofs
