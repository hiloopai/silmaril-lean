module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Calls.Independent

public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.Calls.Independent.Proofs
open Vex

variable (l : Codec.Layout) (ts ks : List Nat) (g : Guest) (env : TempEnv) (m : Codec.State)

private theorem operand (a : Operand) :
    evalExpr .withMemory l g env m a.expr = read g env m a := by
  cases a with
  | literal _ => simp [Operand.expr, evalExpr, read, validWidth]
  | slot s => cases s <;> simp [Operand.expr, Slot.read, evalExpr, read]

private theorem words (o : Word) (u a v b : Nat) :
    evalOp o.name [(u,a),(v,b)] = word o u a v b := by
  unfold evalOp
  split <;> cases o <;> simp_all [Word.name, word, Codec.Binary.eval, Codec.modulus, bitMod]
  all_goals intro hu hv; exact ‹∀ x y, u = 64 → a = x → v = 64 → b ≠ y› a b hu rfl hv rfl

private theorem ok_bind {α β ε : Type} (x : α) (f : α → Except ε β) :
    (Except.ok x >>= f) = f x := rfl

private theorem arithmetic (o : Word) (a b : Operand) :
    evalExpr .withMemory l g env m (.op o.name [a.expr,b.expr]) =
      binary o g env m a b := by
  simp [evalExpr, evalExprList, operand, binary, bind_assoc, ok_bind, words]

private theorem ite_bind {α β ε : Type} (p : Prop) [Decidable p]
    (x y : Except ε α) (f : α → Except ε β) :
    ((if p then x else y) >>= f) = if p then x >>= f else y >>= f := by
  split <;> rfl

private theorem tmp (i : Nat) (e : Raw.Expr) (imm : Option Nat)
    (h : ∀ a, e ≠ .load .le 64 a) :
    effect l ts (g,env,m) (.wrTmp i e) =
      assign ts (g,env,m) (.unique i) imm (fun _ => evalExpr .withMemory l g env m e) := by
  simp [effect, h, execStmts, assign]
  cases ts[i]? <;> simp [ite_bind, bind_assoc, ok_bind] <;> rfl

private def immediate : Raw.Expr → Option Nat
  | .const 64 v => some v
  | _ => none

private theorem put (r : Nat) (e : Raw.Expr) :
    effect l ts (g,env,m) (.put r e) =
      assign ts (g,env,m) (.reg r) (immediate e) (fun _ => evalExpr .withMemory l g env m e) := by
  unfold immediate
  split <;> simp_all [effect, execStmts, assign, ite_bind, bind_assoc, ok_bind] <;> rfl

private theorem write (d : Slot) (e : Raw.Expr) (h : ∀ a, e ≠ .load .le 64 a) :
    effect l ts (g,env,m) (d.write e) =
      assign ts (g,env,m) d (immediate e) (fun _ => evalExpr .withMemory l g env m e) := by
  cases d with
  | reg r => exact put l ts g env m r e
  | unique i => exact tmp l ts g env m i e _ h

private theorem binary_write (d : Slot) (o : Word) (a b : Operand) :
    effect l ts (g,env,m) (d.write (.op o.name [a.expr,b.expr])) =
      assign ts (g,env,m) d none (fun _ => binary o g env m a b) := by
  rw [write _ _ _ _ _ _ _ (by simp), arithmetic]
  rfl

private theorem operations (o : Op) :
    effect l ts (g,env,m) o.stmt = data l ts (g,env,m) o := by
  cases o with
  | INT_ADD d a b => exact binary_write l ts g env m d .add a b
  | INT_SUB d a b => exact binary_write l ts g env m d .sub a b
  | INT_EQUAL d a b => exact binary_write l ts g env m d .equal a b
  | COPY d a =>
    have h : ∀ x, a.expr ≠ .load .le 64 x := by
      cases a with
      | literal _ => simp [Operand.expr]
      | slot s => cases s <;> simp [Operand.expr, Slot.read]
    simp only [Op.stmt, write l ts g env m d _ h, operand, data]
    cases a with
    | literal _ => rfl
    | slot s => cases s <;> rfl
  | LOAD => simp [Op.stmt, effect, data, operand]; rfl
  | STORE =>
    simp [Op.stmt, effect, execStmts, data, operand, bind_assoc, ite_bind]
    congr 1; funext x
    split <;> try rfl
    congr 1; funext y
    split <;> try rfl
    cases Codec.store l y.2.2 x.2.1 (y.1 / 8) y.2.1 <;> rfl
  | IMARK => simp [Op.stmt, effect, execStmts, data, ite_bind, ok_bind] <;> rfl
  | _ => rfl

private theorem exits (pc i : Nat) :
    execStmts .withMemory l ts [(Op.CBRANCH pc i).stmt] g env m =
      branch pc i (g,env,m) := by
  simp [Op.stmt, execStmts, branch, read, evalExpr] <;> rfl

private def finish (t : Terminal) (f : Frame) :=
  match t with
  | .BRANCH pc => transfer l .jump (.const 64 pc) ks f
  | .BRANCHIND src => transfer l .jump src.read ks f
  | .CALL pc k => transfer l (.call k) (.const 64 pc) ks f
  | .CALLIND src k => transfer l (.call k) src.read ks f
  | .RETURN src => transfer l .ret src.read ks f

private theorem terminals (t : Terminal) (f : Frame) :
    finish l ks t f = terminal t ks f := by
  rcases f with ⟨g,env,m⟩
  have hs (s : Slot) : evalExpr .withMemory l g env m s.read = read g env m (.slot s) :=
    operand l g env m (.slot s)
  cases t <;> simp [finish, transfer, terminal, hs, evalExpr, validWidth, read]

private theorem sequences (t : Terminal) (ops : List Op) (f : Frame) :
    body l ts ks (finish l ks t) (ops.map Op.stmt) f = sequence l ts ks t ops f := by
  induction ops generalizing f with
  | nil => exact terminals l ks t f
  | cons o rest ih =>
    rcases f with ⟨g,env,m⟩
    have ho := operations l ts g env m o
    cases o with
    | CBRANCH pc i =>
      have he := exits l ts g env m pc i
      simp only [Op.stmt] at he
      simp only [List.map_cons, Op.stmt, body, sequence, he, ih]
      rfl
    | COPY d _ | INT_ADD d _ _ | INT_SUB d _ _ | INT_EQUAL d _ _ =>
      cases d <;> simp only [Op.stmt, Slot.write] at ho <;>
        simp only [List.map_cons, Op.stmt, Slot.write, body, sequence, ho, ih]
    | _ =>
      simp only [Op.stmt] at ho
      simp only [List.map_cons, Op.stmt, body, sequence, ho, ih]

theorem step_eq (b : Code Terminal) (s : Machine) :
    Independent.step l b s = pstep l b s := by
  unfold Independent.step pstep
  rw [← sequences]
  rfl

end Silmaril.Machine.Ghidra.Varint.VexGhidra.Calls.Independent.Proofs
