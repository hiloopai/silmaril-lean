module

public import Silmaril.SSA.SimpleProfiles.SQLite
public import Silmaril.SSA.SimpleProfiles.Memory
public import Silmaril.SSA.SimpleProfiles.Calls

/-! # Rewrites and footprints for simple SSA functions -/

@[expose] public section

namespace Silmaril.SSA.SimpleProfiles

open SQLite.CallsABI hiding Ty pthreadMutexEnter
open SQLite.CallsABI renaming Ty → Scalar

variable {α : Type} {Γ : List Code} {d : Dialect} {ε : _root_.SSA.Eff}

/-- Every pure tree is exactly one leaf. In particular, it cannot issue
a request whose interpretation might depend on or change ambient state. -/
theorem scalar_done (p : Tree scalar α) : p = .done p.value := by
  cases p with
  | done => rfl
  | ask op => exact Empty.elim op

/-- Fold modular arithmetic on literal operands at either effect. -/
theorem fold_binary {t : Scalar} (integer : t ≠ .ptr) (op : MLIR.Arith.BinOp)
    (x y : t.Val) (vs : Locals Γ) :
    denote (binary (d := d) (Γ := Γ) (ε := ε) integer op (literal t x) (literal t y))
      ⟨trivial, trivial⟩ vs =
    denote (literal (d := d) (Γ := Γ) (ε := ε) t (op.denote x y)) trivial vs := rfl

/-- The operand refers to an already bound value, so the rewrite cannot
duplicate or remove an effectful producer. -/
theorem add_zero {t : Scalar} (integer : t ≠ .ptr)
    (x : _root_.SSA.Var (S := d.ssa) Γ (.base t)) (vs : Locals Γ) :
    denote (ε := ε) (binary integer .addi (.var x) (literal t 0)) ⟨trivial, trivial⟩ vs =
    denote (ε := ε) (.var x) trivial vs :=
  congrArg Tree.done (BitVec.add_zero (lookup x vs))

/-- Store-to-load forwarding under two λ_iter lets. The load binder still
exists, so the continuation sees the same locals without renaming. -/
theorem forward_let {t : Scalar} {r : Code} (g : Grants) (h : Heap) (vs : Locals Γ)
    (p q : Local Γ .ptr) (a b : Nat) (v : Local Γ t)
    (k : _root_.SSA.Tm memory.ssa .imp (.base t :: .unit :: Γ) r) (ok : acyclic k)
    (same : (lookup p vs).toNat + a = (lookup q vs).toNat + b)
    (rd : Allowed g.reads t (lookup q vs) b) :
    (denote (.let_ (storeAt p a v) (.let_ (loadAt t (.s q) b) k))
      ⟨⟨trivial, trivial, trivial⟩, ⟨trivial, trivial⟩, ok⟩ vs).runMem g h =
    (denote (.let_ (storeAt p a v) (.let_ (.var (.s v)) k))
      ⟨⟨trivial, trivial, trivial⟩, trivial, ok⟩ vs).runMem g h :=
  forward g h t (lookup p vs) (lookup q vs) a b (lookup v vs)
    (fun x => denote k ok (x, (), vs)) same rd

theorem version_tree : versionBody.tree () = sqlite3_libversion_number := rfl

theorem length_tree (p : BitVec 64) :
    lengthBody.tree (p, ()) = sqlite3_str_length p := by
  by_cases h : p = 0#64 <;>
    simp [Body.tree, lengthBody, denote, inputs, lookup, Tree.bind, PureOp.eval,
      sqlite3_str_length, h] <;> rfl

theorem fileSize_tree (p out : BitVec 64) :
    fileSizeBody.tree (p, out, ()) = memjrnlFileSize p out := rfl

theorem enter_tree (p : BitVec 64) :
    enterBody.tree (p, ()) = pthreadMutexEnter p := rfl

/-- A null input requires no read grant. -/
theorem length_null (g : Grants) (h : Heap) :
    (sqlite3_str_length 0#64).runMem g h = some (0#32, h) := rfl

theorem length_nonnull (g : Grants) (h : Heap) (p : BitVec 64) (nonzero : p ≠ 0#64) :
    (sqlite3_str_length p).runMem g h =
    if Allowed g.reads .i32 p 24 then some (load h .i32 (p.toNat + 24), h) else none := by
  erw [sqlite3_str_length, ite_eq_right nonzero]
  rfl

/-- The stored value is a snapshot, including for partial overlap. -/
theorem fileSize_run (g : Grants) (h : Heap) (p out : BitVec 64) :
    (memjrnlFileSize p out).runMem g h =
    if Allowed g.reads .i64 p 24 ∧ Allowed g.writes .i64 out 0 then
      some (0#32, store h .i64 out.toNat (load h .i64 (p.toNat + 24)))
    else none := by
  by_cases rd : Allowed g.reads .i64 p 24 <;> by_cases wr : Allowed g.writes .i64 out 0 <;>
    simp [memjrnlFileSize, Tree.bind, Tree.runMem, readField, writeField, rd, wr]

theorem fileSize_readback (g : Grants) (h : Heap) (p out : BitVec 64)
    (rd : Allowed g.reads .i64 p 24) (wr : Allowed g.writes .i64 out 0) :
    ((memjrnlFileSize p out).runMem g h).map (fun (_, h') => load h' .i64 out.toNat) =
      some (load h .i64 (p.toNat + 24)) := by
  rw [fileSize_run, ite_eq_left ⟨rd, wr⟩]
  exact congrArg some (load_store_self h .i64 out.toNat _)

/-- When the out-parameter denotes exactly the source field, both checks
remain necessary, but the entire byte heap survives. -/
theorem fileSize_alias (g : Grants) (h : Heap) (p out : BitVec 64)
    (rd : Allowed g.reads .i64 p 24) (wr : Allowed g.writes .i64 out 0)
    (same : p.toNat + 24 = out.toNat) :
    (fileSizeBody.tree (p, out, ())).runMem g h = some (0#32, h) := by
  erw [fileSize_tree, fileSize_run, ite_eq_left ⟨rd, wr⟩, same, store_load_self]

end Silmaril.SSA.SimpleProfiles
