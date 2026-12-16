module

public import Silmaril.SSA.SQLite.LLVMLifting.Defs
import Silmaril.Proofs.SSA.SQLite.LLVMLifting.Correctness

/-! # Verified erasure of LLVM flags, address calculations and phi nodes -/

public section

namespace Silmaril.SSA.SQLite.LLVMLifting

open SQLite.CallsABI SimpleProfiles

theorem Fixture.accepts_iff (f : Fixture) (text : String) :
    f.accepts text = true ↔ f.body.render f.name = text := by
  simp [Fixture.accepts, f.checked]

/-- An add rewrites to modular arithmetic exactly when neither enabled
no-wrap flag is violated. -/
theorem add_defined_iff {n : Nat} (nsw nuw : Bool) (x y : BitVec n) :
    add? nsw nuw x y = some (x + y) ↔
      (nsw = true → x.saddOverflow y = false) ∧ (nuw = true → x.uaddOverflow y = false) := by
  simp [add?, MLIR.LLVM.BinOp.eval, Except.toOption] <;> grind

/-- The mask implies the return range. Only the signed-add guard remains. -/
theorem roundup_eq (x : BitVec 32) (fits : x.saddOverflow 7 = false) :
    roundup? x = some ((x + 7#32) &&& 0xfffffff8#32) :=
  Proofs.SSA.SQLite.LLVMLifting.roundup_eq x fits

variable {obj : Span} {p : BitVec 64} {off : Nat}

theorem gep_address (ok : Inbounds obj p off) :
    (p + BitVec.ofNat 64 off).toNat = p.toNat + off :=
  Proofs.SSA.SQLite.LLVMLifting.gep_address ok

/-- An aligned load via a defined byte GEP reduces to a permission check on
the original pointer relative to its offset. -/
theorem load_eq (g : Grants) (h : Heap) (t : CallsABI.Ty)
    {align : Alignment} (ok : Ready obj t p off align) :
    load? obj g h t p off align =
      if Allowed g.reads t p off then some (load h t (p.toNat + off)) else none :=
  Proofs.SSA.SQLite.LLVMLifting.load_eq g h t ok

variable {W E : Type}

/-- Uniform in heap, permissions and call semantics. The result includes the
whole final byte heap for memory bodies and the entire finite return relation
for wrappers. No disjointness or helper purity is used. -/
theorem Body.lower_correct (b : Body) (env : Env)
    (permit : b.Permitted env) (args : b.sig.Args) (src dst : Span) (safe : b.Safe src dst args)
    (g : Grants) (h : Heap) (m : Model W E) :
    b.eval src dst g h m args = b.kind.observe g h m (b.lower env permit args) :=
  Proofs.SSA.SQLite.LLVMLifting.lower_correct b env permit args src dst safe g h m

theorem Fixture.validate_iff (f : Fixture) (text : String) (env : Env) (src dst : Span)
    (a : f.body.sig.Args) :
    (f.validate? text env src dst a).isSome = true ↔
      f.body.render f.name = text ∧ f.body.Permitted env ∧ f.body.Safe src dst a := by
  unfold Fixture.validate?
  rw [f.checked]
  split <;> simp_all

/-- Apply a checked rewrite without re-proving any input guard. -/
theorem Rewrite.correct {f : Fixture} {text : String} {env : Env} {src dst : Span}
    {a : f.body.sig.Args} (r : Rewrite f text env src dst a)
    (g : Grants) (h : Heap) (m : Model W E) :
    f.body.eval src dst g h m a = f.body.kind.observe g h m r.tree :=
  f.body.lower_correct env r.permitted a src dst r.safe g h m

end Silmaril.SSA.SQLite.LLVMLifting
