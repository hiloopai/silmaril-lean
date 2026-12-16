module

public import Silmaril.SSA.MLIR.SQLite.Defs
public import Silmaril.SSA.SQLite.LLVMLifting.Defs

/-! Lower the SQLite LLVM lifting's finite instruction templates to
ordered MLIR CF. Executing an erased template is justified only on the
source's defined-input domain. -/

@[expose] public section
namespace Silmaril.MLIR.SQLite.ImportLLVM

open Arith (Width Env Var)
open Silmaril.SSA.SQLite
open Silmaril.SSA.SimpleProfiles (Tree Dialect scalar memory)

def input : (ts : List CallsABI.Ty) → CallsABI.Vals ts → Env (ts.map width)
  | [], _ => .nil
  | _ :: ts, (x, tail) => .cons x (input ts tail)

def constant (v : BitVec 32) :=
  straight (d := scalar) (Γ := []) (Δ := [i32])
    (.arith (w := i32) (.constant v) (.yield (.cons .here .nil))) (.cons .here .nil)

/-- The modular addition is used only when the source no-wrap obligation holds. -/
def roundup :=
  straight (d := scalar) (Γ := [i32]) (Δ := [i32])
    (.arith (w := i32) (.constant 7)
      (.arith (.binary .addi (.there .here) .here)
        (.mask .here 0xfffffff8 (.yield (.cons .here .nil)))))
    (.cons .here .nil)

def field (off : Nat) :=
  straight (d := memory) (Γ := [i64]) (Δ := [i32])
    (.effect (.load .i32 off) (.cons .here .nil) (.yield (.cons .here .nil))) (.cons .here .nil)

def clear {Γ} (out : Var Γ i64) :=
  straight (d := memory) (Δ := [i32])
    (.arith (w := i32) (.constant 0)
      (.effect (.store .i32 0) (.cons (.there out) (.cons .here .nil)) (.yield (.cons .here .nil))))
    (.cons .here .nil)

def output : (o : LLVMLifting.Output) → Var (o.params.map width) i64
  | .second => .there .here
  | .fourth => .there (.there (.there .here))

structure Function (d : Dialect) (sig : CallsABI.Sig) where
  {labels : List Width → Type}
  cfg : CF.Ordered.Cfg (Body d) labels (sig.params.map width) (results sig.result)

/-- The caller must admit the exact declaration for a wrapper. -/
def translate (calls : CallsABI.Env) : (b : LLVMLifting.Body) → b.Permitted calls →
    Function (b.kind.dialect calls) b.sig
  | .constant _ v, _ => ⟨constant v⟩
  | .roundup, _ => ⟨roundup⟩
  | .read _ f, _ => ⟨field f.offset⟩
  | .readOrZero f, _ => ⟨fieldCfg .i32 f.offset 0⟩
  | .clear o, _ => ⟨clear (output o)⟩
  | .copySize, _ => ⟨fileSize⟩
  | .discard c, ok => ⟨discard (Γ := [i64]) (calls := calls) ⟨c.decl, ok⟩ (.cons .here .nil)⟩

/-- Express an LLVM observation at the ordered CF interface. The inner
`some` means the return was reached. Failure and effects stay outside it. -/
def encode {W E} (r : Option CallsABI.Ty) : (k : LLVMLifting.Kind) →
    k.Obs W E (CallsABI.Result r) → k.Obs W E (Option (Env (results r)))
  | .pure, x => x.map (fun v => some (pack r v))
  | .mem, x => x.map (fun (v, h) => (some (pack r v), h))
  | .helper, x => x.bind (fun v => .ret (some (pack r v)))

end Silmaril.MLIR.SQLite.ImportLLVM
