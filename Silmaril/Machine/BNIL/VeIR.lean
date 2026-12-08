module

public import Silmaril.Machine.BNIL.VeIRTranslate

@[expose] public section

namespace Silmaril.Machine.BNIL.VeIR

open VeIRCore

/-- Compile a validated trial into the single typed CFG consumed by both
    the printer and the instruction interpreter. -/
def lower (p : Program) (layout : MemoryLayout) (calls : List Invocation)
    (traceCapacity : Nat) : Except String VeIRModule :=
  Plan.translate ⟨p, layout, calls, traceCapacity⟩

def printType : Ty → String
  | .int w => s!"i{w.bits}"
  | .ptr => "!llvm.ptr"

def printBinOp : BinOp → String
  | .add => "add" | .sub => "sub" | .mul => "mul" | .and => "and" | .or => "or"
  | .xor => "xor" | .shl => "shl" | .lshr => "lshr" | .ashr => "ashr"

def names (args : List Ref) : String := String.intercalate ", " (args.map (·.name))

def types (args : List Ref) : String := String.intercalate ", " (args.map (printType ∘ Ref.ty))

def attributes (fields : String) : String := " <{" ++ fields ++ "}>"

def printOp (op : Op) : String :=
  let render (name : String) (args : List Ref) (attrs : String := "") :=
    s!"\"llvm.{name}\"({names args}){attrs} : ({types args}) -> {printType op.resultType}"
  let element (elem : Element) := "elem_type = " ++ printType elem.ty
  match op with
  | .const w n => render "mlir.constant" [] (attributes s!"value = {mask w.bits n} : i{w.bits}")
  | .binop code _ lhs rhs => render (printBinOp code) [lhs, rhs]
  | .icmp pred _ lhs rhs => render "icmp" [lhs, rhs] (attributes s!"predicate = {pred.code} : i64")
  | .trunc _ _ arg => render "trunc" [arg]
  | .zext _ _ arg => render "zext" [arg]
  | .sext _ _ arg => render "sext" [arg]
  | .select c a b _ => render "select" [c, a, b]
  | .alloca _ elem count => render "alloca" [count] (attributes (element elem))
  | .gepConst elem base idx => render "getelementptr" [base]
      (attributes (element elem ++ s!", rawConstantIndices = array<i32: {idx}>"))
  | .gepDyn elem base idx => render "getelementptr" [base, idx]
      (attributes (element elem ++ ", rawConstantIndices = array<i32: -2147483648>"))
  | .load _ ptr => render "load" [ptr] (attributes "alignment = 1 : i64")

def printInstruction : Instruction → String
  | .bind dst op => s!"{dst} = {printOp op}"
  | .store _ value ptr =>
    let args := [value, ptr]
    s!"\"llvm.store\"({names args}){attributes "alignment = 1 : i64"} : ({types args}) -> ()"

def printTerminator : Terminator → String
  | .br edge => s!"\"llvm.br\"({names edge.args}) [^{edge.target}] : ({types edge.args}) -> ()"
  | .condBr cond yes no =>
    let args := cond :: (yes.args ++ no.args)
    let segments := attributes s!"operandSegmentSizes = array<i32: 1, {yes.args.length}, {no.args.length}>"
    s!"\"llvm.cond_br\"({names args}) [^{yes.target}, ^{no.target}]{segments} : ({types args}) -> ()"
  | .ret values => s!"\"func.return\"({names values}) : ({types values}) -> ()"

def printBlock (b : VeIRCore.Block) : String :=
  let args := b.args.map fun a => s!"{a.name} : {printType a.ty}"
  let head := if args.isEmpty then s!"^{b.label}:" else
    s!"^{b.label}({String.intercalate ", " args}):"
  let body := b.body.toList.map printInstruction ++ [printTerminator b.term]
  head ++ "\n  " ++ String.intercalate "\n  " body

/-- Serialize each typed instruction and terminator as a generic MLIR operation. -/
def print (m : VeIRModule) : String :=
  let types := String.intercalate ", " (List.replicate m.returnCount "i64")
  let signature := "  \"func.func\"() <{sym_name = \"main\", function_type = () -> (" ++ types ++ ")}> ({\n"
  "\"builtin.module\"() ({\n" ++ signature ++
    String.intercalate "\n" (m.blocks.toList.map printBlock) ++ "\n  }) : () -> ()\n}) : () -> ()\n"

/-- Emit one trial for the default VeIR interpreter. See `VeIRCore.decodeWire`
    for the return format. Calls within a trial are expanded at their call sites. -/
def emit (p : Program) (layout : MemoryLayout) (calls : List Invocation)
    (traceCapacity : Nat := 48) : Except String String :=
  (lower p layout calls traceCapacity).map print

end Silmaril.Machine.BNIL.VeIR
