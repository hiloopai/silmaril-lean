module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive.Indexed.Defs

/-! # Read isolated region syntax back as recursive scalar control -/

@[expose] public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive.Indexed

open Silmaril.MLIR
open Institution (Term Assignment Profile)

variable {O : Pure.OpSignature} {Γ Δ R : Ctx} {k : Kind}

/-- Syntax available in a single input-packet context. There is no
operation that fabricates an input packet. -/
inductive View (O : Pure.OpSignature) (Γ : Ctx) : Ty → Type where
  | input : View O Γ (.input Γ)
  | computation {k : Kind} (c : Block O Γ k) : View O Γ (.computation k)
  | observations {R : Ctx} (c : Block O Γ (.yield R)) : View O Γ (.observations R)

def View.block : View O Γ (.computation k) → Block O Γ k
  | .computation c => c

def View.program : View O Γ (.observations R) → Block O Γ (.yield R)
  | .observations c => c

def View.bind : View O Γ (.input Δ) → Block O Δ k → View O Γ (.computation k)
  | .input, c => .computation c

def View.write {s} : View O Γ s → Term (signature O) (single (.input Γ)) s
  | .input => .var 0
  | .computation c => quote c
  | .observations c => observe c

/-- Read children in their own fresh input contexts. -/
abbrev Readers (O : Pure.OpSignature) {a : Institution.OpArity true} (p : Profile a Ty) :=
  (r : a.Region) → ∀ {I}, Assignment (View O I) (p.param r) → Assignment (View O I) (p.yield r)

def readOp {a : Institution.OpArity true} {p : Profile a Ty} (o : Symbol O p) :
    Assignment (View O Γ) p.operand → Readers O p → Assignment (View O Γ) p.result :=
  match o with
  | .finish _ t => fun xs _ _ => (xs 0).bind (.done t)
  | .call op args _ => fun xs fs _ => (xs 0).bind (.letOp op args (fs 0 (fun _ => .input) 0).block)
  | .branch t _ _ => fun xs fs _ =>
      (xs 0).bind (.letIf t (fs 0 (fun _ => .input) 0).block (fs 1 (fun _ => .input) 0).block
        (fs 2 (fun _ => .input) 0).block)
  | .loop .. => fun xs fs _ =>
      (xs 0).bind (.letWhile (fs 0 (fun _ => .input) 0).block (fs 1 (fun _ => .input) 0).block
        (fs 2 (fun _ => .input) 0).block (fs 3 (fun _ => .input) 0).block)
  | .observe _ => fun xs _ _ => .observations (xs 0).block

def read {n : Nat} {Θ : Fin n → Ty} {s : Ty} (t : Term (signature O) Θ s) :
    ∀ {I}, Assignment (View O I) Θ → View O I s :=
  match t with
  | .var i => fun env => env i
  | .app op args bodies i => fun env =>
      readOp op (fun j => read (args j) env) (fun r _ ys j => read (bodies r j) ys) i

def decode (t : Body O (Γ, k)) : Block O Γ k :=
  (read t (fun _ => .input)).block

abbrev Observed (O : Pure.OpSignature) (Γ R : Ctx) :=
  Term (signature O) (single (.input Γ)) (.observations R)

def decodeObserved (t : Observed O Γ R) : Block O Γ (.yield R) :=
  (read t (fun _ => .input)).program

end Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive.Indexed
