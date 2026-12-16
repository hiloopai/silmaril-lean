module

public import Silmaril.SSA.MLIR.CF.Basic
public import Silmaril.SSA.Krishnaswami.Ord.Reg.Thms
public import Silmaril.SSA.Krishnaswami.Model.Rel.Thms
public import Silmaril.SSA.Krishnaswami.Trans.Denot.Thms

/-! Lower pure MLIR control-flow blocks to Neel Krishnaswami's intrinsically
typed ordinary SSA. Block arguments travel in one ordered packet. -/

@[expose] public section

namespace Silmaril.MLIRSSA.CF

open MLIR.Arith (Width Env Var)
open MLIR.Pure (Operands OpSignature Eval i1)
open MLIR.CF (Frame Edge Terminator Block)
open CategoryTheory

/-- Unpadded layout of the list-indexed Basic CF environments. -/
def layout : List Width → SSA.Ty Width
  | [] => .unit
  | [w] => .base w
  | w :: v :: ws => .prod (.base w) (layout (v :: ws))

abbrev Word (w : Width) := BitVec w.val

abbrev Payload (A : List Width) := (layout A).interp Word

def payload : {A : List Width} → Env A → Payload A
  | [], .nil => .unit
  | [_], .cons x _ => x
  | _ :: _ :: _, .cons x xs => (x, payload xs)

def fields : (A : List Width) → Payload A → Env A
  | [], _ => .nil
  | [_], x => .cons x .nil
  | _ :: w :: ws, p => .cons p.1 (fields (w :: ws) p.2)

/-- A separate opcode gives exactly the i1 test used by Basic CF. -/
inductive Prim (O : OpSignature) where
  | op {A w} (p : O A w)
  | test

abbrev vocab (O : OpSignature) : SSA.Sig where
  Base := Width
  POp := Prim O
  EOp := Empty
  psrc | .op (A := A) _ => layout A | .test => .base i1
  ptrg | .op (w := w) _ => .base w | .test => .sum .unit .unit
  esrc := Empty.elim
  etrg := Empty.elim

variable {O : OpSignature} {Γ A R : List Width} {w : Width}

@[implicit_reducible] def interp (ev : Eval O) : SSA.Interp (vocab O) SSA.TypeModel.rel where
  base := Word
  pop
    | .op (A := A) p => ↾fun x => ev p (fields A x)
    | .test => ↾fun x => if x.getLsbD 0 then Sum.inl PUnit.unit else Sum.inr PUnit.unit
  eop f := nomatch f

/-- Multiple successors may have identical parameter types. Their positions differ. -/
inductive Label : List (List Width) → List Width → Type where
  | head {A D} : Label (A :: D) A
  | tail {A B D} : Label D A → Label (B :: D) A

variable {D : List (List Width)}

def targets (O : OpSignature) (D : List (List Width)) (R : List Width) : SSA.Ctx (vocab O) :=
  D.map layout ++ [layout R]

/-- The return comes after all internal labels. -/
def finish (O : OpSignature) (D : List (List Width)) (R : List Width) :
    SSA.Var (targets O D R) (layout R) :=
  SSA.Var.appR (S := vocab O) (D.map layout) .z

def dest (O : OpSignature) (R : List Width) : {D : List (List Width)} → {A : List Width} →
    Label D A → SSA.Var (targets O D R) (layout A)
  | _, _, .head => .z
  | _, _, .tail l => .s (dest O R l)

abbrev Reply (D : List (List Width)) (R : List Width) := Frame (Label D) ⊕ Env R

variable {X : SSA.Ctx (vocab O)}

/-- References may skip administrative binders or name unpacked block arguments. -/
abbrev Refs (O : OpSignature) (Γ : List Width) (X : SSA.Ctx (vocab O)) :=
  ∀ {w}, Var Γ w → SSA.Var X (.base w)

def weaken {B : (vocab O).Ty} (ρ : Refs O Γ X) : Refs O Γ (B :: X) :=
  fun x => .s (ρ x)

def extend (ρ : Refs O Γ X) : Refs O (w :: Γ) (.base w :: X)
  | _, .here => .z
  | _, .there x => .s (ρ x)

def args (ρ : Refs O Γ X) : {A : List Width} → Operands Γ A → SSA.Ord.Val (vocab O) X (layout A)
  | [], .nil => .unit
  | [_], .cons x _ => .var (ρ x)
  | _ :: _ :: _, .cons x xs => .pair (.var (ρ x)) (args ρ xs)

def jump (ρ : Refs O Γ X) (e : Edge (Label D) Γ) : SSA.Ord.Tmr (vocab O) X (targets O D R) :=
  .br (dest O R e.label) (args ρ e.args)

/-- The local telescope counts the primitive bindings, including the i1 conversion. -/
abbrev Ordinary (O : OpSignature) (X : SSA.Ctx (vocab O)) (D : List (List Width)) (R : List Width) :=
  Σ Y, SSA.Ord.Blk (vocab O) X Y (targets O D R)

def terminate (ρ : Refs O Γ X) : Terminator (Label D) R Γ → Ordinary O X D R
  | .br e => ⟨[], .end_ (jump ρ e)⟩
  | .ret vs => ⟨[], .end_ (.br (finish O D R) (args ρ vs))⟩
  | .condBr x l r =>
    ⟨_, SSA.Ord.Blk.pop (S := vocab O) (Prim.test (O := O)) (.var (ρ x)) (.end_ (.case (.var .z)
      (jump (weaken (weaken ρ)) l) (jump (weaken (weaken ρ)) r)))⟩

def lower : {Γ : List Width} → {X : SSA.Ctx (vocab O)} →
    Refs O Γ X → Block O (Label D) Γ R → Ordinary O X D R
  | _, _, ρ, .terminator t => terminate ρ t
  | _, _, ρ, .letOp p vs rest =>
    let next := lower (extend ρ) rest
    ⟨_, SSA.Ord.Blk.pop (S := vocab O) (Prim.op p) (args ρ vs) next.2⟩

/-- The newest label occupies the right summand of Krishnaswami's record. -/
def tag {S : SSA.Sig} (I : SSA.Interp S SSA.TypeModel.rel.{0}) :
    {J : SSA.Ctx S} → {T : S.Ty} → SSA.Var J T → I.ty T → I.ty (SSA.lty J).erase
  | _, _, .z, v => .inr v
  | _, _, .s l, v => .inl (tag I l v)

def reply (ev : Eval O) : Reply D R → (interp ev).ty (SSA.lty (targets O D R)).erase
  | .inl fr => tag (interp ev) (dest O R fr.label) (payload fr.args)
  | .inr vs => tag (interp ev) (finish O D R) (payload vs)

def liftReply (A : List Width) : Reply D R → Reply (A :: D) R
  | .inl fr => .inl ⟨.tail fr.label, fr.args⟩
  | .inr vs => .inr vs

def readReply (ev : Eval O) (R : List Width) : (D : List (List Width)) →
    (interp ev).ty (SSA.lty (targets O D R)).erase → Reply D R
  | [], .inl e => nomatch e
  | [], .inr p => .inr (fields R p)
  | A :: D, .inl t => liftReply A (readReply ev R D t)
  | A :: _, .inr p => .inl ⟨.head, fields A p⟩

def Agrees (ev : Eval O) (ρ : Refs O Γ X) (e : Env Γ) (d : (interp ev).ctx X) : Prop :=
  ∀ {w} (x : Var Γ w), (interp ev).var (ρ x) d = e.get x

def execute (ev : Eval O) (b : Block O (Label D) Γ R) (e : Env Γ) : Reply D R :=
  b.eval ev (fun t vals => t.eval vals) e

end Silmaril.MLIRSSA.CF
