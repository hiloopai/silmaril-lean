module

public import Silmaril.SSA.SQLite.CallsABI.Composition

/-! A partial interpreter for straight-line terms in the call dialect of
Neel Krishnaswami's λ_iter. Unsupported syntax is rejected before execution. -/

@[expose] public section
namespace Silmaril.SSA.SQLite.CallsABI

def Value : _root_.SSA.Ty Ty → Type
  | .base t => t.Val
  | .unit => Unit
  | .prod a b => Value a × Value b
  | .zero => Empty
  | .sum a b => Value a ⊕ Value b

def arguments : (ts : List Ty) → Value (argTy ts) → Vals ts
  | [], _ => ()
  | _ :: ts, x => (x.1, arguments ts x.2)

def reply : (t : Option Ty) → Result t → Value (retTy t)
  | none, _ => ()
  | some _, x => x

variable {env : Env} {W E : Type}

def Locals : List (_root_.SSA.Ty Ty) → Type
  | [] => Unit
  | t :: ts => Value t × Locals ts

def readVar {Γ : _root_.SSA.Ctx (iterSig env)} {t : (iterSig env).Ty} :
    _root_.SSA.Var Γ t → Locals Γ → Value t
  | .z, xs => xs.1
  | .s v, xs => readVar v xs.2

/-- A successful lowering still needs defined arguments and a handler whose
precondition holds. The interpreter grants no return on a failed precondition. -/
def lower? (m : Model W E) {ε : _root_.SSA.Eff} {Γ : _root_.SSA.Ctx (iterSig env)}
    {t : (iterSig env).Ty} :
    _root_.SSA.Tm (iterSig env) ε Γ t → Option (Locals Γ → Rel W E (Value t))
  | .var v => some fun xs => .ret (readVar v xs)
  | .unit => some fun _ => .ret ()
  | .pair a b => do
    let f ← lower? m a
    let g ← lower? m b
    return fun xs => (f xs).bind fun x => (g xs).bind fun y => .ret (x, y)
  | .let_ a b => do
    let f ← lower? m a
    let g ← lower? m b
    return fun xs => (f xs).bind fun x => g (x, xs)
  | .eop op a => do
    let f ← lower? m a
    let site : Site env := op
    return fun xs => (f xs).bind fun x =>
      (site.call m (arguments site.decl.sig.params x)).bind fun y =>
        .ret (reply site.decl.sig.result y)
  | _ => none

/-- One pointer, one foreign call, one discarded status. -/
def enterTerm : _root_.SSA.Tm (iterSig [pthreadMutexLock]) .imp [.base .ptr] .unit :=
  .let_ (lockSite.app (.pair (.var .z) .unit)) .unit

end Silmaril.SSA.SQLite.CallsABI
