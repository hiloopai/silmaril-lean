module

public import Silmaril.Calculi.Forsp.Reference
public import Silmaril.Calculi.ForspLisp.Defs

/-!
# Forsp's data interface to the Lisp interpreter

Every primitive either continues or reports a host fault. In particular,
`choose` just moves a value. Only a Forsp symbol can call the selected thunk.
-/

@[expose] public section
namespace Silmaril.Calculi.ForspLisp.Host

inductive Tag where
  | zero | final | eval | ret | args
  | literal | quote | var | lam | branch | app
  | halt | call | collect | yes | ok | empty | single | builtin | closure | other
  deriving Repr, DecidableEq

/-- Host literals. A quotation in the guest cannot forge an interpreter cell. -/
inductive Cell where
  | fuel (n : Nat)
  | state (s : State)
  | expr (d : Datum)
  | exprs (ds : List Datum)
  | val (v : Value)
  | vals (vs : List Value)
  | env (env : Env)
  | kont (k : Kont)
  | form (f : Form)
  | lam (fn : Lambda)
  | key (name : Option String)
  | reply (r : Except Fault Value)
  | fault (e : Fault)
  | flag (b : Bool)
  | label (tag : Tag)
  deriving Repr

def Cell.tag : Cell → Tag
  | .fuel 0 => .zero
  | .state (.done _) | .state (.error _) => .final
  | .state (.eval ..) => .eval
  | .state (.ret ..) => .ret
  | .state (.args ..) => .args
  | .form (.literal _) => .literal
  | .form (.quote _) => .quote
  | .form (.var _) => .var
  | .form (.lam _) => .lam
  | .form (.branch ..) | .kont (.branch ..) => .branch
  | .form (.app ..) => .app
  | .kont .halt => .halt
  | .kont (.call ..) => .call
  | .kont (.collect ..) => .collect
  | .flag true => .yes
  | .reply (.ok _) => .ok
  | .exprs [] => .empty
  | .vals [_] => .single
  | .val (.builtin _) => .builtin
  | .val (.closure ..) => .closure
  | _ => .other

/-- Expose the fields of one constructor, top field first. -/
def Cell.fields : Cell → List Cell
  | .state (.eval e rho k) => [.expr e, .env rho, .kont k]
  | .state (.ret v k) => [.kont k, .val v]
  | .state (.args f es vs rho k) => [.exprs es, .val f, .vals vs, .env rho, .kont k]
  | .form (.literal d) | .form (.quote d) => [.expr d]
  | .form (.var x) | .val (.builtin x) => [.key (some x)]
  | .form (.lam fn) => [.lam fn]
  | .form (.branch test yes no) => [.expr test, .expr yes, .expr no]
  | .form (.app f es) => [.expr f, .exprs es]
  | .kont (.branch yes no rho k) => [.expr yes, .expr no, .env rho, .kont k]
  | .kont (.call es rho k) => [.exprs es, .env rho, .kont k]
  | .kont (.collect f es vs rho k) => [.val f, .exprs es, .vals vs, .env rho, .kont k]
  | .val (.closure fn saved) => [.lam fn, .env saved]
  | .lam fn => [.expr fn.body, .key (some fn.param), .key fn.self]
  | .reply (.ok v) => [.val v]
  | .reply (.error e) => [.fault e]
  | .exprs (d :: ds) => [.expr d, .exprs ds]
  | .vals [v] => [.val v]
  | _ => []

inductive Word where
  | unpack | view | datum | closure | lookup | invoke | bind | cons | reverse | truth | pred
  | mkEval | mkRet | mkArgs | mkDone | mkError | mkBranch | mkCall | mkCollect
  deriving Repr, DecidableEq

inductive Prim where
  | push | pop | hasTag | choose | word (w : Word)
  deriving Repr, DecidableEq

inductive Var where
  | tmp | s | env | k | f | arg | args | vals | test | yes | no | body | param | recName
  deriving Repr, DecidableEq

inductive Name where
  | quote | self | selected | var (v : Var) | prim (p : Prim)
  deriving Repr, DecidableEq

abbrev Obj := Forsp.Obj Name Cell Prim
abbrev Stack := List Obj
abbrev Bindings := Forsp.Env Name Cell Prim
abbrev Config := Forsp.ListConfig Name Cell Prim Unit
abbrev Result := Forsp.ListResult Name Cell Prim Unit

def rules : Forsp.Rules Name Unit := { quote := .quote }

def bindings : Bindings :=
  let words : List Word :=
    [.unpack, .view, .datum, .closure, .lookup, .invoke, .bind, .cons, .reverse, .truth, .pred,
     .mkEval, .mkRet, .mkArgs, .mkDone, .mkError, .mkBranch, .mkCall, .mkCollect]
  let ps := [.push, .pop, .hasTag, .choose] ++ words.map Prim.word
  ps.map fun p => (.prim p, .prim p)

/-- All constructor words simply pack fields. They neither consult nor run guest code. -/
def Word.apply (p : Profile) : Word → Stack → Option Stack
  | .unpack, .data c :: st => some (c.fields.map Forsp.Obj.data ++ st)
  | .view, .data (.expr e) :: st => some (.data (.form e.view) :: st)
  | .datum, .data (.expr e) :: st => some (.data (.val (.datum e)) :: st)
  | .closure, .data (.lam fn) :: .data (.env env) :: st =>
    some (.data (.val (.closure fn env)) :: st)
  | .lookup, .data (.key (some x)) :: .data (.env env) :: st =>
    some (.data (.reply (resolve p x env)) :: st)
  | .invoke, .data (.key (some x)) :: .data (.vals vs) :: st =>
    some (.data (.reply (ForspLisp.invoke p x vs)) :: st)
  | .bind, .data (.key x) :: .data (.val v) :: .data (.env env) :: st =>
    some (.data (.env (ForspLisp.bind x v env)) :: st)
  | .cons, .data (.val v) :: .data (.vals vs) :: st => some (.data (.vals (v :: vs)) :: st)
  | .reverse, .data (.vals vs) :: st => some (.data (.vals vs.reverse) :: st)
  | .truth, .data (.val v) :: st => some (.data (.flag v.truth) :: st)
  | .pred, .data (.fuel (n + 1)) :: st => some (.data (.fuel n) :: st)
  | .mkEval, .data (.expr e) :: .data (.env env) :: .data (.kont k) :: st =>
    some (.data (.state (.eval e env k)) :: st)
  | .mkRet, .data (.val v) :: .data (.kont k) :: st => some (.data (.state (.ret v k)) :: st)
  | .mkArgs, .data (.val f) :: .data (.exprs es) :: .data (.vals vs) ::
      .data (.env env) :: .data (.kont k) :: st => some (.data (.state (.args f es vs env k)) :: st)
  | .mkDone, .data (.val v) :: st => some (.data (.state (.done v)) :: st)
  | .mkError, .data (.fault e) :: st => some (.data (.state (.error e)) :: st)
  | .mkBranch, .data (.expr y) :: .data (.expr n) :: .data (.env env) :: .data (.kont k) :: st =>
    some (.data (.kont (.branch y n env k)) :: st)
  | .mkCall, .data (.exprs es) :: .data (.env env) :: .data (.kont k) :: st =>
    some (.data (.kont (.call es env k)) :: st)
  | .mkCollect, .data (.val f) :: .data (.exprs es) :: .data (.vals vs) ::
      .data (.env env) :: .data (.kont k) :: st => some (.data (.kont (.collect f es vs env k)) :: st)
  | _, _ => none

def handler (p : Profile) : Forsp.ListHandler Name Cell Prim Unit := fun op st =>
  let bad := (.fail (.primitive "bad interpreter stack"), st)
  let next stack := (.next, { st with stack })
  match op with
  | .push => Forsp.pushName st
  | .pop => Forsp.popName st
  | .hasTag =>
    match st.stack with
    | .data (.label t) :: .data c :: xs =>
      next (.data (.flag (decide (c.tag = t))) :: .data c :: xs)
    | _ => bad
  | .choose =>
    match st.stack with
    | no :: yes :: .data (.flag b) :: xs => next ((if b then yes else no) :: xs)
    | _ => bad
  | .word w =>
    match w.apply p st.stack with
    | some xs => next xs
    | none => bad

end Silmaril.Calculi.ForspLisp.Host
