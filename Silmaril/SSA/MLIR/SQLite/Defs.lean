module

public import Silmaril.SSA.MLIR.CF.Ordered.Defs
public import Silmaril.SSA.MLIR.SQLite.Pure.Defs
public import Silmaril.SSA.SimpleProfiles.Defs

/-! Ordered SQLite blocks for the native MLIR CF runner. This is a new
Silmaril application of Neel Krishnaswami's SSA work. Each body has a
fixed memory alphabet and call allowlist. -/

@[expose] public section

namespace Silmaril.MLIR.SQLite

open Arith (Width Env Var Rhs)
open Silmaril.MLIR.Pure (Operands i1)
open Silmaril.SSA.SQLite
open Silmaril.SSA.SimpleProfiles (Dialect Tree memory scalar wrappers)

def i64 : Width := ⟨64, by decide⟩

/-- MLIR CF slots contain raw bits. The original pointer sort remains in the
call declaration. A width alone cannot establish pointer provenance. -/
def width (t : CallsABI.Ty) : Width := ⟨t.width, by cases t <;> decide⟩

def args : (ts : List CallsABI.Ty) → Env (ts.map width) → CallsABI.Vals ts
  | [], _ => ()
  | _ :: ts, .cons x xs => (x, args ts xs)

def results (r : Option CallsABI.Ty) : List Width := r.toList.map width

def pack : (r : Option CallsABI.Ty) → CallsABI.Result r → Env (results r)
  | none, _ => .nil
  | some _, x => .cons x .nil

/-- An ordered block body. Each effect uses exactly the operand and reply
widths of its SSA profile. Projecting away an unused reply retains the effect. -/
inductive Body (d : Dialect) : List Width → List Width → Type
  | yield {Γ Δ} (values : Operands Γ Δ) : Body d Γ Δ
  | arith {Γ Δ w} (rhs : Rhs Γ w) (rest : Body d (w :: Γ) Δ) : Body d Γ Δ
  | mask {Γ Δ w} (x : Var Γ w) (mask : BitVec w.val) (rest : Body d (w :: Γ) Δ) : Body d Γ Δ
  | isNull {Γ Δ} (p : Var Γ i64) (rest : Body d (i1 :: Γ) Δ) : Body d Γ Δ
  | effect {Γ Δ} (op : d.Op) (values : Operands Γ ((d.sig op).params.map width))
      (rest : Body d (results (d.sig op).result ++ Γ) Δ) : Body d Γ Δ

variable {d : Dialect}

def Body.eval : ∀ {Γ Δ}, Body d Γ Δ → Env Γ → Tree d (Env Δ)
  | _, _, .yield values, env => .done (values.eval env)
  | _, _, .arith rhs rest, env => rest.eval (.cons (rhs.denote env) env)
  | _, _, .mask x bits rest, env => rest.eval (.cons (env.get x &&& bits) env)
  | _, _, .isNull p rest, env => rest.eval (.cons (if env.get p = 0 then 1 else 0) env)
  | _, _, .effect op values rest, env =>
      .ask op (args (d.sig op).params (values.eval env))
        (fun reply => rest.eval ((pack (d.sig op).result reply).append env))

/-- Use the shared trees without installing a global monad instance. -/
@[instance_reducible] def treeMonad (d : Dialect) : Monad (Tree d) := { pure := .done, bind := Tree.bind }

/-- The native scheduler counts blocks. Its fuel result is *inside* the
effect tree, so exhaustion after a read or call preserves that request. -/
def run {L Γ Δ} (cfg : CF.Ordered.Cfg (Body d) L Γ Δ) (fuel : Nat) (input : Env Γ) :
    Tree d (Option (Env Δ)) :=
  letI := treeMonad d
  cfg.run Body.eval fuel input

/-- Resolve the entry branch for a *specific* input. A request in the
entry body prevents specialization: its reply might determine the edge. -/
def specialize {L Γ Δ} (cfg : CF.Ordered.Cfg (Body d) L Γ Δ) (x : Env Γ) :
    CF.Ordered.Cfg (Body d) L Γ Δ :=
  let b := cfg.entry
  match b.body.eval x, b.terminator with
  | .done env, .condBr test yes no =>
      { cfg with entry := ⟨b.body, .br (if (env.get test).getLsbD 0 then yes else no)⟩ }
  | _, _ => cfg

/-- The shape of the three imported blocks of sqlite3_str_length. The
GEP and load are a single field instruction confined to the non-null edge. -/
inductive Label (t : CallsABI.Ty) : List Width → Type
  | read : Label t []
  | join : Label t [width t]

def fieldCfg (t : CallsABI.Ty) (off : Nat) (fallback : t.Val) :
    CF.Ordered.Cfg (Body memory) (Label t) [i64] [width t] where
  entry := ⟨.arith (w := width t) (.constant fallback) (.isNull (.there .here)
      (.yield (.cons .here (.cons (.there .here) .nil)))),
    .condBr .here ⟨.join, .cons (.there .here) .nil⟩ ⟨.read, .nil⟩⟩
  block
    | .read => ⟨.effect (.load t off) (.cons .here .nil) (.yield (.cons .here .nil)),
        .br ⟨.join, .cons .here .nil⟩⟩
    | .join => ⟨.yield (.cons .here .nil), .ret (.cons .here .nil)⟩

def strLength := fieldCfg .i32 24 0

/-- A single block ending in a typed return. -/
def straight {Γ Δ Ω} (body : Body d Γ Ω) (ret : Operands Ω Δ) :
    CF.Ordered.Cfg (Body d) (fun _ => Empty) Γ Δ where
  entry := ⟨body, .ret ret⟩
  block label := nomatch label

/-- Read a pointed field or buffer element before writing to the output. -/
def copyOut (t : CallsABI.Ty) (src dst : Nat) (status : BitVec 32) :=
  straight (d := memory) (Γ := [i64, i64]) (Δ := [i32])
    (.effect (.load t src) (.cons .here .nil)
      (.effect (.store t dst) (.cons (.there (.there .here)) (.cons .here .nil))
        (.arith (w := i32) (.constant status) (.yield (.cons .here .nil)))))
    (.cons .here .nil)

def fileSize := copyOut .i64 24 0 0

/-- The reply is intentionally unused, as in pthreadMutexEnter. -/
def discard {Γ calls} (site : CallsABI.Site calls)
    (values : Operands Γ (site.decl.sig.params.map width)) :=
  straight (d := wrappers calls) (.effect site values (.yield .nil)) .nil

def mutexEnter := discard (Γ := [i64]) CallsABI.lockSite (.cons .here .nil)

/-- The input slots are the two base addresses and the value to write. -/
def storeReload (t : CallsABI.Ty) (a b : Nat) : Body memory [i64, i64, width t] [width t] :=
  .effect (.store t a) (.cons .here (.cons (.there (.there .here)) .nil))
    (.effect (.load t b) (.cons (.there .here) .nil) (.yield (.cons .here .nil)))

def storeForwarded (t : CallsABI.Ty) (a : Nat) : Body memory [i64, i64, width t] [width t] :=
  .effect (.store t a) (.cons .here (.cons (.there (.there .here)) .nil))
    (.yield (.cons (.there (.there .here)) .nil))

end Silmaril.MLIR.SQLite
