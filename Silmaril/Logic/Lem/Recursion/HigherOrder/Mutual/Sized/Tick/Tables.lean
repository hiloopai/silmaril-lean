module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Tick.Defs

/-! # Curried functions in the two declared dictionary orders -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Tick
variable (loop : Bool)
open Core

def vectors := (Numeric.Adapter.operations (w := previous) (T := .unit) num on types).vec
def bodies (v : header.Index) : Bodies previous.frag (header.sig v) := letI := D; (origin loop).bodies vectors.hom v

variable {U : TypeModel} (v : header.Index) (δ : TyEnv 1)

abbrev Rows := @Table U _ _ (header.sig v) δ Id

def table (l : @Val _ U δ (ctx (header.sig v) 0)) (r : Val δ (ctx (header.sig v) 1)) : Rows (U := U) v δ :=
  let a : Env δ (ctx (header.sig v)) := Fin.cases l (Fin.cases r fun i => i.elim0)
  fun z => a z.1 z.2

def next (f : Rows (U := U) v δ) : Rows (U := U) v δ :=
  table (U := U) v δ
    (fun p q b x xs => if (show Bool from b) then p.1 x else env f 1 q p (if loop then b else true) x xs)
    (fun q p b x xs => if (show Bool from b) then q.1 xs else env f 0 p q (if loop then b else true) x xs)

def answer : Rows (U := U) v δ :=
  table (U := U) v δ
    (fun p q b x xs => if (show Bool from b) then p.1 x else q.1 xs)
    (fun q p b x xs => if (show Bool from b) then q.1 xs else p.1 x)

def cyclic (c : Bool) : Rows (U := U) v δ :=
  table (U := U) v δ
    (fun p _ b x _ => if (show Bool from b) then p.1 x else c)
    (fun q _ b _ xs => if (show Bool from b) then q.1 xs else c)

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Tick
