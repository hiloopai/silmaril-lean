module

public import Silmaril.Logic.Lem.Core.Notation
public import Silmaril.Logic.Lem.Recursion

/-! # Linked inputs for the recursion examples -/

@[expose] public section

namespace Silmaril.Logic.Lem.Recursion.Examples

open Core

attribute [local instance] TypeModel.unit

def paritySig : Signature 0 2 := ⟨fun _ => .nat, fun _ => .bool⟩

/-- Index zero tests evenness. Index one tests oddness. -/
def parity : Group Data.fragment paritySig :=
  ⟨fun i => .nat (.ret (.bool (i == 0))) (.tail (if i = 0 then 1 else 0) (.var 0))⟩

def parityImpl (δ : TyEnv 0) : Table paritySig δ Id :=
  fun ⟨i, n⟩ => if i = 0 then !(Nat.bodd n) else Nat.bodd n

namespace Suffix

abbrev elem : Ty 1 := .param 0

abbrev tag : Ty 1 := .prod elem .nat

def sig : Signature 1 2 := ⟨fun _ => .list elem, Fin.cases (.list tag) (fun _ => .nat)⟩

/-- Pair each element with the length of the suffix following it. In the
second call, the tail is at index one because the first result is in scope. -/
def mark : Rules builtins sig (.list elem) (.list tag) :=
  .list (.ret ((Lists.nil tag).map Hom.right))
    (.call 1 (.var 0) (.call 0 (.var 1) (.ret
      (lem_app% ((Lists.cons tag).map Hom.right)
        [lem_app% ((Data.pair elem .nat).map Hom.left) [.var 3, .var 1], .var 0]))))

def count : Rules builtins sig (.list elem) .nat :=
  .list (.ret ((Data.numeral 0).map Hom.left))
    (.call 1 (.var 0) (.ret (.app (Data.succ.map Hom.left) (.var 0))))

def group : Group builtins sig := ⟨Fin.cases mark (fun _ => count)⟩

def annotate {α : Type} : List α → List (α × Nat)
  | [] => []
  | x :: xs => (x, xs.length) :: annotate xs

def impl (δ : TyEnv 1) : Table sig δ Id :=
  fun ⟨i, xs⟩ => Fin.cases (motive := fun j => Val δ (sig.cod j))
    (annotate xs) (fun _ => List.length xs) i

end Suffix

namespace Ackermann

abbrev pairTy : Ty 0 := .prod .nat .nat

def sig : Signature 0 1 := ⟨fun _ => pairTy, fun _ => .nat⟩

inductive Op : Scheme → Type where
  | isZero : Op ⟨0, .arr .nat .bool⟩
  | pred : Op ⟨0, .arr .nat .nat⟩

def ops : Fragment := ⟨Op⟩

def opsModel : Model ops
  | _, .isZero, _ => fun (x : Nat) => x == 0
  | _, .pred, _ => Nat.pred

def base := Data.fragment.sum ops

def model : Model base := Data.model.sum opsModel

variable {d : Nat} {Γ : Ctx 0 d}

def isZero (t : Term base Γ .nat) : Term base Γ .bool :=
  .app (.global ⟨⟨0, .arr .nat .bool⟩, Sum.inr Op.isZero, Fin.elim0⟩) t

def pred (t : Term base Γ .nat) : Term base Γ .nat :=
  .app (.global ⟨⟨0, .arr .nat .nat⟩, Sum.inr Op.pred, Fin.elim0⟩) t

def pair (x y : Term base Γ .nat) : Term base Γ pairTy :=
  lem_app% ((Data.pair .nat .nat).map Hom.left) [x, y]

def fst (x : Term base Γ pairTy) : Term base Γ .nat :=
  .app ((Data.fst .nat .nat).map Hom.left) x

/-- In the final call, index zero is the result of the inner call. -/
def body : Body base sig (one pairTy) .nat :=
  let m := fst (.var 0)
  let n := Term.app ((Data.snd .nat .nat).map Hom.left) (.var 0)
  .branch (isZero m) (.ret (.app (Data.succ.map Hom.left) n))
    (.branch (isZero n) (.tail 0 (pair (pred m) ((Data.numeral 1).map Hom.left)))
      (.call 0 (pair m (pred n)) (.tail 0 (pair (pred (fst (.var 1))) (.var 0)))))

def group : Group base sig := ⟨fun _ => .plain body⟩

@[instance_reducible] def order (δ : TyEnv 0) : WellFoundedRelation (Key sig δ) :=
  invImage (fun x => x.2) (Prod.lex Nat.lt_wfRel Nat.lt_wfRel)

end Ackermann

def loopSig : Signature 0 1 := ⟨fun _ => .nat, fun _ => .nat⟩

/-- At zero return zero. At positive inputs call the same function on the
same input, optionally applying successor to the recursive result. -/
def loop (grow : Bool) : Group Data.fragment loopSig :=
  let self := Term.app Data.succ (.var 0)
  ⟨fun _ => .nat (.ret (Data.numeral 0))
    (if grow then .call 0 self (.ret (.app Data.succ (.var 0))) else .tail 0 self)⟩

def loopImpl (v : Nat) (δ : TyEnv 0) : Table loopSig δ Id :=
  fun ⟨_, n⟩ => if (show Nat from n) = 0 then Nat.zero else v

end Silmaril.Logic.Lem.Recursion.Examples
