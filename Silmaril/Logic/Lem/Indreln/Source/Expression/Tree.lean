module

public import Silmaril.Logic.Lem.Surface.Syntax.Defs

/-! # Expression positions in compound rule arguments and guards

The name restriction visits every expression, even in an unreachable
arm or an unused initializer. A pattern, type or field label cannot
call a predicate. The file compiler checks their bindings separately.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Tree
open Surface

def record (base : Option Expr) (fs : List (Path × Expr)) : List Expr :=
  base.toList ++ fs.map Prod.snd

def cases (scrutinee : Expr) (arms : List (Pattern × Expr)) : List Expr :=
  scrutinee :: arms.map Prod.snd

def domain : Binder Expr → Option Expr
  | .name _ => none
  | .set _ e | .list _ e => some e

def comprehension (elem : Expr) (bs : List (Binder Expr)) (pred : Expr) : List Expr :=
  elem :: pred :: bs.filterMap domain

end Silmaril.Logic.Lem.Indreln.Source.Tree
