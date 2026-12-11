module

public import Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Read

/-! # Inspect recursive installations inside a larger linked development -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Source.Written.Curried
open Elaboration Reconstruction.Whole
variable {C : Reconstruction.Whole.Contract} {K : C.Law} {r : Option Elaboration.Rules}

/-- One observation at the actual extension per selected recursive
declaration. This diagnostic makes no claim about other job kinds. -/
def observeCode (read : InstallReader K r) {w js v} (c : Code w js v) (h : w.rules = r) :
    List (List Elaboration.Key × Bool) :=
  match c with
  | .done _ => []
  | .install (s := s) (d := d) (p := p) i _ rest =>
    let tail := observeCode read rest (i.extension.rules_eq.trans h)
    if d.val matches .value (.recursive ..) then (p.values.map s.key, (read h i).isSome) :: tail else tail
  | .defn _ _ _ _ tail => observeCode read tail h
  | .claim _ tail => observeCode read tail h

def observe (read : InstallReader K r) {t reg w fs out v} (c : Files t reg w fs out v) (h : w.rules = r) :
    List (List Elaboration.Key × Bool) :=
  match c with
  | .nil .. => []
  | .cons a rest => observeCode read a.code h ++ observe read rest (a.code.extension.rules_eq.trans h)

def observations {t ss} (d : Lem.Standard.Linked t ss) : List (List Elaboration.Key × Bool) :=
  observe (C := all t) (K := Matches t) (standardReader d.prepared) d.development.files rfl

end Silmaril.Logic.Lem.Recursion.Source.Written.Curried
