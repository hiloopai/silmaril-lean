module

import Silmaril.Logic.ACL2.Translated.BStar.Thms

namespace Silmaril.Logic.ACL2.Translated.BStar

open Standard

/-! Synthetic arithmetic and list examples over the empty signature: only the built-in CONS,
EQUAL and BINARY-+ primitives are called. Sums are left as `binaryAdd` terms. -/

private def x : Name := ⟨"ACL2", "X"⟩
private def y : Name := ⟨"ACL2", "Y"⟩
private def z : Name := ⟨"ACL2", "Z"⟩
private def w : Name := ⟨"ACL2", "W"⟩
private def q : Name := ⟨"ACL2", "Q"⟩

private def plus (a b : Raw) : Raw := .call ⟨"ACL2", "BINARY-+"⟩ (RawArgs.ofList [a, b])
private def pair (a b : Raw) : Raw := .call ⟨"COMMON-LISP", "CONS"⟩ (RawArgs.ofList [a, b])
private def same (a b : Raw) : Raw := .call ⟨"COMMON-LISP", "EQUAL"⟩ (RawArgs.ofList [a, b])
private def int (n : Int) : Raw := .quote (.integer n)
private def nilRaw : Raw := .quote (.symbol ⟨"COMMON-LISP", "NIL"⟩)

private def M : Interpretation Signature.empty := fun _ _ => Object.nil

private def env (a : Int) (b : Object) : Name → Object := fun n =>
  if n = x then .integer a else if n = y then b else .nil

/-- `(b* ((z (+ x 4)) ((when (equal y 'nil)) z) (w (cons z y))) (cons w x))` -/
private def sumForm : Form :=
  ⟨[.bind z (plus (.var x) (int 4)), .when (same (.var y) nilRaw) (.var z),
    .bind w (pair (.var z) (.var y))], pair (.var w) (.var x)⟩

private def sum : Object := (Object.integer 3).binaryAdd (.integer 4)

-- The fragment's meaning: the early return is taken when Y is NIL and not taken otherwise.
example : eval? M [x, y] (env 3 .nil) sumForm.binders sumForm.body = some sum := rfl
example : eval? M [x, y] (env 3 (.cons .nil .nil)) sumForm.binders sumForm.body =
    some (.cons (.cons sum (.cons .nil .nil)) (.integer 3)) := rfl

-- The elaborated translated term is closed lambdas and IF.
example : sumForm.elaborate [x, y] =
    .lambda [z, x, y]
      (.ite (same (.var y) nilRaw) (.var z)
        (.lambda [w, z, x, y] (pair (.var w) (.var x))
          (.cons (pair (.var z) (.var y)) (.cons (.var z) (.cons (.var x) (.cons (.var y) .nil))))))
      (.cons (plus (.var x) (int 4)) (.cons (.var x) (.cons (.var y) .nil))) := rfl

-- It lowers and agrees, both by the theorem and by direct evaluation.
example : (lower Signature.empty [x, y] (sumForm.elaborate [x, y])).map
    (·.eval M (named (env 3 (.cons .nil .nil)) [x, y])) =
      some (.cons (.cons sum (.cons .nil .nil)) (.integer 3)) :=
  (elaborate_eval M _ _ [x, y] _ (by decide)).trans rfl
example : (lower Signature.empty [x, y] (sumForm.elaborate [x, y])).map
    (·.eval M (named (env 3 .nil) [x, y])) = some sum := rfl

-- Sequential rebinding shadows: `(b* ((x (cons x 'nil)) (x (cons x 'nil))) x)`.
private def nest : List Binder := [.bind x (pair (.var x) nilRaw), .bind x (pair (.var x) nilRaw)]
example : eval? M [x] (env 3 .nil) nest (.var x) =
    some (.cons (.cons (.integer 3) .nil) .nil) := rfl
example : (lower Signature.empty [x] (elaborate [x] nest (.var x))).map
    (·.eval M (named (env 3 .nil) [x])) = some (.cons (.cons (.integer 3) .nil) .nil) := rfl

-- Checked rejection: an unbound leaf, and a binder that uses a later name.
example : wellScoped Signature.empty [x] [.bind z (plus (.var q) (int 1))] (.var z) = false := rfl
example : lower Signature.empty [x] (elaborate [x] [.bind z (plus (.var q) (int 1))] (.var z)) = none :=
  rfl
example : wellScoped Signature.empty [x] [.bind z (.var w), .bind w (int 1)] (.var z) = false := rfl
example : lower Signature.empty [x] (elaborate [x] [.bind z (.var w), .bind w (int 1)] (.var z)) = none :=
  rfl

#print axioms elaborate_eval
#print axioms elaborate_isSome
#print axioms eval?_isSome

end Silmaril.Logic.ACL2.Translated.BStar
