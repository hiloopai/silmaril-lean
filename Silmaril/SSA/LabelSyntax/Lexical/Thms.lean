module

public import Silmaril.SSA.LabelSyntax.Lexical.Defs

/-! New checks of the lexical syntax and Neel Krishnaswami's region translation. -/

open SSA
open scoped Silmaril.SSA.LabelSyntax

namespace Silmaril.SSA.LabelSyntax.Lexical

variable {S : Sig} {Γ K : Ctx S} {A B : S.Ty}

/-- Jumping to the second exit uses the second projection of the smaller record. -/
public theorem tr_second :
    (lexSSA% [x] [first, second] { br second(x) } : Rgn S (B :: Γ) (A :: B :: K)).tr =
      lab% [x] [k] { call(snd(fst(k)), x) } := rfl

/-- Check the actual fixed point and projections produced for a forwarding block. -/
public theorem tr_forward :
    (lexSSA% [a] [out] { where { br go(a) } [go(x : A) => br out(x)] } :
      Rgn S (A :: Γ) (A :: K)).tr =
      lab% [a] [exits] {
        slet all := (exits, snd(fix both := exits;
          (top(), fun x =>
            slet labels := (fst(both), snd(snd(both)));
            call(snd(fst(labels)), x))));
        call(snd(all), a)
      } := rfl

-- Forward and backward references, different parameter types, and a captured input.
example : Rgn S [A, B] [B] :=
  lexSSA% [a, b] [out] {
    where { br start(a) } [
      start(x : A) => br finish(inl(b)),
      finish(y : .sum B A) => case y of | ok => br out(ok) | retry => br start(retry)
    ]
  }

-- The inner label shadows the outer one and the parameter shadows the input.
example : Rgn S [A] [A] :=
  lexSSA% [x] [out] {
    where { br go(x) } [
      go(x : A) => where { br go(()) } [go(y : .unit) => br out(x)]
    ]
  }

-- A macro-introduced label cannot capture a caller's exit with the same spelling.
local macro "jumpVia%" k:ident A:term:max : term =>
  `(lexSSA% [x] [$k] { where { br go(x) } [go(y : $A) => br $k(y)] })

example : (jumpVia% go A : Rgn S [A] [A]) =
    lexSSA% [x] [out] { where { br localGo(x) } [localGo(y : A) => br out(y)] } := rfl

example (f : S.EOp) : Rgn S [S.esrc f] [S.etrg f] :=
  lexSSA% [a] [out] { let b ← eop(f, a); br out(b) }

example : Rgn S [.sum A B] [A, B] :=
  lexSSA% [s] [l, r] { case! s of | a => br l(a) | b => br r(b) }

example : Rgn S [.prod A B] [B] :=
  lexSSA% [p] [out] { let (a, b) ← p; let c := b; br out(c) }

example : Rgn S [.zero] [] := lexSSA% [x] [] { abort(x) }

local elab "lexReturn%" x:ident : term <= ty => do
  elaborate #[x] #[x] (← `(labelExpr| br $x($x:ident))) ty

example : (lexReturn% x : Rgn S [A] [A]) = .br .z (.var .z) := rfl

/-- error: duplicate binder 'k' -/
#guard_msgs in
example : Rgn S [A] [A] :=
  lexSSA% [v] [out] { where { br k(v) } [k(x : A) => br out(x), k(y : A) => br out(y)] }

/-- error: unknown variable 'x' -/
#guard_msgs in
example : Rgn S [A] [A] :=
  lexSSA% [v] [out] { where { br one(v) } [one(x : A) => br two(x), two(y : A) => br out(x)] }

/-- error: unknown label 'x' -/
#guard_msgs in
example : Rgn S [A] [A] := lexSSA% [x] [out] { br x(x) }

#guard_msgs (drop info) in
#check_failure (lexSSA% [x] [out] { br out(x) } : Rgn S [.unit] [.zero])
#guard_msgs (drop info) in
#check_failure (lexSSA% [v] [out] { br out(loop x := v; inl(x)) } : Rgn S [A] [A])
#guard_msgs (drop info) in
#check_failure (lexSSA% [v] [out, extra] { br out(v) } : Rgn S [A] [A])

end Silmaril.SSA.LabelSyntax.Lexical
