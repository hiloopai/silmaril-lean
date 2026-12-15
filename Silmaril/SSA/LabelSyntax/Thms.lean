module

public import Silmaril.SSA.LabelSyntax.Defs

/-!
# Substitution and scope checks for named quotations

These new Silmaril examples compute with Neel Krishnaswami's intrinsic terms
and substitutions. Each equality is checked by the kernel.
-/

open SSA
open scoped Silmaril.SSA.LabelSyntax

namespace Silmaril.SSA.LabelSyntax

variable {S : Sig} {Γ : Ctx S} {A B : S.Ty}

/-- Substitution under an iterator weakens the free argument past the loop state. -/
public theorem subst_loop (v : Tm S .pure Γ A) :
    (iter% [a] { loop x := a; inl((a, x)) } : Tm S .imp (A :: Γ) (.prod A A)).subst₁ v =
      iter% [] { loop x := up(embed(v)); inl((up(embed(v.wk)), x)) } := by
  simp only [Tm.subst₁, Tm.subst, Subst.cons, Subst.lift, Tm.up]

/-- Substitution reaches the seed of a fixed point, but its body has its own stoup. -/
public theorem ssubst_fix {L : S.LTy} (k : Lbl S Γ L (.arr A)) :
    (lab% [] [k] { fix both := k; fun x => call(fst(both), x) } :
      Lbl S Γ (.arr A) (.arr A)).ssubst k =
      lab% [] [outer] { fix both := embed(k); fun x => call(fst(both), x) } := rfl

/-- The tensor binder adds one value and replaces the computation variable. -/
public theorem subst_tensor {Δ : EEC.Ctx S} {X Y : EEC.VTy S.Base} {P : EEC.CTy S.Base}
    (v : EEC.Val S Δ X) :
    (eec% [a] [k] { let ⟨y, z⟩ := k; tens((a, y), z) } :
      EEC.Cmp S (X :: Δ) (some (.tensor Y P)) (.tensor (.prod X Y) P)).subst₁ v =
      eec% [] [k] { let ⟨y, z⟩ := k; tens((embed(v.wk), y), z) } := rfl

-- The caller's x and the x introduced by the macro have different scopes.
local macro "saveInput%" a:ident : term =>
  `(iter% [$a] { let x := (); ($a:ident, x) })

example : (saveInput% x : Tm S .pure [A] (.prod A .unit)) =
    .let_ .unit (.pair (.var (.s .z)) (.var .z)) := rfl

-- A caller's Lean name and an object variable can also share a spelling.
example (p : S.POp) : (iter% [p] { pop(p, p) } : Tm S .pure [S.psrc p] (S.ptrg p)) =
    .pop p (.var .z) := rfl

example : (iter% [x] { let (x, y) := x; (y, x) } :
    Tm S .pure [.prod A B] (.prod B A)) = .letpair (.var .z) (.pair (.var .z) (.var (.s .z))) := rfl

example : Tm S .pure [.sum A B] (.sum B A) :=
  iter% [v] { case v of | x => inr(x) | y => inl(y) }

example : Tm S .pure [.zero] A := iter% [v] { abort(v) }
example : Tm S .pure Γ .unit := iter% [] { let x := (inl(()) : .sum .unit A); () }

example (f : S.EOp) : Reg S (S.esrc f :: Γ) (.arr (S.etrg f)) :=
  lab% [v] [k] { let w := eop(f, v); call(k, w) }

example : Reg S [A] (.arr A) := lab% [k] [k] { slet j := (top(), k); call(snd(j), k) }

example {P : EEC.CTy S.Base} : EEC.Cmp S [] (some (.oplus P P)) P :=
  eec% [] [z] { match z with | l => l | r => lapp(lin x => x, r) }

example {P : EEC.CTy S.Base} : EEC.Val S [] (.lolli .empty P) :=
  eecVal% [] { lin x => absurd(x) }

example : EEC.Cmp S [] (some .one) .one := eec% [] [z] { let () := z; force(thunk(())) }

example (T : EEC.RTy S.Base) : EEC.Cmp S [] (some T.toC) T.toC :=
  eec% [] [z] { loop [T, T] y := z; inl(y) }

example (L : EEC.LTy S.Base) : EEC.Cmp S [] (some L.toC) L.toC :=
  eec% [] [k] { fix [L, L] both := k; fst(both) }

-- An external elaborator can pass the caller's expected type and scoped identifiers.
local elab "firstInput%" x:ident : term <= ty => do
  elaborate .iter #[x] #[] (← `(labelExpr| $x:ident)) ty

example : (firstInput% x : Tm S .pure (A :: Γ) A) = .var .z := rfl

/-- error: duplicate binder 'x' -/
#guard_msgs in
example : Tm S .pure [.prod A A] A := iter% [p] { let (x, x) := p; x }

/-- error: unknown variable 'a' -/
#guard_msgs in
example : Tm S .pure [.sum A A] A := iter% [v] { case v of | a => a | b => a }

/-- error: unknown stoup 'k' -/
#guard_msgs in
example : Lbl S Γ (.arr A) (.arr A) := lab% [] [k] { slet j := k; k }

/-- error: unknown stoup 'z' -/
#guard_msgs in
example : EEC.Cmp S [] (some .one) .one := eec% [] [z] { let () := z; z }

-- Test rejection by the intrinsic types independently of Lean's diagnostic wording.
#guard_msgs (drop info) in
#check_failure (iter% [x, y] { x } : Tm S .pure [A] A)
#guard_msgs (drop info) in
#check_failure (iter% [x] { loop y := x; inl(y) } : Tm S .pure [A] A)
#guard_msgs (drop info) in
#check_failure (lab% [] [k] { call(k, ()) } : Reg S Γ (.arr .zero))
#guard_msgs (drop info) in
#check_failure (eec% [] [z] { () } : EEC.Cmp S [] (some .one) .one)
#guard_msgs (drop info) in
#check_failure (iter% [] { embed(true) } : Bool)

end Silmaril.SSA.LabelSyntax
