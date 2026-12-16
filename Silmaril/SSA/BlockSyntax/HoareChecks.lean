module

public import Silmaril.SSA.BlockSyntax.Hoare
public import Silmaril.SSA.BlockSyntax.Scalar

/-! # Assertions and programs keep the selected logic's indices -/

namespace Silmaril.SSA.BlockSyntax

open Silmaril.Logic.Hoare.Typed

variable {P : Program} (L : HoareLogic P) {i : P.Input} {o : P.Output}
  (p : L.Pre i) (c : P.Code i o) (q : L.Post i o)

example [WP L] :
    ssa_total%[L] { requires ssa_pre%[L, i] { wp L c q }; c;
      ensures ssa_post%[L, i, o] { q } } :=
  wp_valid

example [WLP L] :
    ssa_partial%[L] { requires p; c; ensures q } ↔ p ≤ wlp L c q :=
  partial_iff_le_wlp

example {C : Type} (M : HoareLogic (Program.plain C))
    (pre : M.Pre ()) (prog : C) (post : M.Post () ()) :
    total%[M, (), ()] { requires pre; prog; ensures post } →
      partial%[M, (), ()] { requires pre; prog; ensures post } :=
  TotalCorrectness.toPartial

#guard_msgs (drop info) in
#check_failure ssa_pre%[L, i] { q }

#guard_msgs (drop info) in
#check_failure ssa_post%[L, i, o] { p }

-- Quoting a proposition cannot inhabit it.
#guard_msgs (drop info) in
#check_failure (ssa_partial%[L] { requires p; c; ensures q } : PartialCorrectness L p c q)

open Silmaril.MLIR.Arith (Width Block Var)

variable (M : HoareLogic (Program.of Block)) (w : Width)
  (before : Var [w] w → M.Pre [w]) (after : Var [w] w → M.Post [w] w)

example : ssa_post%[M, [w], w] {
    ssa_refs%[Scalar.backend] (%arg : w) { after(%arg) }
  } = after .here := rfl

#guard_msgs (drop info) in
#check_failure ssa_refs%[Scalar.backend] (%unused : true) { Nat.zero() }

example :
    (ssa_partial%[M] using Scalar.backend {
      ^entry(%x : w) : w =>
        requires before(%x);
        %y = Scalar.addi(%x, %x) : w;
        yield %y;
        ensures after(%x)
    }) ↔ PartialCorrectness M (before .here)
      (Block.letOp (.binary .addi .here .here) (.yield .here)) (after .here) := Iff.rfl

/-- error: unknown SSA value '%y' -/
#guard_msgs in
example : Prop := ssa_partial%[M] using Scalar.backend {
  ^entry(%x : w) : w =>
    requires before(%x);
    %y = Scalar.addi(%x, %x) : w;
    yield %y;
    ensures after(%y)
}

-- A macro-introduced operand cannot capture an identically spelled entry name.
local macro "hiddenInput!" f:ident : ssaOp => `(ssaOp| $f:ident(%x))

#guard_msgs (drop info) in
#check_failure ssa_partial%[M] using Scalar.backend {
  ^entry(%x : w) : w =>
    requires before(%x);
    yield %x;
    ensures hiddenInput! after
}

end Silmaril.SSA.BlockSyntax
