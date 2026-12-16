module

public import Silmaril.SSA.SSAReorder.Thms
public import Silmaril.SSA.Krishnaswami.Ord.Example.Thms

/-! Typed instances of Neel Krishnaswami's chain in §3.6, with two label orders. -/

@[expose] public section

namespace SSA.Ord.ReorderExamples

variable {S : Sig} {A B : S.Ty} {Γ L : Ctx S}

/-- Exchange two labels, keeping their argument types. -/
def swap : Ren [A, B] [B, A]
  | _, .z => .s .z
  | _, .s .z => .z

/-- Declare one child. -/
def one (b : SRgn S (B :: Γ) L) : ∀ ⦃C : S.Ty⦄, Var [B] C → SRgn S (C :: Γ) L
  | _, .z => b

/-- `main` binds `z = input` and jumps to `a`. Block `a(u)` jumps to
its child `b` with `(u,u)`. Block `b` exits with `z`. -/
def nested (A : S.Ty) : SRgn S [A] [A] :=
  .let_ (.var .z) <|
    .tmr [.unit] (.br .z .unit) <| one <|
      .tmr [.prod .unit .unit] (.br .z (.pair (.var .z) (.var .z))) <| one <|
        .tmr [] (.br (.s (.s .z)) (.var (.s (.s .z)))) (fun _ x => nomatch x)

/-- Siblings in the order `b,a`. The last jump selects a variable of main. -/
def siblingBody (x : Var [A, A] A) : SRgn S [A, A] [A] :=
  .tmr [.prod .unit .unit, .unit] (.br (.s .z) .unit) <|
    SRgn.caseBlocks
      (.tmr [] (.br (.s (.s .z)) (.var (.s x))) (fun _ y => nomatch y))
      (.tmr [] (.br .z (.pair (.var .z) (.var .z))) (fun _ y => nomatch y))

/-- The same chain with `b` beside `a`. -/
def siblings (A : S.Ty) : SRgn S [A] [A] := .let_ (.var .z) (siblingBody .z)

/-- Same control flow, but `b` reads the input directly. -/
def changed (A : S.Ty) : SRgn S [A] [A] := .let_ (.var .z) (siblingBody (.s .z))

open Example

/-- The §3.6 program with the signatures of §3.4. Main binds `n = ten ()`.
Block `a` jumps to its child `b`, which binds `t = add (n,n)` and returns `t`. -/
def tenNested : SRgn sig [] [nat] :=
  .pop Op.ten .unit <|
    .tmr [.unit] (.br .z .unit) <| one <|
      .tmr [.unit] (.br .z .unit) <| one <|
        .pop Op.add (.pair (.var (.s (.s .z))) (.var (.s (.s .z)))) <|
          .tmr [] (.br (.s (.s .z)) (.var .z)) (fun _ x => nomatch x)

/-- The nesting tree for the §3.6 program, listing the siblings `b,a`. -/
def tenSiblings : SRgn sig [] [nat] :=
  .pop Op.ten .unit <|
    .tmr [.unit, .unit] (.br (.s .z) .unit) <|
      SRgn.caseBlocks
        (.pop Op.add (.pair (.var (.s .z)) (.var (.s .z))) <|
          .tmr [] (.br (.s (.s .z)) (.var .z)) (fun _ x => nomatch x))
        (.tmr [] (.br .z .unit) (fun _ x => nomatch x))

end SSA.Ord.ReorderExamples
