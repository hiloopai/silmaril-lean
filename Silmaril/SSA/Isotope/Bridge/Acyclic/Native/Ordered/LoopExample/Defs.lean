module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.Loop.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.ReqExample.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.KTree.NormExample.Defs

/-! # A reachable loop whose back edge carries a request

The signature of `PreTestKTreeReqExample` (the test, requests `s_l : () → ()`),
captured input `a`, one outward exit of payload `()`. The loop header
receives a packet `x : ()`; it is entered with `a`:

    body l      : case test(x) of inl _ => back s_l(x) | inr _ => exit x
    swapBody l  : case test(x) of inl _ => exit s_l(x) | inr _ => back x

The body is written finite-exit code at `[(), ()]`: position `0` is the back
edge to the header, position `1` the single outward exit. `loop l sw` is the
native cyclic CFG `cfg (br 0 a) 1 [body]` at `[()]`.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native.LoopExample

open LetCase.LocallyNameless (Derivation)
open LetCase.Structural.Reply (Γ₀)
open LetCase.Structural.Finite.Stop.PureAtom.PreGenExample (Lv N)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestShapeReplyExample (Δa)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeReqExample (Sig exitTy)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeNormExample (s dTest)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TSig)

/-- The single outward exit. -/
abbrev outTypes : Fin 1 → Ty Unit := fun _ => N
abbrev outs : LCtx (Ty Unit) := List.ofFn outTypes

/-- Header packet, then the input. -/
abbrev Δx : BoundCtx (Ty Unit) 2 := Δa.snoc N

/-- `case test(x) of inl _ => back s_l(x) | inr _ => exit x`. -/
abbrev body (l : Lv) : FiniteExit Sig (N :: outs) Δx :=
  .case (A := .unit) (B := .unit) ⟨_, dTest (.bv (ι := 0))⟩
    (.br (i := 0) rfl ⟨_, .op (f := s l) (.bv (ι := 1))⟩)
    (.br (i := 1) rfl ⟨_, .bv (ι := 1)⟩)

/-- `case test(x) of inl _ => exit s_l(x) | inr _ => back x`. -/
abbrev swapBody (l : Lv) : FiniteExit Sig (N :: outs) Δx :=
  .case (A := .unit) (B := .unit) ⟨_, dTest (.bv (ι := 0))⟩
    (.br (i := 1) rfl ⟨_, .op (f := s l) (.bv (ι := 1))⟩)
    (.br (i := 0) rfl ⟨_, .bv (ι := 1)⟩)

abbrev written (l : Lv) : Bool → FiniteExit Sig (N :: outs) Δx
  | false => body l
  | true => swapBody l

/-- The entry operand: the input `a`. -/
abbrev entry : Operand Sig Δa N := ⟨.bv 0, .bv (ι := 0)⟩

/-- The loop. -/
abbrev loop (l : Lv) (sw : Bool) : Region Sig :=
  loopRegion (Morphism.CaseSSA.erase entry.1) (written l sw).toSSA

/-- Explicit derivations of the packed body terms. -/
abbrev dBody (l : Lv) : (sw : Bool) → Derivation Sig Γ₀ Δx (written l sw).encode.toLetCase.1 exitTy
  | false => .case (A := .unit) (B := .unit) (.op (f := TSig.test) (.bv (ι := 0)))
      (.inl (.op (f := (TSig.eprim false l : Sig)) (.bv (ι := 1)))) (.inr (.inl (.bv (ι := 1))))
  | true => .case (A := .unit) (B := .unit) (.op (f := TSig.test) (.bv (ι := 0)))
      (.inr (.inl (.op (f := (TSig.eprim false l : Sig)) (.bv (ι := 1))))) (.inl (.bv (ι := 1)))

end Silmaril.Isotope.LambdaSSA.Acyclic.Native.LoopExample
