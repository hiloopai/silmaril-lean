module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatParse.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFloatInner

/-! # The signed float window before a stopping cursor, such as an ascription's `:`

`FloatParse.expr_float_signed` reads the signed float window `floatSignedKinds neg mag` (an
optional `-`, then `FLOAT` or `inf`) before a token that ends an expression (`;`, `)`, `]`, `}`,
`,`). The `f32` literal `(±mag : f32)` has the same window before `:`. `:` is not such a token:
it is consumed by the enclosing ascription, so the inner expression must stop in front of it.

`expr_float_signed_tail` generalizes the window parse to any following cursor `j`, given only
the tail-stop property there:

* **tail-stop at `j`** (`ht`): production `exprTail`, called at cursor `j` with any fuel `n' + 1`,
  level, start and kind, returns its left operand and does not move.

Under it, production `expr ts (n + 4) 0 false`, for every `n`, consumes exactly the window and
returns `signedFloat neg mag` up to locations. The cursor `i` and the suffix are arbitrary.
For the negative window, the operand of `-` is parsed at level 13 and also stops at `j`.

`expr_float_signed_colon` is the case where `:` follows the window. Its tail-stop hypothesis at
the `:` is exactly what the `i64` lane's `frun_exprTail_colon` (#8735) proves for any `:`
cursor. It is kept as a hypothesis here so that work is not duplicated. Before `;`, `)`, `]`,
`}` and `,` the hypothesis is proved (`tailStops_of_stops` in the proof module), which recovers
`expr_float_signed`.

This is the inner window only. The outer parenthesized ascription and the `f32` module are not
covered here. No elaboration claim.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL

/-- **The signed float window before a tail-stop cursor.** -/
theorem expr_float_signed_tail {ts : Array LToken} {i n : Nat} {neg : Bool} {mag : String}
    {r : List Token} (h : (KL ts).drop i = floatSignedKinds neg mag ++ r)
    (ht : ∀ n' mp s (lhs : Instr Loc) (k : Parse.Kind),
      frun (Parse.exprTail ts (n' + 1) mp false s lhs k) (i + (floatSignedKinds neg mag).length)
        = .ok ((lhs, k), i + (floatSignedKinds neg mag).length)) :
    ∃ e, frun (Parse.expr ts (n + 4) 0 false) i =
      .ok ((e, .plain), i + (floatSignedKinds neg mag).length) ∧
      relocInstr Loc.dummy e = signedFloat neg mag :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatInner.frun_float_signed_tail h ht

/-- **The signed float window before `:`**, given the tail-stop at the `:`. -/
theorem expr_float_signed_colon {ts : Array LToken} {i n : Nat} {neg : Bool} {mag : String}
    {r : List Token} (h : (KL ts).drop i = floatSignedKinds neg mag ++ .colon :: r)
    (ht : ∀ n' mp s (lhs : Instr Loc) (k : Parse.Kind),
      frun (Parse.exprTail ts (n' + 1) mp false s lhs k) (i + (floatSignedKinds neg mag).length)
        = .ok ((lhs, k), i + (floatSignedKinds neg mag).length)) :
    ∃ e, frun (Parse.expr ts (n + 4) 0 false) i =
      .ok ((e, .plain), i + (floatSignedKinds neg mag).length) ∧
      relocInstr Loc.dummy e = signedFloat neg mag :=
  expr_float_signed_tail h ht

end Silmaril.Wasm.Wax.Full.Decompile.Param
