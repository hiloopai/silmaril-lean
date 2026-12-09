module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Ordered.Replay.Defs
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.Native.Ordered.Example

/-! # Regression: native ordered validity at a written acyclic λSSA endpoint

The written structured λSSA code `codeT l m` (a join on `g(a)`, a test of it,
a join on the request `r_l(a)` with reply `(() × ()) + unit`, a case on the
reply, a test of `g(y)` on the reply's first component, a join on `s_m(w)`)
and `codeTA l m` (the second test on `g(a)`), as outward single-exit
endpoints (`Code.endpoint`).

- `codeT_region`: the written endpoint's region is a native one-block CFG
  (`.cfg`), not a LetCase term; `codeT_compile` / `codeTA_compile`: its compiled
  LetCase is `PreTestKTreeNormExample.t` / `tA`;
- **`endpoint_iff`**: **native ordered validity** of the endpoints (order of
  the native region arrows in every ordered model) holds exactly when the
  labels are ordered, through `Code.endpoint_orderedRegionValidity_iff_refine`
  and the keyed readback of the compiled code;
- **`endpoint_strict`**: a strict label refinement (`lo < hi` on the request
  `r`) is natively valid in one direction and not in the other;
- **`endpoint_swap_not`**: testing `g(a)` instead of `g(y)` after the reply is
  not natively valid, for any labels.

**Native syntactic replay** (`CodeLe`, `Native.Ordered.Replay`) on the same
written code:
- **`codeT_codeLe_iff`**: `CodeLe (codeT l m) (codeT l' m')` holds exactly when
  the labels are ordered. The derivation (`←`) is native: two operand steps at
  the written request positions inside the joins and cases, reflexivity
  elsewhere; underivability (`→`) is by soundness (`CodeLe.sound`) and
  `endpoint_iff`;
- **`codeT_codeLe_strict`**: `lo < hi` is natively derivable one way only;
- **`codeT_codeLe_swap_not`**: the swapped key is not natively derivable.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native.OrderedExample

open LetCase.Structural.Finite.Stop.PureAtom.PreGenExample (Lv N)
open LetCase.Structural.Finite.Stop.PureAtom.PreTest (TEff tTheory)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestShapeReplyExample (rtrg)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeReqExample (Sig)
open LetCase.Structural.Finite.Stop.PureAtom.PreTestKTreeNormExample (t tA)

local notation "R" => LetCase.Ordered.embedTheory (tTheory (G := Unit)
  (gsrc := fun _ => N) (gtrg := fun _ => LetCase.Structural.Finite.Stop.PureAtom.PreProd.PTy.atom ())
  (K := Bool) (P := fun _ => Lv) (src := fun _ => N) (trg := rtrg) (a₀ := ()))
local notation "Valid" => Morphism.SSAIter.OrderedRegionValidity TEff.pure R (L := fun _ : Fin 1 => N)

theorem codeT_region (l m : Lv) :
    ∃ (e : Region Sig) (b : Fin 1 → Region Sig), (codeT l m).endpoint.region = .cfg e 1 b :=
  codeT_region_proof l m

theorem codeT_compile (l m : Lv) : (codeT l m).toLetCase.1 = t l m := codeT_compile_proof l m

theorem codeTA_compile (l m : Lv) : (codeTA l m).toLetCase.1 = tA l m := codeTA_compile_proof l m

theorem endpoint_iff (l l' m m' : Lv) :
    Valid (codeT l m).endpoint.typed (codeT l' m').endpoint.typed ↔ l ≤ l' ∧ m ≤ m' :=
  endpoint_iff_proof l l' m m'

theorem endpoint_strict (m : Lv) :
    Valid (codeT .lo m).endpoint.typed (codeT .hi m).endpoint.typed ∧
      ¬ Valid (codeT .hi m).endpoint.typed (codeT .lo m).endpoint.typed :=
  endpoint_strict_proof m

theorem codeT_codeLe_iff (l l' m m' : Lv) :
    CodeLe (codeT l m) (codeT l' m') ↔ l ≤ l' ∧ m ≤ m' :=
  codeT_codeLe_iff_proof l l' m m'

theorem codeT_codeLe_strict (m : Lv) :
    CodeLe (codeT .lo m) (codeT .hi m) ∧ ¬ CodeLe (codeT .hi m) (codeT .lo m) :=
  codeT_codeLe_strict_proof m

theorem codeT_codeLe_swap_not (l m l' m' : Lv) : ¬ CodeLe (codeT l m) (codeTA l' m') :=
  codeT_codeLe_swap_not_proof l m l' m'

theorem endpoint_swap_not (l m l' m' : Lv) :
    ¬ Valid (codeT l m).endpoint.typed (codeTA l' m').endpoint.typed :=
  endpoint_swap_not_proof l m l' m'

end Silmaril.Isotope.LambdaSSA.Acyclic.Native.OrderedExample
