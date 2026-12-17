module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.EqExample.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.AssnLaws.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.OpLift.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.Eff.Thms
import Silmaril.Proofs.SSA.KrishnaswamiStep2.Std.EqExample

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/EqExample.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open _root_.SSA.Vff77e904.Ref
open _root_.SSA.Designated.SC.Std
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

local macro "ok" : term => `(by decide)

/-- `free(x); exit 7`, from `x ↦ 7 ∗ obs(⊤, ∅)`. -/
theorem freeExit_der :
    CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) (fun _ => Ref.CRule.NoDetRoA1)
      (.reg .part (lty7 (𝔸 := 𝔸)).wk freeExit mid7 (Fx.both Fx.detNb Fx.one)) :=
  proof_freeExit_der

/-- `let v = read(x); free(x); exit v`, from `x ↦ 7 ∗ obs(⊤, ∅)`. -/
theorem readFree_der :
    CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) (fun _ => Ref.CRule.NoDetRoA1)
      (.reg .part (lty7 (𝔸 := 𝔸)).wk readFree mid7
        (Fx.both Fx.one (Fx.both Fx.detNb Fx.one))) :=
  proof_readFree_der

/-- `let x = alloc(7); free(x); exit 7`, from `obs(⊤, ∅)`. -/
theorem prog3'_der :
    CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) (fun _ => Ref.CRule.NoDetRoA1)
      (.reg .part lty7 prog3' (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅)
        (Fx.both Fx.detNb (Fx.both Fx.detNb Fx.one))) :=
  proof_prog3'_der

/-- `exit 7`, from `obs(⊤, ∅)`. -/
theorem exit7_der :
    CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) (fun _ => Ref.CRule.NoDetRoA1)
      (.reg .part lty7 exit7 (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) Fx.one) :=
  proof_exit7_der

theorem prog3_eq_noRo (b : Bool) :
    CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) (fun _ => Ref.CRule.NoDetRoA1)
      (.eqReg b lty7 prog3 exit7 (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅)) :=
  proof_prog3_eq_noRo b

/-- **The equation**, at the rules but `eq-effect`, `det`, `fix-unif` and `acquire₁`:
`prog3_eq_noRo` with more rules. -/
theorem prog3_eq (b : Bool) :
    CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) (fun _ => Ref.CRule.NoDetA1)
      (.eqReg b lty7 prog3 exit7 (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅)) :=
  (prog3_eq_noRo b).mono fun _ _ h => h.1

end

end SC.Std

end SSA.Vff77e904
