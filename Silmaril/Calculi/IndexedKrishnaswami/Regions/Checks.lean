module

import Silmaril.Calculi.IndexedKrishnaswami.Regions.Thms

/-! # Clients of the isolated-block comparison -/

namespace SSA.Indexed.MLIR.Regions.Checks

open Silmaril.MLIR.Institution (Equation Model Assignment OpArity)
open CategoryTheory
open Boundary (law invoke identity toggle)

private def twice := law (invoke (invoke identity))

-- Each invocation passes its body a fresh, negated input.
example (b : Presentation) : (b.room _).Sat ⟨Packed.pack toggle⟩ (b.sentences _ twice) := by
  rw [b.satisfaction, Packed.unpack_pack]
  exact Boundary.toggle_twice

example : (emit mixed twice.lhs).expand = (emit allIndexed twice.lhs).expand :=
  (emit_expand mixed _).trans (emit_expand allIndexed _).symm

noncomputable example :
    (Presentation.spelling .unaryBinary).institution ≅ (Presentation.binary .lambdaSSA).institution :=
  Presentation.compare _ _

-- Older typed syntax uses the same four spelling profiles.
noncomputable example :
    (Presentation.extrinsic .letIter .unaryBinary).institution ≅
      (Presentation.extrinsic .lambdaSSA .mixed).institution :=
  Presentation.compare _ _

example (x : Assignment toggle.carrier Boundary.one) :
    Silmaril.SSA.IndexedLambdaSSA.Region.Eval (Silmaril.MLIRSSA.instr (standard toggle))
      (fun _ => encodeData toggle x) (Extrinsic.lambdaSSA.emit .indexed (lower twice.lhs))
      () 0 (encodeData toggle x) () :=
  (Extrinsic.region_eval toggle twice.lhs x _ (Extrinsic.lambdaSSA.expand_emit _ _) 0 _).mpr
    ⟨rfl, congrArg (encodeData toggle) (funext fun i => (Boundary.toggle_twice x i).symm)⟩

-- An arrow which identifies both Boolean inputs.
private def singleton (S : Vocabulary) : Model S :=
  ⟨fun _ => Unit, fun _ _ _ _ => ()⟩

private def collapse : Observable.Hom toggle (singleton Boundary.dialect) :=
  ⟨fun _ _ => (), fun _ _ => rfl⟩

example (b : Presentation) : Observable.Transports b collapse.map :=
  (Observable.transports_iff _ _).mpr collapse.natural

-- No yields, regardless of the input arity.
example {S : Vocabulary} {n} {Γ : Fin n → S.Ty}
    (u : Silmaril.MLIR.Institution.Block S Γ (Fin.elim0 : Fin 0 → S.Ty)) :
    (emit mixed u).expand = .unit := rfl

namespace Rows

-- Two region slots. The first takes and yields nothing. The second
-- takes a heterogeneous triple and yields the same fields in reverse.
private abbrev arity : OpArity true :=
  ⟨3, 3, ⟨2, Fin.cases ⟨0, 0⟩ (fun _ => ⟨3, 3⟩)⟩⟩

private abbrev types : Fin 3 → Bool := ![true, false, true]
private abbrev out := types ∘ Fin.rev
private abbrev iface : Silmaril.MLIR.Institution.Profile arity Bool :=
  ⟨types, out, Fin.cases Fin.elim0 (fun _ => types), Fin.cases Fin.elim0 (fun _ => out)⟩

private inductive Symbol : {a : OpArity true} → Silmaril.MLIR.Institution.Profile a Bool → Type
  | pass : Symbol iface

private def S : Vocabulary := ⟨Bool, Symbol⟩

private def M : Model S where
  carrier t := if (show Bool from t) then Bool else Nat
  op
    | .pass, x, bodies => bodies 1 x

private def reverse : Silmaril.MLIR.Institution.Block S types out :=
  fun i => .app (S := S) Symbol.pass (fun j => .var j)
    (Fin.cases (fun j => Fin.elim0 j) (fun _ j => .var j.rev)) i

example : width arity = 6 := by decide

example (x : Assignment M.carrier types) :
    Silmaril.MLIRSSA.exits (standard M) (data ∘ types)
      (Silmaril.Calculi.SSABridge.toRegion (emit mixed reverse).expand)
      x 0 (encodeData M (Δ := out) (fun j => x j.rev)) :=
  (exits_iff mixed M reverse x 0 _).mpr ⟨rfl, rfl⟩

example (x : Assignment M.carrier types) :
    Silmaril.SSA.IndexedLambdaSSA.Iter.Eval (Silmaril.MLIRSSA.instr (standard M))
      Empty.elim (fun _ => encodeData M x) (Extrinsic.letIter.emit .mixed (lower reverse))
      () (encodeData M (Δ := out) (fun i => x i.rev)) () :=
  (Extrinsic.iter_eval M reverse x _ (Extrinsic.letIter.expand_emit _ _) _).mpr rfl

-- The first-order context contains data sorts only. Readback and
-- recompilation also work on a block supplied by a client.
example (u : Silmaril.MLIR.Institution.Block (target S) (data ∘ types) (data ∘ out)) :
    lower (firstOrder.symm u) = u := firstOrder.apply_symm_apply u

end Rows
end SSA.Indexed.MLIR.Regions.Checks
