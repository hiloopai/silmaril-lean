module

public import Silmaril.Calculi.IndexedKrishnaswami.Defs

/-!
# Execution and institution comparison for indexed MLIR packets

The isomorphisms use the pure regionless image at a fixed ordered
interface. The candidate-validation theorem also accepts noncanonical code.
-/

@[expose] public section

namespace SSA.Indexed.MLIR

open Silmaril.MLIRSSA (packet sig Backend BinaryModel exits encode)
open Silmaril.Calculi.SSABridge (toRegion)
open Silmaril.MLIR.Institution (Model Equation Assignment Interpretation)
open CategoryTheory Silmaril.Logic.Institution

variable {S T : Vocabulary} {n m : Nat} {Γ : Fin n → S.Ty} {Δ : Fin m → S.Ty}
    {d : Dialect} (layout : Layout d)

/-- The isomorphism's block map agrees with the direct indexed compiler. -/
theorem blocks_emit (p : Silmaril.MLIR.Institution.Block S Γ Δ) :
    blocks d p = emitted d layout p := by
  apply (lower d).injective
  rw [blocks, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact Subtype.ext (emit_expand layout p).symm

theorem emit_injective : Function.Injective (emit layout (S := S) (Γ := Γ) (Δ := Δ)) :=
  fun p q h => Silmaril.MLIRSSA.block_injective
    ((emit_expand layout p).symm.trans ((congrArg Expr.expand h).trans (emit_expand layout q)))

/-- The unique finite exit is at label zero with precisely the packed MLIR results. -/
theorem exits_iff (M : Model S) (p : Silmaril.MLIR.Institution.Block S Γ Δ)
    (env : Assignment M.carrier Γ) (l : Nat) (v : Silmaril.Isotope.Value (Silmaril.MLIRSSA.Atom M)) :
    exits M Γ (toRegion (emit layout p).expand) env l v ↔
      l = 0 ∧ v = encode M (fun i => (p i).denote M env) := by
  rw [emit_expand]
  exact Silmaril.MLIRSSA.region_eval_iff M p env l v

/-- A semantic certificate on each candidate suffices even outside the compiler image. -/
theorem validate (M : Model S) (e : Equation S)
    (x y : Expr d (sig S) .pure [packet e.context] (packet e.results))
    (hx : exits M e.context (toRegion x.expand) =
      exits M e.context (toRegion (emit layout e.lhs).expand))
    (hy : exits M e.context (toRegion y.expand) =
      exits M e.context (toRegion (emit layout e.rhs).expand)) :
    e.Holds M ↔ exits M e.context (toRegion x.expand) = exits M e.context (toRegion y.expand) := by
  rw [hx, hy, emit_expand, emit_expand]
  exact (Silmaril.MLIRSSA.region_agree M e.lhs e.rhs).symm

variable (d : Dialect)

/-- Natural on all regionless MLIR signature maps. -/
noncomputable def intrinsicIso : institution d ≅ Backend.intrinsic.institution :=
  NatIso.ofComponents (roomIso d) (fun {X Y} f => by
    change ((roomIso d X).hom ≫ Backend.intrinsic.institution.map f ≫ (roomIso d Y).inv) ≫
      (roomIso d Y).hom = (roomIso d X).hom ≫ Backend.intrinsic.institution.map f
    simp [Category.assoc])

noncomputable def mlirIso :
    Silmaril.MLIR.Institution.institution (withRegions := false) ≅ institution d :=
  Backend.intrinsic.iso ≪≫ (intrinsicIso d).symm

noncomputable def lambdaSSAIso : institution d ≅ Backend.lambdaSSA.institution :=
  intrinsicIso d ≪≫ Silmaril.MLIRSSA.intrinsicLambdaSSA

noncomputable def institutions :
    (show CoIns from ⟨_, Silmaril.MLIR.Institution.institution (withRegions := false)⟩) ≅
      (show CoIns from ⟨_, institution d⟩) :=
  Silmaril.SSA.IndexedProducts.coInsIso (mlirIso d)

theorem reduct (f : S ⟶ T) : ((institution d).map f).mod =
    Discrete.functor (fun M : BinaryModel T => Discrete.mk (M.reduct f)) :=
  Backend.intrinsic.reduct f

/-- The source-to-target corridor actually uses the compiled operands. -/
theorem sentence_emit (layout : Layout d) (e : Equation S) :
    ((mlirIso d).hom.app S).sen e =
      ⟨e.inputs, e.outputs, e.context, e.results, emitted d layout e.lhs, emitted d layout e.rhs⟩ :=
  congrArg₂ (Sentence.mk _ _ e.context e.results) (blocks_emit layout e.lhs) (blocks_emit layout e.rhs)

/-- Substitution of operation bodies can change the target dialect.
Satisfaction still agrees with the interpretation reduct. -/
theorem validate_interpretation (f : Interpretation S T) (M : BinaryModel T) (e : Equation S) :
    (room d T).Sat ⟨M⟩ (((mlirIso d).hom.app T).sen (f.equation e)) ↔
      e.Holds (f.reduct M.indexed) :=
  (((mlirIso d).hom.app T).sat ⟨M⟩ _).trans (f.satisfaction M.indexed e)

/-- At a fixed layout, comparing the compiled trees is complete for the
uninterpreted regionless vocabulary. Extra primitive equations or a fixed
machine model can equate more terms. -/
theorem valid_iff (layout : Layout d) (e : Equation S) :
    (∀ M, e.Holds M) ↔ emit layout e.lhs = emit layout e.rhs :=
  (Silmaril.MLIRSSA.valid_iff e).trans
    ⟨congrArg (emit layout), fun h => emit_injective layout h⟩

/-- Beyond the pure image, preserve and reflect satisfaction for core
equations expanded by an interpretation admitting isolated regions. -/
theorem validate_expansion {U V : Silmaril.MLIR.Institution.Signature true}
    (f : Interpretation U V) (M : Model V) (e : Equation (Silmaril.MLIRSSA.core.obj U)) :
    (f.equation (Silmaril.MLIRSSA.embed e)).Holds M ↔
      (room d (Silmaril.MLIRSSA.core.obj U)).Sat
        ⟨BinaryModel.ofIndexed (Silmaril.MLIRSSA.restrict (f.reduct M))⟩
        (((mlirIso d).hom.app _).sen e) :=
  (Backend.intrinsic.validate_expansion f M e).trans
    (((intrinsicIso d).inv.app _).sat _ _).symm

end SSA.Indexed.MLIR
