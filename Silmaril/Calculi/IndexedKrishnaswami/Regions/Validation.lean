module

public import Silmaril.Calculi.IndexedKrishnaswami.Regions.Presentation
public import Silmaril.SSA.IndexedLambdaSSA.Semantics.Defs

/-! # Native code generation and validation of isolated pure MLIR -/

@[expose] public section

namespace SSA.Indexed.MLIR.Regions

open Silmaril.MLIR.Institution (Model Equation Assignment Interpretation)
open Silmaril.MLIRSSA (sig packet exits encode region)
open Silmaril.Calculi.SSABridge (Op toRegion)

variable {S T : Vocabulary} {n m : Nat} {Γ : Fin n → S.Ty} {Δ : Fin m → S.Ty}
    {d : Dialect} (layout : Layout d)

def emit (u : Silmaril.MLIR.Institution.Block S Γ Δ) :
    Expr d (sig (target S)) .pure [packet (data ∘ Γ)] (packet (data ∘ Δ)) :=
  MLIR.emit layout (lower u)

theorem emit_expand (u : Silmaril.MLIR.Institution.Block S Γ Δ) :
    (emit layout u).expand = Silmaril.MLIRSSA.block (lower u) :=
  MLIR.emit_expand layout (lower u)

theorem blocks_emit (u : Silmaril.MLIR.Institution.Block S Γ Δ) :
    (Presentation.spelling d).blocks u = MLIR.emitted d layout (lower u) :=
  MLIR.blocks_emit layout (lower u)

theorem emit_injective : Function.Injective (emit layout (S := S) (Γ := Γ) (Δ := Δ)) :=
  (MLIR.emit_injective layout).comp lower_injective

def encodeData (M : Model S) (x : Assignment M.carrier Δ) :=
  let Y : Fin m → (target S).Ty := data ∘ Δ
  encode (standard M) (Γ := Y) x

/-- The bodies may be called with arbitrary parameter assignments.
Every native finite exit has the entire ordered packet of source answers. -/
theorem exits_iff (M : Model S) (u : Silmaril.MLIR.Institution.Block S Γ Δ)
    (x : Assignment M.carrier Γ) (l : Nat) (v : Silmaril.Isotope.Value (Silmaril.MLIRSSA.Atom (standard M))) :
    exits (standard M) (data ∘ Γ) (toRegion (emit layout u).expand) x l v ↔
      l = 0 ∧ v = encodeData M (Δ := Δ) (fun i => (u i).denote M x) :=
  (MLIR.exits_iff layout (standard M) (lower u) x l v).trans
    (iff_of_eq (congrArg (fun y => l = 0 ∧ v = encodeData M (Δ := Δ) y)
      (funext fun i => denote_direct M (u i) x)))

/-- The same compiled packet can be put in a lexical tree and strictified
to ordinary SSA. Here the comparison is provable region equality. -/
theorem graph_correct (u : Silmaril.MLIR.Institution.Block S Γ Δ) :
    Rgn.Eqv (MLIR.graph layout (lower u)).region.expand (.br .z (emit layout u).expand) := by
  rw [emit_expand]
  exact MLIR.graph_correct layout (lower u)

/-- A candidate can use control flow outside the image.
Certificates compare all finite exits in the indicated model. -/
theorem validate (M : Model S) (e : Equation S)
    (u v : Silmaril.Isotope.LambdaSSA.Region (Op (sig (target S))))
    (hu : exits (standard M) (data ∘ e.context) u =
      exits (standard M) (data ∘ e.context) (region (lower e.lhs)))
    (hv : exits (standard M) (data ∘ e.context) v =
      exits (standard M) (data ∘ e.context) (region (lower e.rhs))) :
    e.Holds M ↔ exits (standard M) (data ∘ e.context) u = exits (standard M) (data ∘ e.context) v :=
  (satisfaction M e).symm.trans (Silmaril.MLIRSSA.validate (standard M) (equation e) u v hu hv)

theorem validate_interpretation (b : Presentation) (f : Interpretation S T)
    (M : Packed T) (e : Equation S) :
    (b.room T).Sat ⟨M⟩ (b.sentences T (f.equation e)) ↔ e.Holds (f.reduct M.unpack) :=
  (b.satisfaction M _).trans (f.satisfaction M.unpack e)

/-- Exact syntactic comparison is complete for unrestricted total models. -/
theorem valid_emit (e : Equation S) : (∀ M, e.Holds M) ↔ emit layout e.lhs = emit layout e.rhs :=
  (valid_iff e).trans ⟨congrArg (emit layout), fun h => emit_injective layout h⟩

/-- Universal validity agrees even if the generated primitives are
uninterpreted. Pointwise satisfaction requires a standard interpretation. -/
theorem valid_target (e : Equation S) :
    (∀ N, (equation e).Holds N) ↔ ∀ M, e.Holds M :=
  ⟨fun h M => (satisfaction M e).mp (h _),
    fun h => (Silmaril.MLIRSSA.valid_iff _).mpr (congrArg lower ((valid_iff e).mp h))⟩

namespace Extrinsic

open Silmaril.MLIRSSA (instr)

variable (M : Model S) (u : Silmaril.MLIR.Institution.Block S Γ Δ) (x : Assignment M.carrier Γ)

/-- Evaluate any indexed LetIter spelling of the compiled packet directly. -/
theorem iter_eval (v : Silmaril.SSA.IndexedLambdaSSA.Iter d Empty (Op (sig (target S))) 1)
    (h : v.expand = letIter.compile (lower u)) (w : Silmaril.Isotope.Value (Silmaril.MLIRSSA.Atom (standard M))) :
    v.Eval (instr (standard M)) Empty.elim (fun _ => encodeData M x) () w () ↔
      w = encodeData M (Δ := Δ) (fun i => (u i).denote M x) := by
  unfold Silmaril.SSA.IndexedLambdaSSA.Iter.Eval
  rw [h]
  exact (Silmaril.MLIRSSA.block_eval_iff (standard M) (lower u) x w).trans
    (iff_of_eq (congrArg (fun y => w = encodeData M (Δ := Δ) y) (funext fun i => denote_direct M (u i) x)))

/-- Evaluate any indexed λSSA spelling of the compiled region. -/
theorem region_eval (v : Silmaril.SSA.IndexedLambdaSSA.Region d (Op (sig (target S))))
    (h : v.expand = lambdaSSA.compile (lower u)) (l : Nat) (w : Silmaril.Isotope.Value (Silmaril.MLIRSSA.Atom (standard M))) :
    v.Eval (instr (standard M)) (fun _ => encodeData M x) () l w () ↔
      l = 0 ∧ w = encodeData M (Δ := Δ) (fun i => (u i).denote M x) := by
  unfold Silmaril.SSA.IndexedLambdaSSA.Region.Eval
  rw [h]
  exact (Silmaril.MLIRSSA.region_eval_iff (standard M) (lower u) x l w).trans
    (iff_of_eq (congrArg (fun y => l = 0 ∧ w = encodeData M (Δ := Δ) y)
      (funext fun i => denote_direct M (u i) x)))

end Extrinsic
end SSA.Indexed.MLIR.Regions
