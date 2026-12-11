module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Ordered.Code

/-! # Original typed operands of an ordered numeric group -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Ordered.Matrix
open Core Reconstruction
open Numeric.Source.Meaning (profile references names context env direct valuesAt)
open Numeric.Source.Meaning.Varying (Incoming atModel data payloads)
open Numeric.Class.Qualified (resolution Form)

variable {k : Nat} {qualified : Bool} {h : Header k qualified} {w notes s P bs}
    (m : Matrix (h := h) w notes s P bs) (v : h.Index) (i : Fin k) (j : Fin (m.layout.rows i).length)

/-- No row is omitted, even if a preceding pattern always wins. -/
theorem lowers : Numeric.Source.LowersIn (resolution w notes s.visible (h.spec i).needs) (m.locals i j)
    ((m.layout.rows i).get j).2.val (m.rhs i j).checked.term := by
  rw [m.layout.annotation]; cases eq : (m.layout.raw i j).annotation with
  | none => exact (m.rhs i j).checked.lowers
  | some t => exact .typed ((m.rhs i j).annotation t eq) (m.rhs i j).checked.lowers

abbrev operand : Whole.Context :=
  ⟨h.params.types, Numeric.Source.Meaning.names (m.locals i j), context v.val (m.locals i j),
   (m.layout.result i).erase v.val, profile s.visible (h.plain i) v.val
     (references w.frame s.visible (h.plain i) v.val (Form w notes s.visible (h.spec i).needs v.val v.property))⟩

variable {T : TypeModel} (hd : w.types = Numeric.Vector.types T)

/-- The tree is chosen before any incoming model or candidate. -/
noncomputable def tree : (m.operand v i j).Tree w s.visible (m.layout.raw i j).body.val :=
  (Numeric.Class.Qualified.reads_varying hd v.property (m.rhs i j).checked.lowers).choose

include hd in
theorem typed : (m.operand v i j).Typed w s.visible (m.layout.raw i j).body.val :=
  (m.tree v i j hd).typing

variable (M : Incoming w.frame) (δ : TyEnv h.params.types.length)

noncomputable def value :
    letI := Numeric.Vector.types T
    Env δ (Numeric.Source.ctx (m.locals i j) v.val) → Val δ ((m.layout.result i).erase v.val) :=
  letI := Numeric.Vector.types T
  fun ρ => (m.tree v i j hd).denote (atModel (w := w.frame) hd M) δ
    (direct (s := h.plain i) v.property (valuesAt (w := w.frame) hd M v.property (Form.value (ds := (h.spec i).needs) (atModel (w := w.frame) hd M))) δ)
    (Numeric.Source.Meaning.env (s := h.plain i) v.val δ (m.locals i j) ρ)

theorem eval_tree (base : data w.frame M) (inputs : payloads w.frame M v.val v.property (m.rhs i j).checked.term) :
    m.value v i j hd M δ = (m.rhs i j).checked.term.eval (atModel (w := w.frame) hd M) v.val v.property δ :=
  funext ((Numeric.Class.Qualified.reads_varying hd v.property (m.rhs i j).checked.lowers).choose_spec
    M (fun _ _ => base) inputs δ)

/-- Interpret the saved tree in the pattern's telescope. -/
noncomputable def answer : @Reconstruction.Expression.Site.Value _ w.types δ (m.site v i j) :=
  letI := w.types
  let f := Eq.ndrec (motive := fun D => @Env _ _ D δ (Numeric.Source.ctx (m.locals i j) v.val) →
    @Val _ D δ ((m.layout.result i).erase v.val)) (m.value v i j hd M δ) hd.symm
  fun ρ => f (Clauses.Body.pull (m.placement v i j) δ ρ)

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Ordered.Matrix
