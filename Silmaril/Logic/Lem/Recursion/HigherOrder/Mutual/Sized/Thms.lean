module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Source
public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Family.Thms
import Silmaril.Proofs.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Close

/-! # One fresh interpretation for all admissible lengths -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized
open Core

variable {D : TypeModel} {k : Nat} {qualified : Bool} (h : Header k qualified)

namespace Header

/-- Equal erased arrows need not denote equal functions at different widths. -/
def tables : Model h.fragment ≃ ((v : h.Index) → (δ : TyEnv h.params.types.length) → Table (h.sig v) δ Id) where
  toFun Y v := (h.sig v).table (Y.reduct (h.slice v))
  invFun f := fun σ ⟨v, c⟩ => (h.sig v).model (f v) σ c
  left_inv _ := by funext σ ⟨v, c⟩; cases c; rfl
  right_inv _ := rfl

theorem table_eq (Y : @Model D h.fragment) (v : h.Index) :
    Family.table (h.instances v) Y = h.tables Y v := by
  funext δ x
  simp only [Family.table, instances, Term.value, Term.eval_map, Signature.eval_function]
  rfl

/-- Even equal erased schemes use separate symbols for distinct
assignments or members. These symbols exhaust the extension. -/
def allocation : h.Index × Fin k ≃ (Σ σ, h.fragment.Const σ) where
  toFun p := ⟨_, (h.family p.2).symbol p.1.val p.1.property⟩
  invFun z := (z.2.1, (h.sig z.2.1).slot z.2.2)
  left_inv p := by cases qualified <;> rfl
  right_inv z := by obtain ⟨_,v,c⟩ := z; cases c; cases qualified <;> rfl

theorem published (h : Header k) (Y : @Model D h.fragment) (v : h.Index) (δ : TyEnv h.params.types.length) (i : Fin k) :
    Y _ ((h.family i).symbol v.val v.property) δ = env (h.tables Y v δ) i := rfl

theorem published_at (Y : @Model D h.fragment) (v : h.Index) (δ : TyEnv h.params.types.length) (i : Fin k) :
    Y _ ((h.family i).symbol v.val v.property) δ = (h.lowered i v) ▸ env (h.tables Y v δ) i := by
  cases qualified <;> rfl

theorem symbolEq_iff {σ} (x y : h.fragment.Const σ) : (h.symbolEq σ x y).isSome ↔ x = y := by
  constructor
  · exact fun h' => ((h.symbolEq σ x y).get h').down
  · rintro rfl; cases x; simp [symbolEq]

theorem ext (v : h.Index) {δ : TyEnv h.params.types.length} {f g : @Table D _ _ (h.sig v) δ Id}
    (same : ∀ i ds, h.observe i v f ds = h.observe i v g ds) : f = g :=
  Proofs.ext h v δ f g same

end Header

namespace Origin
variable {h w notes s} {a : Format h w} (o : Origin h w notes s a) (V : Hom Numeric.Vector.fragment w.frag)

theorem observe_step (M : @Model D w.frag) (v : h.Index) (δ : TyEnv h.params.types.length)
    (f : Table (h.sig v) δ Id) (i : Fin k) (ds : Env δ (h.domains i v)) :
    h.observe i v (step (o.bodies V v) M δ f) ds =
      (a.emit o.row V v i).eval M δ (h.locals i v (o.route i) f ds) :=
  Proofs.close h i v (o.route i) M δ f ds (a.emit o.row V v i)

def solutions : Development.PrimitiveRelation w.frag h.fragment :=
  fun old Y => ∀ v, Family.solutions (h.instances v) (o.bodies V v) old Y

def sides (j : h.Index × Fin k) := Family.sides (h.instances j.1) (o.bodies V j.1) j.2

/-- One link and one model for all widths together, including when
two members have the same erased type. No solvability premise. -/
theorem targets_iff (N : @Model D (w.frag.sum h.fragment)) :
    ClosedTargets (o.sides V) N ↔ o.solutions V ⟨D, N.reduct Hom.left⟩ (N.reduct Hom.right) := by
  simp only [closedTargets_iff, Prod.forall, sides, solutions, ← Family.targets_iff]

abbrev All (M : @Model D w.frag) := ∀ v δ, Solution (o.bodies V v) M δ

variable {M : @Model D w.frag}

def model (all : o.All V M) : Model h.fragment := h.tables.symm fun v δ => (all v δ).eval

theorem solutions_iff (all : o.All V M) (Y : Model h.fragment) :
    o.solutions V ⟨D, M⟩ Y ↔ Y = o.model V all := by
  unfold solutions model
  rw [h.tables.eq_symm_apply, funext_iff]
  exact forall_congr' fun v => by rw [Family.tables_iff _ (all v), h.table_eq]

theorem unique_expansion (C : Development.Contract w.frag) (old : Interpretation w.frag) (ok : old ∈ C.admitted)
    (all : letI := old.types; o.All V old.terms) :
    ∃! N ∈ (C.extend Hom.left (Development.primitives (o.solutions V))).admitted, N.reduct Hom.left = old :=
  letI := old.types
  Development.primitives_unique C _ old ok
    ⟨o.model V all, (o.solutions_iff V all _).mpr rfl, fun Y hY => (o.solutions_iff V all Y).mp hY⟩

end Origin
end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized
