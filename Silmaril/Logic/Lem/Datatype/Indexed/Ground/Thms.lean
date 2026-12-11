module

public import Silmaril.Logic.Lem.Datatype.Indexed.Ground.Check
public import Silmaril.Logic.Lem.Datatype.Indexed.Ground.Fold
public import Silmaril.Logic.Lem.Datatype.Operators.Transport
import Silmaril.Proofs.Logic.Lem.Datatype.Indexed.Ground.Bijection

/-! # Exact semantics of a finite ground specialization -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Indexed.Ground
open Core
variable {H : Header} {G : Group H} {heads : H.Index → TypeCtor}
  {P : Plan heads} {L : Labels G heads} {F : Fields P L} {D J : TypeModel}
  (same : Agrees H.old J D) (ν : Sizes 0) (δ : TyEnv 0) (h : L.Realizes D) (r : F.group.Realizes J)
  (k : P.header.Index) (c : F.group.Tag k)

/-- Installing the specialized group does not replace the indexed one. -/
theorem Checked.retains (C : Checked P L) (source : L.Realizes D) : L.Realizes (C.regular.install D) :=
  source.congr (C.regular.agrees D) (fun i => C.regular.install_other D _ (fun k => C.separate k i))

theorem bijective : Function.Bijective (back same ν δ h r k) :=
  Proofs.bijective same ν δ h r k

/-- Equality and both quantifiers transport on the entire carrier at this site. -/
noncomputable def member : @Val _ J δ (P.header.self ν k) ≃ P.Source D k :=
  Equiv.ofBijective _ (bijective same ν δ h r k)

def branch (b : Σ t, @Curried.Args _ J _ δ (F.group.args ν k t)) :
    Σ t, @Curried.Args _ D _ (P.inst D k).2 (L.args (P.origin k) (P.point k).widths t) :=
  ⟨P.tags G k b.1, argsBack same ν δ h r k b.1 b.2⟩

variable (x : @Val _ J δ (P.header.self ν k))

theorem split :
    h.out (P.origin k) (P.inst D k) (back same ν δ h r k x) =
      branch same ν δ h r k (r.out ν δ k x) := by
  obtain ⟨t, ys, rfl⟩ := r.exhaustive ν δ k x
  erw [back_make, Labels.Realizes.out_make, Group.Realizes.out_make]; rfl

theorem test :
    h.test (P.origin k) (P.inst D k) (P.tags G k c) (back same ν δ h r k x) = r.test ν δ k c x := by
  obtain ⟨t, ys, rfl⟩ := r.exhaustive ν δ k x
  erw [back_make, Labels.Realizes.test_make, Group.Realizes.test_make]
  exact decide_eq_decide.mpr (P.tags G k).injective.eq_iff

theorem select (hit : r.test ν δ k c x = true) :
    h.select (P.origin k) (P.inst D k) (P.tags G k c) (back same ν δ h r k x) =
      argsBack same ν δ h r k c (r.select ν δ k c x) := by
  conv_lhs => erw [← r.make_select ν δ k c x hit, back_make, Labels.Realizes.select_make]

theorem branch_bijective : Function.Bijective (branch same ν δ h r k) := by
  let e := ((r.out ν δ k).symm.trans (member same ν δ h r k)).trans (h.out (P.origin k) (P.inst D k))
  have eq : ⇑e = branch same ν δ h r k := funext fun b => (split same ν δ h r k _).trans (by rw [Equiv.apply_symm_apply])
  rw [← eq]; exact e.bijective

/-- Use the indexed decomposition at the recorded instance, then undo the
tag and field translation. This defines all seven ground methods. -/
noncomputable def decomposition :
    @Val _ J δ (P.header.self ν k) ≃ Σ t, @Curried.Args _ J _ δ (F.group.args ν k t) :=
  ((member same ν δ h r k).trans (h.out (P.origin k) (P.inst D k))).trans
    (Equiv.ofBijective _ (branch_bijective same ν δ h r k)).symm

theorem decomposition_eq : decomposition same ν δ h r k = r.out ν δ k := by
  apply Equiv.ext; intro v
  exact (Equiv.ofBijective _ (branch_bijective same ν δ h r k)).symm_apply_eq.mpr (split same ν δ h r k v)

/-- On a miss use the regular Core field points. The two models need
not choose corresponding points at recursive types. -/
noncomputable def model : @Model J F.group.fragment
  | _, .op ns i t o, env => Method.fromOut env _ (F.group.args ns i) (decomposition same ns env h r i) t o

theorem model_eq : model same h r = r.model := by
  funext s z env
  cases z with | op ns i t o =>
    exact congrArg (fun b => Method.fromOut env _ (F.group.args ns i) b t o) (decomposition_eq same ns env h r i)

end Silmaril.Logic.Lem.Datatype.Indexed.Ground
