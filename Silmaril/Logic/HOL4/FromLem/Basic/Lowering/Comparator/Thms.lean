module

public import Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Comparator.Defs
public import Silmaril.Logic.HOL4.Definition.Parallel.Thms
import Silmaril.Proofs.Logic.HOL4.FromLem.Basic.Lowering.Comparator

public section

/-! # Semantic meaning of a comparison in a complete Standard history -/

namespace Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Comparator.Checked

open Lem

variable {ss : Elaboration.Sources} {d : Lem.Standard.Linked .hol ss}
  {n : Nat} {a : Core.Ty n} {key : Elaboration.Key} {name : QName} {neg : Bool}
  (u : Checked d a key name neg)

/-- Unfolding and comparison respect every model satisfying the definition
history. Interpreting the primitives is a separate step. -/
theorem definition_eq {T : Core.TypeModel} {M : @Core.Model T d.development.world.frag}
    {P : Development.InstallPolicy} {C : Development.Contract _}
    (adm : Core.Interpretation.mk T M ∈ (Development.follow P d.development.files.extension C).admitted)
    (δ : Core.TyEnv n) :
    M _ u.exported.symbol δ = (candidate a d.development.world u.eq neg u.dict).value M δ :=
  Proofs.Logic.HOL4.FromLem.Basic.Lowering.Comparator.definition_eq u adm δ

/-- The designated runtime supplies the quantifier and dictionary laws.
In particular, this applies to comparisons on arbitrary function spaces. -/
theorem law (δ : Core.TyEnv n) (x y : @Core.Val _ d.development.world.types δ a) :
    d.development.world.runtime _ u.exported.symbol δ x y = true ↔ if neg then x ≠ y else x = y :=
  Proofs.Logic.HOL4.FromLem.Basic.Lowering.Comparator.law u δ x y

/-- Comparing encoded inputs returns exactly the linked source result. -/
theorem via_apply (δ : Core.TyEnv n) {X : Type} (e : @Core.Val _ d.development.world.types δ a ≃ X)
    (x y : @Core.Val _ d.development.world.types δ a) :
    u.via δ e (e x) (e y) = d.development.world.runtime _ u.exported.symbol δ x y := by
  exact congrArg₂ (d.development.world.runtime _ u.exported.symbol δ) (e.symm_apply_apply x) (e.symm_apply_apply y)

section

variable {O : TypeOps} {S : Signature O}
variable (A : Ty O n) (fresh : FreshName S) (covers : ∀ i, i ∈ (cmpTy A).vars)
  (c : Checked d a key fresh.key neg) (K : KernelModel O) (σ : Fin n → Ty O 0)
  (δ : Core.TyEnv n) (e : @Core.Val _ d.development.world.types δ a ≃ Value K.families (A.subst σ))

/-- Even with different source and target carriers, satisfaction of the
defining equation is necessary and sufficient for evaluation to the
transported function. No agreement on unrelated primitives is assumed. -/
theorem kernel_via_iff (ν : @HOL.FreeEnv _ K.families.toHOL) :
    letI := K.families.toHOL
    letI := K.terms
    let f := atType A fresh neg covers
    (∃ v, HOL.Eval HOL.emptyBound ν HOL.emptyBoundEnv (f.ref (Γ := []) σ).lower.tm
      (f.scheme.type.subst σ).lower v ∧ HEq v (c.via δ e)) ↔
      (kernelRoom O).Sat (.mk K) (f.equation σ).lower :=
  Proofs.Logic.HOL4.FromLem.Basic.Lowering.Comparator.kernel_via_iff A fresh covers c K σ δ e ν

end

variable {O : TypeOps} {S : Signature O} (L : Library O) (fresh : FreshName S)
  (covers : ∀ i, i ∈ (ty L (scheme a).body).vars)

/-- Identification of the operand carrier suffices. No condition on the
interpretation of other constants in the parent theory is needed. -/
theorem meaning (M : Model S) (σ : Fin n → Ty O 0)
    (carrier : Value M.families ((ty L a).subst σ) = @Core.Val _ d.development.world.types (params M.families σ) a) :
    HEq ((declaration a L fresh neg covers).meaning M σ) (u.exported.apply (params M.families σ)) :=
  Proofs.Logic.HOL4.FromLem.Basic.Lowering.Comparator.meaning u L fresh covers M σ carrier

/-- The checked public name agrees with the entire kernel function iff
its definition equation holds at the specified substitution. -/
theorem kernel_iff (c : Checked d a key fresh.key neg) (K : KernelModel O) (σ : Fin n → Ty O 0)
    (carrier : Value K.families ((ty L a).subst σ) = @Core.Val _ d.development.world.types (params K.families σ) a)
    (ν : @HOL.FreeEnv _ K.families.toHOL) :
    letI := K.families.toHOL
    letI := K.terms
    let f := declaration a L fresh neg covers
    (∃ v, HOL.Eval HOL.emptyBound ν HOL.emptyBoundEnv (f.ref (Γ := []) σ).lower.tm
      (f.scheme.type.subst σ).lower v ∧ HEq v (c.exported.apply (params K.families σ))) ↔
      (kernelRoom O).Sat (.mk K) (f.equation σ).lower :=
  let f := declaration a L fresh neg covers
  f.eval_heq_iff (Γ := []) K σ (c.meaning L fresh covers ((K.restrict f.target).reduct f.inclusion) σ carrier)
    ν (@HOL.emptyBoundEnv _ K.families.toHOL)

variable (f : FreshName (Product.sig L)) (c : Checked d a key f.key neg)
  {p : Mapping.Plan} (routes : p.val = [⟨key, f.key, .generated⟩])

include c routes in
/-- All occurrences admitted by this plan are interpreted jointly. This
includes higher-order uses where product coordinates matter. -/
theorem required {H : Families O} (std : @FromLem.Standard O d.development.world.types L H)
    {m : Nat} (σ : Fin m → Ty O 0) (r : Core.Ref (fragment p d.development.world L (declaration a L f neg covers).target) m) :
    Required ((declaration a L f neg covers).expand (Product.model std)) σ r :=
  Proofs.Logic.HOL4.FromLem.Basic.Lowering.Comparator.required L covers f c routes std σ r

include c routes in
/-- One sorted kernel model supplies the premises of `ReadClaim.iff`
for *every* accepted claim at this signature and every wrapper instance. -/
theorem models (sep : L.Separated) :
    let D := declaration a L f neg covers
    ∃ K : KernelModel O, @FromLem.Standard O d.development.world.types L K.families ∧
      (∀ τ, (kernelRoom O).Sat (.mk K) (D.equation τ).lower) ∧
      (∀ A B, (kernelRoom O).Sat (.mk K) (Product.equations L A B).lower) ∧
      (∀ m (σ : Fin m → Ty O 0) (r : Core.Ref (fragment p d.development.world L D.target) m),
        Required (K.restrict D.target) σ r) :=
  Proofs.Logic.HOL4.FromLem.Basic.Lowering.Comparator.models L covers f c routes sep

end Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Comparator.Checked

namespace Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Comparator.Export

open Lem

variable {ss : Elaboration.Sources} {d : Lem.Standard.Linked .hol ss}
  {O : TypeOps} {L : Library O} {I : Type} (xs : I → Export d L)

/-- One model simultaneously interprets the imported product operations and
every checked export. A plan may use any subset of the generated routes.
Nonemptiness supplies the Basic primitive contract from one checked body. -/
theorem models [Nonempty I] (distinct : Function.Injective (fun i => (xs i).name.key))
    (sep : L.Separated) :
    ∃ K : KernelModel O, @FromLem.Standard O d.development.world.types L K.families ∧
      (∀ A B, (kernelRoom O).Sat (.mk K) (Product.equations L A B).lower) ∧
      (∀ i τ, (kernelRoom O).Sat (.mk K) ((xs i).decl.equation τ).lower) ∧
      (∀ (p : Mapping.Plan), (∀ r ∈ p.val, ∃ i, r = (xs i).route) →
        ∀ S m (σ : Fin m → Ty O 0) (r : Core.Ref (fragment p d.development.world L S) m),
          Required (K.restrict S) σ r) :=
  Proofs.Logic.HOL4.FromLem.Basic.Lowering.Comparator.joint_models xs distinct sep

end Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Comparator.Export
