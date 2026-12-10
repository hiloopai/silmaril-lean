module

public import Silmaril.Logic.HOL4.FromLem.Basic.Thms
public import Silmaril.Logic.Lem.Library.Basic.Thms
import Silmaril.Proofs.Logic.HOL4.FromLem.Basic.Library

@[expose] public section

/-! # Native realization of Basic_classes comparisons -/

namespace Silmaril.Logic.HOL4.FromLem.Basic

open Lem
open Lem.Library.Basic (Op)
open Lem.Elaboration (Frame)

variable {w : Frame} {n d : Nat} {Γ : Core.Ctx n d} {a : Core.Ty n}

private theorem law {o : Op} (h : o.Realized w) {c : w.frag.Const o.scheme}
    (found : w.lookup o.key = some ⟨o.scheme, c⟩) (δ : Core.TyEnv o.scheme.arity) :
    o.Law δ (w.runtime o.scheme c δ) := by
  obtain ⟨v, hv, law⟩ := h
  cases eq_of_heq (Sigma.mk.inj (Option.some.inj (hv.symm.trans found))).2
  exact law δ

/-- The original polymorphic reference at one use, with no name allocated in HOL4. -/
def structural (c : w.frag.Const Op.structural.scheme) (a : Core.Ty n) :
    Core.Term w.frag Γ (.arr a (.arr a .bool)) :=
  .global ⟨Op.structural.scheme, c, fun _ => a⟩

variable {c : w.frag.Const Op.structural.scheme}
  (ok : Op.structural.Realized w) (found : w.lookup Op.structural.key = some ⟨_, c⟩)

include ok found in
theorem structural_true (δ : Core.TyEnv n) (ρ : @Core.Env _ _ w.types δ Γ)
    (x y : @Core.Val _ w.types δ a) :
    letI := w.types
    (structural (w := w) c a).eval w.runtime δ ρ x y = true ↔ x = y :=
  law ok found (fun _ => @Core.Ty.denote _ w.types δ a) x y

include ok found in
theorem structural_family (W : Family.Supply) (V : Family.Vocabulary n) (x y : Core.Term w.frag Γ a) :
    letI := w.types
    Family.family.holds ⟨w.types, w.runtime⟩
      (Family.sentence W (((structural (w := w) c a).app x).app y).close) ↔
      Family.family.holds ⟨w.types, w.runtime⟩ (comparison V x y) :=
  replace_iff V x y w.runtime W _ (structural_true ok found)

variable {O : TypeOps} {L : Library O} {S : Signature O}

include ok found in
theorem structural_kernel (K : KernelModel O) (std : @Standard O w.types L K.families)
    (σ : Fin n → Ty O 0) (a : Core.Ty n)
    (ν : @HOL.FreeEnv _ K.families.toHOL) {Δ : List (Ty O 0)} (η : Env K.families Δ) :
    letI := w.types
    letI := K.families.toHOL
    letI := K.terms
    HEq ((eqT (S := S) ((ty L a).subst σ)).lower.typing.value ν η)
      ((structural (w := w) c a).value w.runtime (params K.families σ)) :=
  (kernel_iff K std σ a ν η _).2 (structural_true ok found _ _)

/-- Specialize any checked public spelling directly at a HOL4 carrier.
No interpretation of other imported types or operations is required. -/
theorem exported_kernel {r D fs path} {b : Elaboration.DevelopmentWith r D fs}
    (ref : Shallow.Value b path Op.structural.scheme) (key : ref.key = Op.structural.key)
    (realized : Op.structural.Realized b.world.frame) (K : KernelModel O) (A : Ty O 0)
    (ν : @HOL.FreeEnv _ K.families.toHOL) {Δ : List (Ty O 0)} (η : Env K.families Δ) :
    letI := K.families.toHOL
    letI := K.terms
    HEq ((eqT (S := S) A).lower.typing.value ν η) (ref.apply (fun _ => pointed K.families A)) := by
  rw [Term.value_lower]
  exact (eqT_heq_iff (K.restrict S) A η (pointed_carrier K.families A).symm _).2
    (realized.shallow ref key (fun _ => pointed K.families A))

/-- This is an explicit HOL4 implementation, without a source target_rep.
It agrees as a whole higher-order function, even for non-equality comparators. -/
theorem pairBy_agrees {T : Core.TypeModel} {H : Families O}
    (std : Standard L H) (σ : Fin n → Ty O 0) (a b : Core.Ty n) :
    HEq ((Product.byT L ((ty L a).subst σ) ((ty L b).subst σ)).closed (Product.model std))
      (Lem.Library.Basic.pairBy.value (@Core.Data.model T)
        (fun i => (Core.args₂ a b i).denote (params H σ))) :=
  Proofs.Logic.HOL4.FromLem.Basic.by_agrees std σ a b _ (Lem.Library.Basic.pairBy_law _)

/-- Compare two pairs built with the linked Core constructor. -/
def pairs {b : Core.Ty n} (w : Frame) (c : w.frag.Const Op.structural.scheme)
    (x y : Core.Term w.frag Γ a) (v z : Core.Term w.frag Γ b) : Core.Term w.frag Γ .bool :=
  let mk := (Core.Data.pair a b).map w.data
  ((structural (w := w) c (.prod a b)).app ((mk.app x).app v)).app ((mk.app y).app z)

include ok found in
theorem pairs_true {b : Core.Ty n} (data : @Core.Model.reduct w.types _ _ w.data w.runtime = @Core.Data.model w.types)
    (x y : Core.Term w.frag Γ a) (v z : Core.Term w.frag Γ b) (δ : Core.TyEnv n) (ρ : @Core.Env _ _ w.types δ Γ) :
    letI := w.types
    (pairs w c x y v z).eval w.runtime δ ρ = true ↔
      x.eval w.runtime δ ρ = y.eval w.runtime δ ρ ∧ v.eval w.runtime δ ρ = z.eval w.runtime δ ρ := by
  let _ := w.types
  erw [pairs, Core.Term.eval, Core.Term.eval, structural_true ok found]
  simp only [Core.Term.eval, Core.Term.eval_map, data, Core.Data.eval_pair]; exact Prod.ext_iff

private theorem equal_iff {X Y : Type} {x y : X} {u v : Y} (hx : HEq x u) (hy : HEq y v) :
    x = y ↔ u = v :=
  ⟨fun h => eq_of_heq (hx.symm.trans ((heq_of_eq h).trans hy)),
    fun h => eq_of_heq (hx.trans ((heq_of_eq h).trans hy.symm))⟩

include ok found in
/-- Transfer directly to native constructor applications, without generated
slots for either the pair constructor or equality. -/
theorem pairs_kernel {b : Core.Ty n}
    (data : @Core.Model.reduct w.types _ _ w.data w.runtime = @Core.Data.model w.types)
    (x y : Core.Term w.frag Γ a) (v z : Core.Term w.frag Γ b)
    (δ : Core.TyEnv n) (ρ : @Core.Env _ _ w.types δ Γ)
    {A B : Ty O 0} {Δ : List (Ty O 0)}
    (K : KernelModel O) (h : Product.Laws (K.restrict (Product.sig L)) A B)
    (X Y : Term (Product.sig L) Δ A) (V Z : Term (Product.sig L) Δ B)
    (ν : @HOL.FreeEnv _ K.families.toHOL) (η : Env K.families Δ) :
    letI := w.types
    HEq (X.denote (K.restrict _) η) (x.eval w.runtime δ ρ) →
    HEq (Y.denote (K.restrict _) η) (y.eval w.runtime δ ρ) →
    HEq (V.denote (K.restrict _) η) (v.eval w.runtime δ ρ) →
    HEq (Z.denote (K.restrict _) η) (z.eval w.runtime δ ρ) →
    letI := K.families.toHOL
    letI := K.terms
    let mk := Product.mkT L A B
    HOL.Eval (context Δ) ν η (((mk.app X).app V).eq ((mk.app Y).app Z)).lower.tm .boolTy true ↔
      (pairs w c x y v z).eval w.runtime δ ρ = true :=
  fun hx hy hv hz => (Product.kernel_pair_iff K h X Y V Z ν η).trans
    ((and_congr (equal_iff hx hy) (equal_iff hv hz)).trans (pairs_true ok found data x y v z δ ρ).symm)

end Silmaril.Logic.HOL4.FromLem.Basic
