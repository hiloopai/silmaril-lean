module

public import Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Defs
public import Silmaril.Logic.HOL4.FromLem.Basic.Thms

@[expose] public section

/-! # Coherence and satisfaction for indexed HOL4 components -/

namespace Silmaril.Logic.HOL4.FromLem.Datatype.Indexed

open Lem
open Lem.Datatype (Group Header)
open Lem.Datatype.Indexed (Carrier Labels Results Label)
open Lem.Datatype.Indexed.Coordinates

variable {ss : Elaboration.Sources} (d : Lem.Standard.Linked .hol ss)
  {H : Header} {G : Group H} {heads : H.Index → Core.TypeCtor} {L : Labels G heads}
  (h : L.Realizes d.development.world.types) (V : Family.Supply)

/-- All width vectors and all pointed assignments, including phantom parameters. -/
theorem operations_eq : operations d h V = h.model := by
  let _ := d.development.world.types; funext s z δ; rw [operations, Family.read_eq]
  exact (eq_of_heq ((Core.Ref.mk s (link d h s z) Core.Ty.param).eval_term
    s.body.subst_id _ δ _)).trans (congrFun (congrFun (congrFun (imports d h).agrees s) z) δ)

variable {R : Results heads} (v : View L d.development.world.types R)
  (e : Maps L d.development.world.types R)

/-- An independent constructor decomposition determines every operation,
using Core's default on a missed tag. -/
theorem operations_iff :
    model v e = operations d h V ↔ Preserves h (ctor v) e := by
  rw [operations_eq, model_eq_iff]

/-- An exhaustive view suffices exactly when finite shapes generate
every value at every instance. -/
theorem representable_iff :
    (∃ e, model v e = operations d h V) ↔
      ∀ i q, Function.Surjective (fold (ctor v) i q) :=
  (exists_congr fun e => operations_iff d h V v e).trans (view_iff h v)

variable (i : H.Index) (q : Lem.Datatype.Indexed.Instance (heads i)) (c : G.Tag i)

theorem build_eq (xs) : build d h V i q c xs = h.make i q c xs := by
  unfold build; rw [operations_eq]; exact h.ctor_eq i q c xs

/-- Scrutinee-first elimination in any compatible view. -/
theorem cases_build (ok : Preserves h (ctor v) e) {Y : Type}
    (fs : ∀ a, Args L d.development.world.types R i q a → Y) (xs) :
    let x := e i q (build d h V i q c xs)
    cases v i q fs x = fs c (args L e i q c xs) := by
  rw [build_eq, ok]; exact cases_ctor i q c fs _

theorem induction (P : (j : H.Index) → (r : Lem.Datatype.Indexed.Instance (heads j)) →
    Carrier d.development.world.types (heads j) r → Prop)
    (step : ∀ j r a xs, (∀ k, Label.All r P (L.slot j a k) (h.ready j a k) (xs k)) →
      P j r (build d h V j r a xs)) (x : Carrier d.development.world.types (heads i) q) : P i q x := by
  simp only [build_eq] at step
  exact h.inductionOn P step i q x

theorem existsUnique (b : L.Branches d.development.world.types R) :
    ∃! f, Clauses d h V b f := by
  simp only [Clauses, build_eq]
  exact ⟨h.fold b, h.fold_eq b, h.fold_unique b⟩

/-- Every actual occurrence table agrees with the independent model,
even when several members and specializations occur in one component. -/
theorem component (ok : Preserves h (ctor v) e) {n} {l : Family.Layout n}
    (b : Family.Binding L.fragment l) (δ : Core.TyEnv n) :
    letI := d.development.world.types
    Family.model (l := l) (b.map (link d h)) d.development.world.runtime δ = Family.model b (model v e) δ := by
  let _ := d.development.world.types
  rw [Family.model_map, link, (imports d h).agrees, model_eq ok]

/-- Includes arbitrary HOL4 sentences, even outside the Lem translation. -/
theorem judgment_iff (ok : Preserves h (ctor v) e) (a : Family.family.Assertion L.fragment) :
    Family.family.holds (Development.runtime d.development.world) (Family.family.map (link d h) a) ↔
      Family.family.holds ⟨_, model v e⟩ a := by
  apply forall_congr'; intro δ
  exact iff_of_eq (congrArg (fun M => (room a.layout.sig).Sat (.mk M) a.sentence) (component d h v e ok a.binding δ))

theorem linked_iff (t : Core.Sentence L.fragment) :
    Family.family.holds (Development.runtime d.development.world) (Family.sentence V (t.map (link d h))) ↔
      t.holds ⟨_, operations d h V⟩ := by
  rw [Family.sentence_map, judgment_iff d h _ _ (canonical h), Family.sat_iff, model_eq (canonical h), operations_eq]

variable {k : Lem.Datatype.Indexed.Schema} (E : Exported d.development.world k)
  {j : k.header.Index} {a : k.group.Tag j} {x : String}
  (name : (k.group.body j).constructorName a = some x)
open Lem.Datatype.Adapter (anchor)

include name in
/-- A resolved ordinary source key agrees at its entire polymorphic scheme. -/
theorem ordinary (size : (k.heads j).numArity = 0)
    {z : d.development.world.frag.Const ⟨_, k.labels.ctorTy j a anchor⟩}
    (found : d.development.world.lookup (k.header.modulePath ++ [x]) = some ⟨_, z⟩) :
    letI := d.development.world.types
    d.development.world.runtime _ z = operations d E.layout V _ (.ctor j a anchor) := by
  rw [operations_eq]; exact E.atSymbol name size found

include name in
/-- The published numeric family is distinct from the anonymous slots. -/
theorem sized (size : (k.heads j).numArity ≠ 0) :
    letI := d.development.world.types
    ∃ f : Pattern.Includes d.development.world.runtime E.layout.model,
      d.development.world.familyAt (k.header.modulePath ++ [x]) = some ((k.labels.ctorFamily j a).map f.hom) ∧
      ∀ ν ok δ, HEq (d.development.world.runtime _ (((k.labels.ctorFamily j a).map f.hom).symbol ν ok) δ)
        (operations d E.layout V _ (.ctor j a ν) δ) := by
  rw [operations_eq]; exact E.atFamily name size

end Silmaril.Logic.HOL4.FromLem.Datatype.Indexed

namespace Silmaril.Logic.HOL4.FromLem.Datatype

open Lem

/-- A deep equality at a successful projection with arbitrary open
fields. It applies to both regular and indexed allocations. -/
theorem selection_equation {D : Core.TypeModel} {F : Core.Fragment} {M : @Core.Model D F}
    {n r : Nat} {Γ : Core.Ctx n r} (V : Family.Vocabulary n)
    (b : Lem.Datatype.Adapter.Focus D n) (f : Pattern.Includes M b.law.model)
    (xs : ∀ j, Core.Term F Γ (b.arg j)) (j : b.Slot) :
    Family.family.holds ⟨D, M⟩ (Basic.comparison V (b.get f (Core.Term.apps (b.intro f) xs) j) (xs j)) := by
  apply (Basic.comparison_iff ..).mpr; intro δ ρ
  erw [b.selection, Core.Term.eval_apps, b.introduction, b.project_build]

end Silmaril.Logic.HOL4.FromLem.Datatype
