module

public import Silmaril.Logic.Lem.Recursion.Unfold.Equations

/-! # Guarded unfoldr in a carrier table with other allocated datatypes -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Lists.Unfoldr
open Core Elaboration Structural Recursion

def key : Key := ["List_extra", "unfoldr"]
abbrev scheme : Scheme := ⟨2, Unfold.ty⟩
abbrev Family (D : TypeModel) :=
  (δ : TyEnv 2) → (Unfold.State δ → @Val 2 D δ Unfold.output) → Unfold.State δ → List (Unfold.Item δ)
abbrev Outside := (D : TypeModel) → Family D

variable {old : List TypeCtor} {D : TypeModel} (h : (Maybe.group old).Realizes D)

/-- Use the allocated Maybe group even when it is one of many groups.
At the checked imports this is definitionally Unfold.next. -/
def next (δ : TyEnv 2) (f : Unfold.State δ → @Val 2 D δ Unfold.output) (x : Unfold.State δ) :
    Option (Unfold.Item δ × Unfold.State δ) :=
  let α := Unfold.params D δ
  let e := congrArg (fun ν => @Val _ D α ((Maybe.header old).self ν 0))
    (Subsingleton.elim Fin.elim0 Structural.Source.sizes)
  ((Maybe.view h α).symm.trans (Equiv.cast e)).symm (f x)

def Law (u : Family D) :=
  ∀ δ f x ys, Unfold.Trace (next h δ f) x ys → u δ f x = ys

/-- An arbitrary carrier table without this layout has no trace law.
The caller also chooses the values outside the termination domain. -/
noncomputable def table (other : Outside) (prior : List TypeCtor) (T : TypeModel) : Family T := by
  classical
  exact if m : (Maybe.group prior).Realizes T then
    fun δ f => Unfold.complete (next m δ f) (other T δ f)
  else other T

/-- Allow link-only clients to transport the mathematical table as data. -/
abbrev Supply (other : Outside) := {v : (prior : List TypeCtor) → Outside // v = table other}

variable {other : Outside} (v : Supply other)

theorem supply_eq : v.val old D = fun δ f => Unfold.complete (next h δ f) (other D δ f) := by
  classical
  rw [v.property, table, dite_eq_left h]

theorem supply_law : Law h (v.val old D) := by
  intro δ f x ys t
  simp only [supply_eq h v, Unfold.complete, dite_eq_left ((Unfold.domain_iff _ _).mpr ⟨_, t⟩)]
  exact Unfold.Trace.unique _ (Unfold.collect_trace ..) t

def model (v : Supply other) (prior : List TypeCtor) (T : TypeModel) : @Model T (single scheme)
  | _, .fresh => v.val prior T

/-- Every old model with this Maybe layout admits the guarded extension. -/
theorem expansive {F : Fragment} (M : @Model D F) (outside : Outside) :
    letI := D
    ∃ N : Model (F.sum (single scheme)), N.reduct Hom.left = M ∧ Law h (N _ (.inr Single.fresh)) :=
  ⟨@Model.sum D _ _ M (model ⟨table outside, rfl⟩ old D), rfl, supply_law h ⟨table outside, rfl⟩⟩

/-- An arbitrary consequence about the old symbols is unchanged. -/
theorem conservative {F : Fragment} (P Q : @Model D F → Prop) :
    letI := D
    (∀ M, P M → Q M) ↔ ∀ N : Model (F.sum (single scheme)),
      Law h (N _ (.inr Single.fresh)) → P (N.reduct Hom.left) → Q (N.reduct Hom.left) := by
  refine ⟨fun g N _ => g _, fun g M => ?_⟩
  obtain ⟨N, rfl, law⟩ := expansive h M (fun _ _ _ _ => [])
  exact g N law

end Silmaril.Logic.Lem.Library.Lists.Unfoldr
