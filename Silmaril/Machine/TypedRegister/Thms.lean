module

public import Silmaril.Machine.TypedRegister.Defs

/-!
# Typed maps, projection and single-cell writes

Projection is contravariant and works even when names are merged. For independent
updates to the mapped cells we use injectivity on names.
-/

public section

namespace Silmaril.Machine.TypedRegister

variable {I J K L A B C D : Type*}
variable {Γ : Context I A} {Δ : Context J B} {Θ : Context K C} {Ξ : Context L D}

theorem Context.descriptor_unique (d : Descriptor I A) (h : d.code = Γ.code d.name) :
    d = Γ.descriptor d.name := congrArg (Descriptor.mk d.name) h

namespace Map

variable (f : Map Γ Δ) (g : Map Δ Θ)

@[simp] theorem descriptor_apply (i : I) :
    f.descriptor (Γ.descriptor i) = Δ.descriptor (f.idMap i) := by
  simp [descriptor, Context.descriptor, f.typed]

@[simp] theorem id_comp : (Map.id Γ).comp f = f := rfl

@[simp] theorem comp_id : f.comp (Map.id Δ) = f := rfl

theorem comp_assoc (k : Map Θ Ξ) : (f.comp g).comp k = f.comp (g.comp k) := rfl

theorem id_embedding : (Map.id Γ).IsEmbedding := fun _ _ h => h

theorem comp_embedding (hf : f.IsEmbedding) (hg : g.IsEmbedding) :
    (f.comp g).IsEmbedding := fun _ _ e => hf (hg e)

@[simp] theorem project_id {V : A → Type*} (s : Γ.State V) :
    (Map.id Γ).project s = s := rfl

theorem project_comp {V : C → Type*} (s : Θ.State V) :
    (f.comp g).project s = f.project (g.project s) := by
  funext i
  simp [project, comp]

variable [DecidableEq J] {V : B → Type*}

/-- A target write outside the image is invisible to the projected state. -/
theorem project_update_outside (s : Δ.State V) (j : J) (x : V (Δ.code j))
    (h : ∀ i, f.idMap i ≠ j) :
    f.project (Function.update s j x) = f.project s := by
  funext i
  simp [project, Function.update_of_ne (h i)]

/-- With distinct image cells, writing one of them projects to a single source write. -/
theorem project_update [DecidableEq I] (hf : f.IsEmbedding)
    (s : Δ.State V) (i : I) (x : V (Δ.code (f.idMap i))) :
    f.project (Function.update s (f.idMap i) x) =
      Function.update (f.project s) i (cast (congrArg V (f.typed i)) x) := by
  funext k; by_cases h : k = i
  · subst k; simp [project]
  · simp [project, h, show f.idMap k ≠ f.idMap i from fun e => h (hf e)]

end Map

namespace Context

variable (Γ : Context I A) {P Q R : I → Prop}

theorem inclusion_embedding (P : I → Prop) : (Γ.inclusion P).IsEmbedding :=
  Subtype.val_injective

theorem widen_embedding (h : ∀ i, P i → Q i) : (Γ.widen h).IsEmbedding :=
  fun _ _ e => Subtype.ext (congrArg (fun i : {i // Q i} => i.val) e)

@[simp] theorem widen_id : Γ.widen (fun _ (p : P _) => p) = Map.id (Γ.select P) := rfl

theorem widen_comp (h : ∀ i, P i → Q i) (k : ∀ i, Q i → R i) :
    (Γ.widen h).comp (Γ.widen k) = Γ.widen (fun i p => k i (h i p)) := rfl

@[simp] theorem widen_inclusion (h : ∀ i, P i → Q i) :
    (Γ.widen h).comp (Γ.inclusion Q) = Γ.inclusion P := rfl

theorem project_inclusion [DecidablePred P] {V : A → Type*} (s : Γ.State V) :
    (Γ.inclusion P).project s = (RegisterFrame.subset (fun i => V (Γ.code i)) P).get s := rfl

end Context

variable [DecidableEq I] {m n : Finmap (fun _ : I => A)} (f : RegisterLayout.Rename m n)

theorem ofRename_embedding : (ofRename f).IsEmbedding := f.injective

theorem project_ofRename {V : A → Type*} (s : RegisterSubset V n) :
    (ofRename f).project s = (RegisterLayout.frame V f).get s := rfl

end Silmaril.Machine.TypedRegister
