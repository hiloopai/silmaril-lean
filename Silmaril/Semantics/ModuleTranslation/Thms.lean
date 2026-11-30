module

public import Silmaril.Semantics.ModuleTranslation.Defs
import Silmaril.Proofs.Semantics.ModuleTranslation.Basic

@[expose] public section

namespace Silmaril.Semantics.ModuleTranslation

open CategoryTheory

universe u v w x y z

namespace BodyFamily

variable {Sig : Type u} {B C D B' C' B'' C'' : BodyFamily.{u,v} Sig}

/-- Horizontal composition is monotone for the inclusion order on relations. -/
theorem comp_mono {r r' : B ⟶ C} {q q' : C ⟶ D} (hr : r ≤ r') (hq : q ≤ q') :
    r ≫ q ≤ r' ≫ q' := by
  intro s pair ⟨mid, left, right⟩
  exact ⟨mid, hr s left, hq s right⟩

@[simp] theorem graph_id : graph (fun _ (b : B _) => b) = 𝟙 B := rfl

theorem graph_comp (f : ∀ s, B s → C s) (g : ∀ s, C s → D s) :
    graph (fun s => g s ∘ f s) = graph f ≫ graph g :=
  funext fun s => Function.graph_comp (g s) (f s)

@[simp] theorem inl_desc (r : B ⟶ D) (q : C ⟶ D) : inl B C ≫ desc r q = r :=
  Proofs.inl_desc r q

@[simp] theorem inr_desc (r : B ⟶ D) (q : C ⟶ D) : inr B C ≫ desc r q = q :=
  Proofs.inr_desc r q

/-- Together with the two restriction equations, this is the binary coproduct
universal property of the fixed-signature category of body families. -/
theorem tagged_ext {r q : tagged B C ⟶ D}
    (left : inl B C ≫ r = inl B C ≫ q) (right : inr B C ≫ r = inr B C ≫ q) : r = q :=
  Proofs.tagged_ext left right

@[simp] theorem inl_taggedMap (r : B ⟶ B') (q : C ⟶ C') :
    inl B C ≫ taggedMap r q = r ≫ inl B' C' := inl_desc _ _

@[simp] theorem inr_taggedMap (r : B ⟶ B') (q : C ⟶ C') :
    inr B C ≫ taggedMap r q = q ≫ inr B' C' := inr_desc _ _

@[simp] theorem taggedMap_id : taggedMap (𝟙 B) (𝟙 C) = 𝟙 (tagged B C) := by
  apply tagged_ext <;> simp

theorem taggedMap_comp (r : B ⟶ B') (q : C ⟶ C') (r' : B' ⟶ B'') (q' : C' ⟶ C'') :
    taggedMap (r ≫ r') (q ≫ q') = taggedMap r q ≫ taggedMap r' q' :=
  Proofs.taggedMap_comp r q r' q'

theorem taggedMap_mono {r r' : B ⟶ B'} {q q' : C ⟶ C'} (hr : r ≤ r') (hq : q ≤ q') :
    taggedMap r q ≤ taggedMap r' q' := Proofs.taggedMap_mono hr hq

theorem taggedMap_graph (f : ∀ s, B s → B' s) (g : ∀ s, C s → C' s) :
    taggedMap (graph f) (graph g) = graph (fun s => Sum.map (f s) (g s)) :=
  Proofs.taggedMap_graph f g

theorem Respects.tagged {A A' E E' : BodyFamily.{u,v} Sig}
    {r : A ⟶ B} {q : E ⟶ C} {r' : A' ⟶ B'} {q' : E' ⟶ C'}
    {f : ∀ s, A s → A' s} {g : ∀ s, E s → E' s}
    {h : ∀ s, B s → B' s} {k : ∀ s, C s → C' s}
    (left : Respects r r' f h) (right : Respects q q' g k) :
    Respects (taggedMap r q) (taggedMap r' q')
      (fun s => Sum.map (f s) (g s)) (fun s => Sum.map (h s) (k s)) := by
  unfold Respects
  rw [← taggedMap_graph h k, ← taggedMap_graph f g, ← taggedMap_comp, ← taggedMap_comp]
  exact taggedMap_mono left right

@[simp] theorem reindex_id : reindex (id : Sig → Sig) = Functor.id _ := rfl

theorem reindex_comp {Sig' : Type w} {Sig'' : Type x} (f : Sig → Sig') (g : Sig' → Sig'') :
    reindex (g ∘ f) = reindex g ⋙ reindex f := rfl

theorem reindex_mono {Sig' : Type w} (f : Sig → Sig') {A A' : BodyFamily.{w,v} Sig'}
    {r q : A ⟶ A'} (h : r ≤ q) : (reindex f).map r ≤ (reindex f).map q :=
  fun s => h (f s)

theorem reindex_taggedMap {Sig' : Type w} (f : Sig → Sig') {A A' E E' : BodyFamily.{w,v} Sig'}
    (r : A ⟶ A') (q : E ⟶ E') :
    (reindex f).map (taggedMap r q) = taggedMap ((reindex f).map r) ((reindex f).map q) := rfl

end BodyFamily

variable {Ty : Type x} {Sig : Type u} {ABI Contract : Type w}
  {I J : Interface Ty Sig ABI Contract} {B C D : BodyFamily.{u,v} Sig}

theorem Interface.findDef?_symbol {name : String} {f : I.Def} (found : I.findDef? name = some f) :
    I.definitions[f].symbol = name :=
  beq_iff_eq.mp (List.findFinIdx?_eq_some_iff.mp found).1

@[simp] theorem Module.rel_id : Module.rel (𝟙 B) I = SetRel.id := Proofs.module_rel_id

theorem Module.rel_comp (r : B ⟶ C) (q : C ⟶ D) :
    Module.rel (r ≫ q) I = (Module.rel r I).comp (Module.rel q I) := Proofs.module_rel_comp r q

theorem Module.rel_mono {r q : B ⟶ C} (h : r ≤ q) : Module.rel r I ≤ Module.rel q I :=
  fun _ related f => h (I.signature f) (related f)

theorem LinkSpec.rel_mono {W A B C : Type*} {p q : LinkSpec W A B C} (h : p ≤ q) :
    p.rel ≤ q.rel := fun _ ⟨w, admitted⟩ => ⟨w, h w admitted⟩

theorem LinkSpec.rel_le_iff {W A B C : Type*} {p : LinkSpec W A B C}
    {ceiling : SetRel (A × B) C} : p.rel ≤ ceiling ↔ ∀ w, p w ≤ ceiling :=
  ⟨fun h w _ seen => h ⟨w, seen⟩, fun h _ ⟨w, seen⟩ => h w seen⟩

open Operational

variable {S : Type y} {T : Type z} {Obs : Type*}
  {src : HasOpSem (Module I B) S Obs} {dst : HasOpSem (Module J C) T Obs}
  {a : Alignment I J} {r : B ⟶ C} {source : Module I B} {target : Module J C}
  {g : Graph.RelGraph I.Node} {root : I.Def} {seen : Set I.Node}

/-- For every related state at a checked row, every source step has a matching
finite target path. The resulting states still satisfy the guarded relation. -/
theorem Execution.sim (run : Execution a r source target src dst g root)
    (cert : a.Checked r source target g root seen) :
    OpSim src.semantics dst.semantics (fun s t => run.related s t ∧ run.active s ∈ seen) :=
  Proofs.execution_sim cert run

/-- Each finite source observation at an admitted entry has a target observation. -/
theorem Execution.may (run : Execution a r source target src dst g root)
    (cert : a.Checked r source target g root seen) {o : Outcome Obs} :
    src.May source o → dst.May target o := Proofs.execution_may cert run

theorem Execution.ubReachable (run : Execution a r source target src dst g root)
    (cert : a.Checked r source target g root seen) :
    src.UBReachable source → dst.UBReachable target := Proofs.execution_ubReachable cert run

end Silmaril.Semantics.ModuleTranslation
