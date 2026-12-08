module

public import Silmaril.Formats.Parser.Relation.Defs

public section

namespace Silmaril.Proofs.Formats.Parser.Relation

open Silmaril.Formats.Parser
open Silmaril.Formats.Parser.ParseAST

universe u u' u'' u''' v v' v''

variable {S : Type u} {S' : Type u'} {S'' : Type u''} {S''' : Type u'''}
  {A : Type v} {B : Type v'} {C : Type v''}

theorem sSup_apply (𝒮 : Set (ParseAST S A)) (s : S) (a : A) :
    sSup 𝒮 s a ↔ ∃ R ∈ 𝒮, R s a := by
  simp only [_root_.sSup_apply, iSup_apply, iSup_Prop_eq, Subtype.exists, exists_prop]

theorem sInf_apply (𝒮 : Set (ParseAST S A)) (s : S) (a : A) :
    sInf 𝒮 s a ↔ ∀ R ∈ 𝒮, R s a := by
  simp only [_root_.sInf_apply, iInf_apply, iInf_Prop_eq, Subtype.forall]

theorem iSup_apply {ι : Sort*} (R : ι → ParseAST S A) (s : S) (a : A) :
    (⨆ i, R i) s a ↔ ∃ i, R i s a := by
  simp only [_root_.iSup_apply, iSup_Prop_eq]

theorem iInf_apply {ι : Sort*} (R : ι → ParseAST S A) (s : S) (a : A) :
    (⨅ i, R i) s a ↔ ∀ i, R i s a := by
  simp only [_root_.iInf_apply, iInf_Prop_eq]

theorem comp_ident (P : ParseAST S' S) : comp P ident = P := by
  funext x z
  exact propext ⟨fun ⟨_, h, e⟩ => e ▸ h, fun h => ⟨z, h, rfl⟩⟩

theorem ident_comp (P : ParseAST S' S) : comp ident P = P := by
  funext x z
  exact propext ⟨fun ⟨_, e, h⟩ => e ▸ h, fun h => ⟨x, rfl, h⟩⟩

theorem comp_assoc (P : ParseAST S''' S'') (Q : ParseAST S'' S') (T : ParseAST S' S) :
    comp (comp P Q) T = comp P (comp Q T) := by
  funext w z
  exact propext ⟨fun ⟨y, ⟨x, hp, hq⟩, ht⟩ => ⟨x, hp, y, hq, ht⟩,
    fun ⟨x, hp, y, hq, ht⟩ => ⟨y, ⟨x, hp, hq⟩, ht⟩⟩

theorem graph_comp_graph (f : S'' → S') (g : S' → S) :
    comp (graph f) (graph g) = graph (g ∘ f) := by
  funext x z
  exact propext ⟨fun ⟨_, (hf : f x = _), hg⟩ => by subst hf; exact hg,
    fun h => ⟨f x, rfl, h⟩⟩

theorem map_id (R : ParseAST S A) : map id R = R := by
  funext s a
  exact propext ⟨fun ⟨_, h, (e : _ = a)⟩ => by subst e; exact h, fun h => ⟨a, h, rfl⟩⟩

theorem map_comp (f : A → B) (g : B → C) (R : ParseAST S A) :
    map (g ∘ f) R = map g (map f R) := by
  funext s c
  exact propext ⟨fun ⟨a, h, e⟩ => ⟨f a, ⟨a, h, rfl⟩, e⟩,
    fun ⟨_, ⟨a, h, e₁⟩, e₂⟩ => ⟨a, h, by rw [Function.comp_apply, e₁, e₂]⟩⟩

theorem forallMap_id (R : ParseAST S A) : forallMap id R = R := by
  funext s a
  exact propext ⟨fun h => h a rfl, fun h _ (e : _ = a) => by subst e; exact h⟩

theorem forallMap_comp (f : A → B) (g : B → C) (R : ParseAST S A) :
    forallMap (g ∘ f) R = forallMap g (forallMap f R) := by
  funext s c
  exact propext ⟨fun h b eb a ea => h a (by rw [Function.comp_apply, ea, eb]),
    fun h a ea => h (f a) ea a rfl⟩

theorem gc_map_comap (f : A → B) :
    GaloisConnection (map (S := S) f) (comap f) := by
  intro R T
  exact ⟨fun h s a hr => h s (f a) ⟨a, hr, rfl⟩, fun h s _ ⟨a, hr, e⟩ => e ▸ h s a hr⟩

theorem gc_comap_forallMap (f : A → B) :
    GaloisConnection (comap (S := S) f) (forallMap f) := by
  intro T R
  exact ⟨fun h s _ ht a e => h s a (by rw [comap, e]; exact ht),
    fun h s a ht => h s (f a) ht a rfl⟩

theorem exact_iff (R : ParseAST S A) (T : ParseAST S B) (f : A → B) :
    Exact R T f ↔ T = map f R := by
  constructor
  · intro h
    funext s b
    exact propext (h s b)
  · rintro rfl s b
    exact Iff.rfl

theorem pull_ident (R : ParseAST S A) : pull ident R = R :=
  ident_comp R

theorem pull_comp (P : ParseAST S'' S') (Q : ParseAST S' S) (R : ParseAST S A) :
    pull (comp P Q) R = pull P (pull Q R) :=
  comp_assoc P Q R

theorem pull_graph (g : S' → S) (R : ParseAST S A) : pull (graph g) R = precomp g R := by
  funext s' a
  exact propext ⟨fun ⟨_, (e : g s' = _), h⟩ => by subst e; exact h,
    fun h => ⟨g s', rfl, h⟩⟩

theorem gc_pull_pullForall (P : ParseAST S' S) :
    GaloisConnection (pull (A := A) P) (pullForall P) := by
  intro R R'
  exact ⟨fun h s a hr s' hp => h s' a ⟨s, hp, hr⟩,
    fun h s' a ⟨s, hp, hr⟩ => h s a hr s' hp⟩

theorem pull_inf_le (P : ParseAST S' S) (R T : ParseAST S A) :
    pull P (R ⊓ T) ≤ pull P R ⊓ pull P T :=
  fun _ _ ⟨s, hp, hr, ht⟩ => ⟨⟨s, hp, hr⟩, ⟨s, hp, ht⟩⟩

theorem pull_top (P : ParseAST S' S) : pull P (⊤ : ParseAST S A) = fun s' _ => accepts P s' := by
  funext s' a
  exact propext ⟨fun ⟨s, hp, _⟩ => ⟨s, hp⟩, fun ⟨s, hp⟩ => ⟨s, hp, trivial⟩⟩

theorem pull_top_eq_top_iff [Nonempty A] (P : ParseAST S' S) :
    pull P (⊤ : ParseAST S A) = ⊤ ↔ Total P := by
  rw [pull_top]
  constructor
  · intro h s'
    obtain ⟨a⟩ := ‹Nonempty A›
    have : accepts P s' = True := congrFun (congrFun h s') a
    exact this ▸ trivial
  · intro h
    funext s' _
    exact propext ⟨fun _ => trivial, fun _ => h s'⟩

theorem pull_inf_of_functional {P : ParseAST S' S} (hP : Functional P) (R T : ParseAST S A) :
    pull P (R ⊓ T) = pull P R ⊓ pull P T := by
  apply le_antisymm (pull_inf_le P R T)
  rintro s' a ⟨⟨s, hp, hr⟩, ⟨t, hq, ht⟩⟩
  exact ⟨s, hp, hr, (hP hp hq).symm ▸ ht⟩

theorem pull_iInf_of_functional {ι : Sort*} [Nonempty ι] {P : ParseAST S' S}
    (hP : Functional P) (R : ι → ParseAST S A) :
    pull P (⨅ i, R i) = ⨅ i, pull P (R i) := by
  funext s' a
  apply propext
  rw [iInf_apply]
  constructor
  · rintro ⟨s, hp, hr⟩ i
    exact ⟨s, hp, (iInf_apply R s a).mp hr i⟩
  · intro h
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    obtain ⟨s, hp, _⟩ := h i₀
    refine ⟨s, hp, (iInf_apply R s a).mpr fun i => ?_⟩
    obtain ⟨t, hq, ht⟩ := h i
    exact (hP hp hq).symm ▸ ht

theorem pull_inf_counterexample :
    ∃ (P : ParseAST Unit Bool) (R T : ParseAST Bool Unit),
      pull P (R ⊓ T) ≠ pull P R ⊓ pull P T := by
  refine ⟨⊤, fun b _ => b = true, fun b _ => b = false, fun h => ?_⟩
  have hr : (pull (⊤ : ParseAST Unit Bool) (fun b _ => b = true) ⊓
      pull ⊤ (fun b _ => b = false)) () () :=
    ⟨⟨true, trivial, rfl⟩, ⟨false, trivial, rfl⟩⟩
  rw [← h] at hr
  obtain ⟨b, _, h₁, h₂⟩ := hr
  exact Bool.noConfusion (h₁.symm.trans h₂)

theorem ofPartial_functional (d : S → Option A) : Functional (ofPartial d) :=
  fun _ _ _ h h' => Option.some.inj (h.symm.trans h')

theorem graph_functional (g : S → A) : Functional (graph g) :=
  fun _ _ _ h h' => h.symm.trans h'

theorem map_pull (f : A → B) (P : ParseAST S' S) (R : ParseAST S A) :
    map f (pull P R) = pull P (map f R) := by
  funext s' b
  exact propext ⟨fun ⟨a, ⟨s, hp, hr⟩, e⟩ => ⟨s, hp, a, hr, e⟩,
    fun ⟨s, hp, a, hr, e⟩ => ⟨a, ⟨s, hp, hr⟩, e⟩⟩

theorem square_iff_map_le (σ : S → S') (f : A → B) (R : ParseAST S A) (T : ParseAST S' B) :
    (∀ ⦃s a⦄, R s a → T (σ s) (f a)) ↔ map f R ≤ pull (graph σ) T := by
  rw [pull_graph]
  exact ⟨fun h s _ ⟨a, hr, e⟩ => e ▸ h hr, fun h s a hr => h s (f a) ⟨a, hr, rfl⟩⟩

theorem precomp_sInf (g : S' → S) (𝒮 : Set (ParseAST S A)) :
    precomp g (sInf 𝒮) = sInf (precomp g '' 𝒮) := by
  funext s' a
  apply propext
  change sInf 𝒮 (g s') a ↔ sInf (precomp g '' 𝒮) s' a
  rw [sInf_apply, sInf_apply]
  exact ⟨fun h _ ⟨R, hR, e⟩ => e ▸ h R hR, fun h R hR => h (precomp g R) ⟨R, hR, rfl⟩⟩

theorem precomp_sSup (g : S' → S) (𝒮 : Set (ParseAST S A)) :
    precomp g (sSup 𝒮) = sSup (precomp g '' 𝒮) := by
  funext s' a
  apply propext
  change sSup 𝒮 (g s') a ↔ sSup (precomp g '' 𝒮) s' a
  rw [sSup_apply, sSup_apply]
  exact ⟨fun ⟨R, hR, h⟩ => ⟨precomp g R, ⟨R, hR, rfl⟩, h⟩,
    fun ⟨_, ⟨R, hR, e⟩, h⟩ => ⟨R, hR, by subst e; exact h⟩⟩

end Silmaril.Proofs.Formats.Parser.Relation
