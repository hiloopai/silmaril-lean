module

public import Silmaril.Formats.Parser.Per.Defs
import Silmaril.Formats.Parser.Erasure.Thms

public section

namespace Silmaril.Proofs.Formats.Parser.Per

open Silmaril.Formats.Parser
open Silmaril.Formats.Parser.ParseAST

universe u u' v v'

variable {S : Type u} {S' : Type u'} {A : Type v} {B : Type v'}

theorem sharesAST_refl_iff {R : ParseAST S A} {s : S} : SharesAST R s s ↔ s ∈ domain R :=
  ⟨fun ⟨a, h, _⟩ => ⟨a, h⟩, fun ⟨a, h⟩ => ⟨a, h, h⟩⟩

theorem mem_domain_of_per {R : ParseAST S A} {s t : S} (h : per R s t) :
    s ∈ domain R ∧ t ∈ domain R := by
  induction h with
  | single h => obtain ⟨a, hs, ht⟩ := h; exact ⟨⟨a, hs⟩, ⟨a, ht⟩⟩
  | tail _ h ih => obtain ⟨a, _, ht⟩ := h; exact ⟨ih.1, ⟨a, ht⟩⟩

theorem per_refl_iff {R : ParseAST S A} {s : S} : per R s s ↔ s ∈ domain R :=
  ⟨fun h => (mem_domain_of_per h).1, fun h => .single (sharesAST_refl_iff.2 h)⟩

theorem per_induction {R : ParseAST S A} {motive : S → S → Prop}
    (base : ∀ s t, SharesAST R s t → motive s t)
    (trans : ∀ s t r, per R s t → per R t r → motive s t → motive t r → motive s r)
    {s t : S} (h : per R s t) : motive s t := by
  induction h using Relation.TransGen.trans_induction_on with
  | single h => exact base _ _ h
  | trans h h' ih ih' => exact trans _ _ _ h h' ih ih'

theorem per_iff_eqvGen {R : ParseAST S A} (x y : TaggedCar R) :
    per R x.1 y.1 ↔ Relation.EqvGen (fun x y : TaggedCar R => SharesAST R x.1 y.1) x y := by
  constructor
  · intro h
    have key : ∀ {s t : S}, per R s t → ∀ (hs : s ∈ domain R) (ht : t ∈ domain R),
        Relation.EqvGen (fun x y : TaggedCar R => SharesAST R x.1 y.1)
          (Subtype.mk s hs : TaggedCar R) (Subtype.mk t ht : TaggedCar R) := by
      intro s t h
      induction h with
      | single h => intro _ _; exact .rel _ _ h
      | @tail b c hb h ih =>
        intro hs hc
        exact .trans _ (Subtype.mk b (mem_domain_of_per hb).2 : TaggedCar R) _ (ih hs _) (.rel _ _ h)
    exact key h x.2 y.2
  · intro h
    induction h with
    | rel _ _ h => exact .single h
    | refl x => exact per_refl_iff.2 x.2
    | symm _ _ _ ih => exact Std.Symm.symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact IsTrans.trans _ _ _ ih ih'

theorem sharesAST_trans_of_functional {R : ParseAST S A} (hR : Functional R) {s t r : S}
    (h : SharesAST R s t) (h' : SharesAST R t r) : SharesAST R s r := by
  obtain ⟨a, hs, ht⟩ := h
  obtain ⟨b, ht', hr⟩ := h'
  exact ⟨a, hs, hR ht ht' ▸ hr⟩

theorem per_eq_sharesAST_of_functional {R : ParseAST S A} (hR : Functional R) :
    per R = SharesAST R :=
  haveI : IsTrans S (SharesAST R) := ⟨fun _ _ _ => sharesAST_trans_of_functional hR⟩
  Relation.transGen_eq_self

theorem per_map_of_square {R : ParseAST S A} {T : ParseAST S' B} {σ : S → S'} {f : A → B}
    (h : ∀ ⦃s a⦄, R s a → T (σ s) (f a)) {s t : S} (hst : per R s t) :
    per T (σ s) (σ t) :=
  Relation.TransGen.lift σ (fun _ _ ⟨a, hs, ht⟩ => ⟨f a, h hs, h ht⟩) _ _ hst

/-- Three inputs `0`, `1`, `2`: `0` parses to `false`, `1` to both, `2` to `true`. -/
def overlap : ParseAST (Fin 3) Bool := fun n b => (n = 0 ∧ b = false) ∨ n = 1 ∨ (n = 2 ∧ b = true)

theorem sharesAST_not_transitive :
    ∃ R : ParseAST (Fin 3) Bool, SharesAST R 0 1 ∧ SharesAST R 1 2 ∧ ¬ SharesAST R 0 2 ∧
      per R 0 2 ∧ ¬ sameParses R 0 1 := by
  have h01 : SharesAST overlap 0 1 := ⟨false, .inl ⟨rfl, rfl⟩, .inr (.inl rfl)⟩
  have h12 : SharesAST overlap 1 2 := ⟨true, .inr (.inl rfl), .inr (.inr ⟨rfl, rfl⟩)⟩
  refine ⟨overlap, h01, h12, ?_, .tail (.single h01) h12, ?_⟩
  · rintro ⟨b, h0, h2⟩
    cases b <;> simp [overlap] at h0 h2
  · rintro ⟨_, h⟩
    have : true ∈ ParseAST.parses overlap 1 := Or.inr (Or.inl rfl)
    rw [← h] at this
    simp [ParseAST.parses, overlap] at this

theorem sameParses_iff {R : ParseAST S A} {s t : S} :
    sameParses R s t ↔ s ∈ domain R ∧ ∀ a, R s a ↔ R t a :=
  and_congr Iff.rfl Set.ext_iff

theorem sameParses_symm {R : ParseAST S A} {s t : S} (h : sameParses R s t) :
    sameParses R t s := by
  obtain ⟨⟨a, ha⟩, e⟩ := h
  exact ⟨⟨a, (show a ∈ ParseAST.parses R t from e ▸ ha)⟩, e.symm⟩

theorem sameParses_le_per {R : ParseAST S A} {s t : S} (h : sameParses R s t) : per R s t := by
  obtain ⟨⟨a, ha⟩, e⟩ := h
  exact .single ⟨a, ha, (show a ∈ ParseAST.parses R t from e ▸ ha)⟩

theorem per_le_sameParses_of_functional {R : ParseAST S A} (hR : Functional R) {s t : S}
    (h : per R s t) : sameParses R s t := by
  rw [per_eq_sharesAST_of_functional hR] at h
  obtain ⟨a, hs, ht⟩ := h
  refine ⟨⟨a, hs⟩, Set.ext fun b => ⟨fun hb => ?_, fun hb => ?_⟩⟩
  · exact (hR hs hb : a = b) ▸ ht
  · exact (hR ht hb : a = b) ▸ hs

theorem sameParses_map (f : A → B) {R : ParseAST S A} {s t : S} (h : sameParses R s t) :
    sameParses (map f R) s t := by
  obtain ⟨⟨a, ha⟩, e⟩ := h
  refine ⟨⟨f a, a, ha, rfl⟩, Set.ext fun b => ?_⟩
  change (∃ a, R s a ∧ f a = b) ↔ ∃ a, R t a ∧ f a = b
  exact exists_congr fun x => and_congr_left' (Set.ext_iff.1 e x)

theorem sameParses_not_preserved_by_sound :
    ∃ R T : ParseAST Bool Bool, R ≤ T ∧ Sound R T id ∧ sameParses R false true ∧
      ¬ sameParses T false true := by
  refine ⟨fun _ a => a = true, fun s a => a = true ∨ s = true, fun _ _ h => .inl h,
    fun _ _ h => .inl h, ⟨⟨true, rfl⟩, rfl⟩, ?_⟩
  rintro ⟨_, e⟩
  have : false ∈ ParseAST.parses (fun s a => a = true ∨ s = true) true := Or.inr rfl
  rw [← e] at this
  simp [ParseAST.parses] at this

theorem sharesAST_support_iff {C D : Type u} {X : ParseCST C D} {s t : C} :
    SharesAST (ParseCST.support X) s t ↔ ParseCST.SameAST X s t := by
  constructor
  · rintro ⟨a, ⟨c, hc, ha⟩, ⟨c', hc', ha'⟩⟩
    exact ⟨c, c', hc, hc', ha.trans ha'.symm⟩
  · rintro ⟨c, c', hc, hc', ha⟩
    exact ⟨X.ast c, ⟨c, hc, rfl⟩, ⟨c', hc', ha.symm⟩⟩

end Silmaril.Proofs.Formats.Parser.Per
