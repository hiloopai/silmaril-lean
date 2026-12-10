module

public import Silmaril.Logic.Lem.Directives.Inline.Thms
public import Silmaril.Logic.Lem.Core.Institution.Thms

/-! # Eliminating defined symbols before translating Lem assertions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Inline
open Core Institution

variable {F G : Fragment} {n d : Nat} {Γ : Ctx n d} {a : Ty n}

/-- Sorted HOL evaluates the generated syntax under the target interpretation. -/
theorem hol_eval_iff {T : TypeModel} {rep : Templates F G n} {M : Model F} {N : Model G}
    (h : Represents rep M N) (δ : TyEnv n) (free : @HOL.FreeEnv _ (ToHOL.families G δ))
    (t : Term F Γ a) (ρ : Env δ Γ) (y : @HOL.DenoteTy _ (ToHOL.families G δ) (ToHOL.ty G a)) :
    @HOL.Eval _ _ (ToHOL.families G δ) (ToHOL.primitives N δ) _ (ToHOL.ctx G Γ)
      free (ToHOL.env G δ ρ) (ToHOL.term (expand rep t).erase) (ToHOL.ty G a) y ↔
      y = ToHOL.encode G δ a (t.eval M δ ρ) := by
  rw [ToHOL.eval_iff, eval_expand M δ h]

variable (defs : Definitions F G)

def eliminate (p : Sentence (F.sum G)) : Sentence F :=
  (expand (definitions defs) p.body).close

def extend (M : Interpretation F) : Interpretation (F.sum G) :=
  ⟨M.types, @Definitions.extend M.types _ _ defs M.terms⟩

theorem holds_eliminate (M : Interpretation F) (p : Sentence (F.sum G)) :
    (eliminate defs p).holds M ↔ p.holds (extend defs M) := by
  simp only [Sentence.holds, eliminate, Term.close, extend, eval_definitions]
  rfl

/-- Sentence elimination goes backwards along a definition extension.
Arbitrary independent interpretations of the new symbols are outside its image. -/
def corridor : Corridor (plain.room (F.sum G)) (plain.room F) :=
  ⟨eliminate defs, Silmaril.Inst.Disc.functor (extend defs), holds_eliminate defs⟩

variable (ps : Set (Sentence (F.sum G))) (q : Sentence (F.sum G))

theorem entails_eliminate_iff :
    (plain.room F).Entails (eliminate defs '' ps) (eliminate defs q) ↔
      ∀ M : Interpretation F, (∀ p ∈ ps, p.holds (extend defs M)) → q.holds (extend defs M) := by
  change (∀ M : Interpretation F, (∀ r ∈ eliminate defs '' ps, r.holds M) →
    (eliminate defs q).holds M) ↔ _
  simp only [Set.forall_mem_image, holds_eliminate]

/-- Compose with any model-expansive target, including coherent families
of prover interpretations. The restriction on extended models is essential. -/
theorem target_entails_iff {R : Room} (c : Corridor (plain.room F) R) (hc : c.ModelExpansive) :
    R.Entails (c.sen '' (eliminate defs '' ps)) (c.sen (eliminate defs q)) ↔
      ∀ M : Interpretation F, (∀ p ∈ ps, p.holds (extend defs M)) → q.holds (extend defs M) :=
  (c.entails_map_iff hc _ _).symm.trans (entails_eliminate_iff defs ps q)

end Silmaril.Logic.Lem.Directives.Inline
