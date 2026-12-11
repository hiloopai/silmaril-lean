module

public import Silmaril.Logic.Lem.Numeric.Vector.Church.Elimination
public import Silmaril.Logic.HOL4.FromLem.Family.Thms
public import Silmaril.Logic.Lem.ToIsabelle.Institution

/-! # Reflecting universal assertions after vector substitution -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Vector.Church

open Core (Fragment TypeModel Model Sentence Ctx TyEnv Env Term)
variable {F G : Fragment} {T U : TypeModel}

def Inline.sentence (f : Inline F G) (p : Sentence F) : Sentence G where
  params := p.params
  depth := p.depth
  ctx i := translate (p.ctx i)
  body := f.term (fun _ => rfl) p.body

variable {M : @Model (types T) F} {N : @Model U G} {f : Inline F G} (hf : f.Sound M N)
  (p : Sentence F) (h : ∀ δ i, (relation T U δ (p.ctx i)).readable)

def putEnv (δ : TyEnv p.params) (ρ : @Env _ _ (types T) δ p.ctx) :
    @Env _ _ U δ (fun i => translate (p.ctx i)) :=
  fun i => ((relation T U δ (p.ctx i)).back (h δ i)).put (ρ i)

include hf h

/-- Quantification over the encoded environments has exactly source
truth. The source context can contain higher-order inputs. -/
theorem Inline.Sound.holds_iff :
    p.holds ⟨types T, M⟩ ↔
      ∀ δ ρ, @Term.eval _ U _ N δ _ _ _ (f.sentence p).body (putEnv p h δ ρ) = true := by
  refine forall_congr' fun δ => forall_congr' fun ρ => iff_of_eq (congrArg (· = true) ?_)
  exact hf.eval_term δ p.body (fun i => ((relation T U δ (p.ctx i)).back (h δ i)).represents (ρ i))

/-- Universal target truth implies universal source truth. Arbitrary
target environments can contain noncanonical selector functions. -/
theorem Inline.Sound.reflects (hp : (f.sentence p).holds ⟨U, N⟩) : p.holds ⟨types T, M⟩ :=
  (hf.holds_iff p h).mpr fun δ ρ => hp δ (putEnv p h δ ρ)

open HOL4.FromLem.Family in
theorem Inline.Sound.of_hol4 (v : Supply)
    (hp : family.holds ⟨U, N⟩ (HOL4.FromLem.Family.sentence v (f.sentence p))) : p.holds ⟨types T, M⟩ :=
  hf.reflects p h ((sat_iff v _ _).mp hp)

theorem Inline.Sound.of_isabelle
    (hp : (ToIsabelle.translate (f.sentence p)).holds (ToIsabelle.expand ⟨U, N⟩)) :
    p.holds ⟨types T, M⟩ := by
  rw [ToIsabelle.satisfaction, ToIsabelle.restrict_expand] at hp
  exact hf.reflects p h hp

end Silmaril.Logic.Lem.Numeric.Vector.Church
