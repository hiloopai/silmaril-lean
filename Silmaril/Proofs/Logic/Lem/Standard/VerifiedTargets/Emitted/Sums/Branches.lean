module
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Sums.Branches.Defs

public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Sums.Proofs
open Core Comparison
variable {w : Elaboration.World} {F : Fragment} {a b c d : Ty 0}
  (L : Inputs w) (z : Saved L) (P : Profile F a b c d) (K : @Model w.types F)

private theorem eval {n} {Γ : Ctx 0 n} (x : Slot F a) (η : ∀ i, V w (Γ i)) :
    @Term.eval _ w.types _ K Fin.elim0 _ Γ _ x.term η = x.value K := by
  cases x with | mk r h => cases h; rfl

theorem equations_iff (ok : w.rules.isSome) (h : P.Coordinates L K) :
    (∀ b ∈ P.branches, b.Holds K) ↔ P.cmp.value K = sumAt L z a b c d := by
  let _ := w.types
  simp only [Profile.branches, List.forall_mem_cons,
    Branch.Holds, Term.value, Term.eval, eval, h.l₁, h.l₂, h.r₁, h.r₂, h.lt, h.gt]
  constructor
  · rintro ⟨ll, rr, lr, rl, _⟩
    funext f g x y
    obtain ⟨u, rfl⟩ := packAt_surjective L a c x
    obtain ⟨v, rfl⟩ := packAt_surjective L b d y
    erw [ground L z ok]
    cases u <;> cases v
    · exact congrFun (congrFun (congrFun (congrFun ll f) g) _) _
    · exact congrFun (congrFun (congrFun (congrFun lr f) g) _) _
    · exact congrFun (congrFun (congrFun (congrFun rl f) g) _) _
    · exact congrFun (congrFun (congrFun (congrFun rr f) g) _) _
  · intro e
    rw [e]
    refine ⟨?_, ?_, ?_, ?_, by simp⟩ <;> funext f g x y
    · exact ground L z ok a b c d f g (.inl x) (.inl y)
    · exact ground L z ok a b c d f g (.inr x) (.inr y)
    · exact ground L z ok a b c d f g (.inl x) (.inr y)
    · exact ground L z ok a b c d f g (.inr x) (.inl y)

theorem coordinates (M : @Model w.types F) (h : P.Coordinates L M)
    (constructors : ∀ r ∈ P.base, AgreesAt K M r) : P.Coordinates L K := by
  have same {t} (x : Slot F t) (hit : x.ref ∈ P.base) : x.value K = x.value M := by
    cases x with | mk r e => cases e; exact constructors _ hit
  constructor <;> rw [same _ (by simp [Profile.base])]
  all_goals first | exact h.l₁ | exact h.r₁ | exact h.l₂ | exact h.r₂ | exact h.lt | exact h.gt

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Sums.Proofs
