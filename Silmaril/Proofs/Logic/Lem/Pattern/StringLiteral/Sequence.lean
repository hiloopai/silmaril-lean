module

public import Silmaril.Logic.Lem.Pattern.Character.Defs

public section
namespace Silmaril.Logic.Lem.Pattern.StringLiteral.Proofs
open Core Library

section
variable {I : TypeModel} {obs : @Observations I} {F : Fragment} {M : Model F} {n d : Nat} {a : Ty n}
  (D : Includes M Data.model) (P : Includes M Primitives.model)

theorem sequence_matches (cs : List (Constant M a)) (δ : TyEnv n) (xs : List (Val δ a))
    (l : Locals n) (ρ : Env δ l.ctx) :
    (∃ σ, (Pat.sequence D P (cs.map Constant.pat)).Matches δ xs l ρ σ) ↔
      xs = cs.map (fun c => c.value.value M δ) := by
  induction cs generalizing xs with
  | nil =>
    change (∃ σ : Env δ l.ctx, ∃ t : List (Val δ a), (xs = [] ∧ xs = t) ∧ ρ = σ) ↔ xs = []
    simp
  | cons c cs ih =>
    let tail := Pat.sequence D P (cs.map Constant.pat)
    change (∃ σ, (Pat.cons D P c.pat tail).Matches δ xs l ρ σ) ↔
      xs = c.value.value M δ :: cs.map (fun v => v.value.value M δ)
    constructor
    · rintro ⟨σ, h⟩
      obtain ⟨x, ys, rfl, τ, hx, hys⟩ := (Pat.matches_cons D P δ l ρ c.pat tail xs σ).mp h
      obtain ⟨rfl, rfl⟩ := (Constant.matches δ l ρ c x τ).mp hx
      rw [(ih ys).mp ⟨σ, hys⟩]
    · rintro rfl
      obtain ⟨σ, ok⟩ := (ih _).mpr rfl
      exact ⟨σ, (Pat.matches_cons D P δ l ρ c.pat tail _ σ).mpr
        ⟨_, _, rfl, ρ, (Constant.matches δ l ρ c _ ρ).mpr ⟨rfl, rfl⟩, ok⟩⟩
end

variable {base : TypeModel} {F : Fragment} {M : @Model (Scalar.types base) F}
  {O : @Observations (Scalar.types base)} {n d : Nat} {Γ : Ctx n d}
  (S : @Includes (Scalar.types base) _ _ M (Scalar.model base))
  (D : @Includes (Scalar.types base) _ _ M (@Data.model (Scalar.types base)))
  (P : @Includes (Scalar.types base) _ _ M (@Primitives.model (Scalar.types base)))

theorem byte_test (bs : List UInt8) (δ : TyEnv n) (ρ : @Env _ _ (Scalar.types base) δ Γ)
    (u : Term F Γ Scalar.string) :
    letI := Scalar.types base
    letI := O
    let cs := bs.map (Character.constant (O := O) (n := n) S P)
    ((Pat.sequence D P (cs.map Constant.pat)).test D
      (.app (Scalar.External.toCharList.term.map S.hom) u)).eval M δ ρ = true ↔
      u.eval M δ ρ = ((Scalar.litString bs).map S.hom).value M δ := by
  let _ := Scalar.types base
  let _ := O
  dsimp only
  rw [Pat.test_iff (l := []) D δ _ _ ρ (fun i => i.elim0)]
  refine (sequence_matches (obs := O) D P _ δ _ [] (fun i => i.elim0)).trans ?_
  have he : (Term.app (Scalar.External.toCharList.term.map S.hom) u).eval M δ ρ = u.eval M δ ρ :=
    congrFun (S.eval δ Scalar.External.toCharList.term ρ) (u.eval M δ ρ)
  rw [he]
  simp only [Includes.eval, List.map_map, Function.comp_def, Character.constant,
    Term.value, Scalar.eval_char, Scalar.eval_string]
  change (show List UInt8 from u.eval M δ ρ) = bs.map id ↔ _
  rw [List.map_id]
  rfl

end Silmaril.Logic.Lem.Pattern.StringLiteral.Proofs
