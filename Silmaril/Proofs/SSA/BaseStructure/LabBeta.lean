module

public import Silmaril.SSA.BaseStructure.Defs
import Silmaril.Proofs.SSA.BaseStructure.Rules
import Silmaril.Proofs.SSA.BaseStructure.RegBeta
import Silmaril.Proofs.SSA.BaseStructure.Generation
import Silmaril.Proofs.SSA.BaseStructure.Inv
import Silmaril.Proofs.SSA.BaseStructure.Term
import Silmaril.Proofs.SSA.BaseStructure.Cut

/-!
# Label β contractions

Extends Neel Krishnaswami's *ssa-v2*, §§1 and 6.6 of `notes/lab-assertions-theory.md`.
See `NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-base-structure.md`.
-/

public section

namespace SSA.BaseStructure.Proofs

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {𝓔 : EffAlg I} {Sg : Specs I} {Γ : Ctx S}

/-- What the inversion of the pair says of a label term and a type. -/
private def PairInv (Sg : Specs I) (𝓔 : EffAlg I) (R : Rule → Prop) (μ : Mode)
    {Γ : Ctx S} {l : S.LTy} (L : LTyR I Γ l) :
    {k : S.LTy} → RTm I Γ l (.lab k) → LTyR I Γ k → Prop
  | _, .pair t s, .prod M₁ M₂ =>
      On Sg 𝓔 R (.lab μ L t M₁) ∧ On Sg 𝓔 R (.lab μ L s M₂)
  | _, _, _ => True

variable {μ : Mode} {l k : S.LTy} {L : LTyR I Γ l} {M : LTyR I Γ k}

private theorem gen_pair {R : Rule → Prop} {t : RTm I Γ l (.lab k)} (hS : ∀ c, c.isGen = true → R c)
    (h : GenLab Sg R (On Sg 𝓔 R) μ L t M) : PairInv Sg 𝓔 R μ L t M := by
  induction h with
  | @rule Γ l k μ μ₀ L L₀ t M M₀ c hR hc hs hμ hL hM =>
    cases t <;> try exact trivial
    obtain ⟨M₁, M₂, rfl, h₁, h₂⟩ := pair_inv hc hs
    cases hM with
    | prod hM₁ hM₂ => exact ⟨block_lab hS h₁ hμ hL hM₁, block_lab hS h₂ hμ hL hM₂⟩
  | @meet Γ l k μ L t M M₁ M₂ _ _ hM ih₁ ih₂ =>
    cases t <;> try exact trivial
    cases M₁ with
    | prod A₁ B₁ =>
      cases M₂ with
      | prod A₂ B₂ =>
        cases hM with
        | prod hA hB =>
          exact ⟨.subLab (hS _ rfl) (.meet (hS _ rfl) ih₁.1 ih₂.1) hA,
            .subLab (hS _ rfl) (.meet (hS _ rfl) ih₁.2 ih₂.2) hB⟩
  | @ex Γ l k μ L t A M M₀ _ hM ih =>
    cases t <;> try exact trivial
    cases M₀ with
    | prod A₀ B₀ =>
      cases hM with
      | prod hA hB =>
        exact ⟨.subLab (hS _ rfl) (.exLab (hS _ rfl) ih.1) hA,
          .subLab (hS _ rfl) (.exLab (hS _ rfl) ih.2) hB⟩

theorem regular_rules (c : Rule) (h : c.isGen = true) : Regular c := by
  refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; exact absurd h (by decide))

/-- Invert pair introduction through all permitted structural rules. -/
theorem pair_typing (s : Structural 𝓔) {k' : S.LTy} {t : RTm I Γ l (.lab k)}
    {u : RTm I Γ l (.lab k')} {M' : LTyR I Γ k'}
    (h : On Sg 𝓔 Regular (.lab μ L (.pair t u) (.prod M M'))) :
    On Sg 𝓔 Regular (.lab μ L t M) ∧ On Sg 𝓔 Regular (.lab μ L u M') :=
  gen_pair regular_rules (regular_gen s h)

theorem labBeta_wk {t u : RTm I Γ l (.lab k)} (h : LabBeta t u) (A : S.Ty) :
    LabBeta (t.wk (A := A)) u.wk := by
  cases h with
  | fst => exact .fst _ _
  | snd => exact .snd _ _
  | slet => rw [ssubst_wk]; exact .slet _ _
  | fix => rw [ssubst_wk]; exact .fix _ _

theorem labBeta_step (s : Structural 𝓔) {t u : RTm I Γ l (.lab k)} (b : LabBeta t u)
    {c : Rule} (hc : c.isStr = false) {μ₀ : Mode} (hm : Mode.Below μ μ₀)
    (h : Step Sg 𝓔 (On Sg 𝓔 Regular) c (.lab μ₀ L t M)) : Der Sg 𝓔 (.lab μ L u M) := by
  cases b with
  | fst =>
    obtain ⟨_, hh⟩ := fst_inv hc h
    exact toMode_lab (toDer (pair_typing s hh).1) hm
  | snd =>
    obtain ⟨_, hh⟩ := snd_inv hc h
    exact toMode_lab (toDer (pair_typing s hh).2) hm
  | slet =>
    obtain ⟨K, ht, hu⟩ := sletLab_inv hc h
    exact toMode_lab (ssubst_lab s.values s.frame s.sequencing s.represents (regular_scoped hu)
      (Mode.Below.refl _) (regular_insert ht trivial)) hm
  | fix t u =>
    rcases fix_inv hc h with ⟨rfl, K, ht, hu⟩ | ⟨rfl, O, K, M₀, ρ, hρ, hwf, rfl, ht, hu⟩
    · have hp : On Sg 𝓔 Regular (.lab .part L (.pair t (.fix t u)) (.prod K M)) :=
        .pair (by unfold Regular; decide) ht (.fix (by unfold Regular; decide) ht hu)
      exact toMode_lab (ssubst_lab s.values s.frame s.sequencing s.represents (regular_scoped hu)
        (Mode.Below.refl _) (regular_insert hp trivial)) hm
    · -- Close the variant in the body. The original loop already has that existential type.
      have hb : On Sg 𝓔 Regular (.lab .tot (.prod K M₀.ex) u M₀.ex) :=
        .exLab (regular_rules _ rfl) (.narrowLab (regular_rules _ rfl) hu
          (.prod (SubD.refl _) (SubD.ex_wk_lower ρ hρ M₀)))
      have hp : On Sg 𝓔 Regular (.lab .tot L (.pair t (.fix t u)) (.prod K M₀.ex)) :=
        .pair (by unfold Regular; decide) ht (.fixTotal (by unfold Regular; decide) ρ hρ hwf ht hu)
      exact toMode_lab (ssubst_lab s.values s.frame s.sequencing s.represents (regular_scoped hb)
        (Mode.Below.refl _) (regular_insert hp trivial)) hm

/-- Label β preserves the type through intersections, existential closure and subtyping. -/
theorem lab_beta (s : Structural 𝓔) {t u : RTm I Γ l (.lab k)} (b : LabBeta t u)
    (h : On Sg 𝓔 Regular (.lab μ L t M)) : Der Sg 𝓔 (.lab μ L u M) := by
  have gen : GenLab Sg Regular (On Sg 𝓔 Regular) μ L t M := regular_gen s h
  clear h
  induction gen with
  | rule _ _ hc hs hm hl hM =>
    exact .subLab (.narrowLab (labBeta_step s b hc hm hs) hl) hM
  | meet _ _ hM ih₁ ih₂ => exact .subLab (.meet (ih₁ b) (ih₂ b)) hM
  | ex _ hM ih => exact .subLab (.exLab (ih (labBeta_wk b _))) hM

/-- Each corresponding base equation needs only the typing of its left side. -/
theorem lab_beta_eq (s : Structural 𝓔) {t u : RTm I Γ l (.lab k)} (b : LabBeta t u)
    (h : On Sg 𝓔 Regular (.lab .part L t M)) : Der Sg 𝓔 (.eqLab L t u M) := by
  have hu := lab_beta s b h
  cases b with
  | fst => exact .andBeta1 (toDer h) hu
  | snd => exact .andBeta2 (toDer h) hu
  | slet => exact .stoupBetaLab (toDer h) hu
  | fix => exact .fixBeta (toDer h) hu

/-- In the pinned judgment one unfolding preserves totality without transitivity
of the variant order. This strengthens §1.8 for the restricted derivations. -/
theorem fix_beta_total (s : Structural 𝓔) {k' : S.LTy}
    {t : RTm I Γ l (.lab k')} {u : RTm I Γ (.prod k' k) (.lab k)}
    (h : On Sg 𝓔 Regular (.lab .tot L (.fix t u) M)) :
    Der Sg 𝓔 (.lab .tot L (u.ssubst (.pair t (.fix t u))) M) :=
  lab_beta s (.fix t u) h
end SSA.BaseStructure.Proofs
