module

public import Silmaril.SSA.BaseStructure.Defs
import Silmaril.Proofs.SSA.BaseStructure.Generation
import Silmaril.Proofs.SSA.BaseStructure.Inv
import Silmaril.Proofs.SSA.BaseStructure.LabBeta

/-!
# Finite disjunction for action generation

Extends Neel Krishnaswami's *ssa-v2*, §§1 and 6.6 of `notes/lab-assertions-theory.md`.
See `NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-base-structure.md`.
-/

public section

namespace SSA.BaseStructure.Proofs

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {𝓔 : EffAlg I} {Sg : Specs I} {Γ : Ctx S}

variable {μ : Mode} {l : S.LTy} {L : LTyR I Γ l} {P : Assn I Γ} {ε : 𝓔.E Γ}

private def ActionCover (Sg : Specs I) (𝓔 : EffAlg I) (μ : Mode) (L : LTyR I Γ l)
    (P : Assn I Γ) : RTm I Γ l .reg → Prop
  | .op f v r => ∃ qs : List (Assn I Γ),
      (∀ Q ∈ qs, OpInstance Sg 𝓔 μ f L v r Q) ∧
      (∀ γ w, w ∈ P.sat γ → ∃ Q ∈ qs, w ∈ Q.sat γ)
  | _ => True

private theorem cover {r : RTm I Γ l .reg}
    (h : GenReg Sg Regular (On Sg 𝓔 Regular) μ L r P ε) : ActionCover Sg 𝓔 μ L P r := by
  induction h with
  | @rule Γ l μ μ₀ L L₀ r P P₀ ε ε₀ c _ hc hs hm hl hp _ =>
    cases r <;> try exact trivial
    rename_i f v r
    obtain ⟨e, F, a, rfl, _, h⟩ := op_inv hc hs
    refine ⟨[(((Sg.sp f).preAt v e).star F)], ?_, fun γ _ hw => ⟨_, List.mem_singleton.mpr rfl, hp γ hw⟩⟩
    intro Q hQ
    cases List.mem_singleton.mp hQ
    rcases h with h | ⟨hf, h⟩
    · exact .plain e F (.narrowReg (regular_rules _ rfl) (onMode_reg (regular_rules _ rfl) h hm) hl.wk)
    · exact .fresh e F hf (.narrowReg (regular_rules _ rfl) (onMode_reg (regular_rules _ rfl) h hm) hl.wk)
  | @or Γ l μ L r _ _ _ _ _ _ hp ih₁ ih₂ =>
    cases r <;> try exact trivial
    obtain ⟨xs, hx, h₁⟩ := ih₁
    obtain ⟨ys, hy, h₂⟩ := ih₂
    refine ⟨xs ++ ys, fun Q hQ => (List.mem_append.mp hQ).elim (hx Q) (hy Q), ?_⟩
    intro γ w hw
    rcases hp γ hw with h | h
    · obtain ⟨Q, hQ, hw⟩ := h₁ γ w h
      exact ⟨Q, List.mem_append.mpr (.inl hQ), hw⟩
    · obtain ⟨Q, hQ, hw⟩ := h₂ γ w h
      exact ⟨Q, List.mem_append.mpr (.inr hQ), hw⟩
  | @ex Γ l μ L r _ _ _ _ _ hp ih =>
    cases r <;> try exact trivial
    obtain ⟨xs, hx, hh⟩ := ih
    refine ⟨xs.map Assn.ex, ?_, ?_⟩
    · intro Q hQ
      obtain ⟨Q', hq, rfl⟩ := List.mem_map.mp hQ
      exact .ex (hx Q' hq)
    · intro γ w hw
      obtain ⟨a, ha⟩ := hp γ hw
      obtain ⟨Q, hQ, hw⟩ := hh (γ, a) w ha
      exact ⟨Q.ex, List.mem_map.mpr ⟨Q, hQ, rfl⟩, a, hw⟩
  | @bot Γ l μ L r _ _ hp =>
    cases r <;> try exact trivial
    exact ⟨[], by simp, fun γ _ hw => (hp γ hw).elim⟩

/-- The finite disjunction in §1.7. The empty list covers only impossible states. -/
theorem op_generation (g : EffectSubst 𝓔) (o : OrderLaws 𝓔) (fr : FrameLaw 𝓔)
    (a : ThenLaws 𝓔) (rep : Represents 𝓔) {f : S.EOp} {v : Tm S .pure Γ (S.esrc f)}
    {r : RTm I (S.etrg f :: Γ) l .reg} (h : On Sg 𝓔 Regular (.reg μ L (.op f v r) P ε)) :
    ∃ qs : List (Assn I Γ), (∀ Q ∈ qs, OpInstance Sg 𝓔 μ f L v r Q) ∧
      (∀ γ w, w ∈ P.sat γ → ∃ Q ∈ qs, w ∈ Q.sat γ) :=
  cover ((regular_iff_gen g o fr a rep).mp h)

end SSA.BaseStructure.Proofs
