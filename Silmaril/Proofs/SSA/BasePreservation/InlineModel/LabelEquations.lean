module

public import Silmaril.Proofs.SSA.BasePreservation.InlineModel.Typing

/-! # Label equations, including uniqueness and simulation of feedback

Original results for Neel Krishnaswami’s *ssa-v2*. See
`NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/inline-independence.md`. -/

@[expose] public section
noncomputable section

namespace SSA.BasePreservation.InlineModel
open Nom Ref SSA.Std SepAlg BaseStructure BaseStructure.Standard Escape JointExits
open scoped Pointwise ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig}
  {A B : sig.Ty} {l k : sig.LTy} {T : sig.CTy}
local notation "Md" => model N

namespace Proofs

variable {m : Mode} {ε δ : Fx} {L : LTyR (model N) Γ l} {P Q : Assn (model N) Γ}
  {r s : RTm (model N) Γ l .reg} {a : Keys Γ} {i : Option ℕ}
  {K : LTyR (model N) Γ k} {t u : RTm (model N) Γ l (.lab k)}

theorem label_eq {c : Rule} (n : Unframed c) (v : Next c (.eqLab L t u K)) : Interpreted (.eqLab L t u K) := by
  intro a
  cases v with
  | reflLab h =>
    have b := (h.2 a _ Keys.permit).none
    exact ⟨b, b, AgreeLab.refl _ _⟩
  | symmLab h =>
    obtain ⟨b, d, e⟩ := h.2 a
    exact ⟨d, b, e.symm⟩
  | transLab h g =>
    obtain ⟨b, _, e⟩ := h.2 a
    obtain ⟨_, d, f⟩ := g.2 a
    exact ⟨b, d, e.trans f⟩
  | subEq h sub =>
    obtain ⟨b, d, e⟩ := h.2 a
    have u := (sub.star (a.cells none)).sound
    exact ⟨b.sub (u.set _), d.sub (u.set _), e.sub u⟩
  | narrowEqLab h sub =>
    obtain ⟨b, d, e⟩ := h.2 a
    have u := (sub.star (a.cells none)).sound
    exact ⟨ValidLab.narrow Std.equivariant b u, ValidLab.narrow Std.equivariant d u, e⟩
  | frameEqLab => exact (n.2.2.2.2 rfl).elim
  | effEqLab h p q =>
    exact (eqLab_congr (LTyR.star_set_eq p _) (LTyR.star_set_eq q _)).mp (h.2 a)
  | congFst h =>
    obtain ⟨b, d, e⟩ := h.2 a
    exact ⟨ValidLab.fst b, ValidLab.fst d, AgreeLab.fst e⟩
  | congSnd h =>
    obtain ⟨b, d, e⟩ := h.2 a
    exact ⟨ValidLab.snd b, ValidLab.snd d, AgreeLab.snd e⟩
  | congPair h g =>
    obtain ⟨b, d, e⟩ := h.2 a
    obtain ⟨b', d', e'⟩ := g.2 a
    exact ⟨ValidLab.pair b b', ValidLab.pair d d', AgreeLab.pair e e'⟩
  | congLam h =>
    have u := h.2 a.wk
    rw [Keys.cells_wk, ← LTyR.wk_star] at u
    exact ⟨ValidLab.lam u.1, ValidLab.lam u.2.1, AgreeLab.lam u.2.2⟩
  | congFix h g =>
    obtain ⟨b, d, e⟩ := h.2 a
    obtain ⟨b', d', e'⟩ := g.2 a
    exact ⟨ValidLab.fix Std.equivariant Std.noInvent Heap.w1 b ((validLab_none_set_iff .none).mpr b'),
      ValidLab.fix Std.equivariant Std.noInvent Heap.w1 d ((validLab_none_set_iff .none).mpr d'),
      AgreeLab.fix Std.equivariant Std.noInvent Heap.w1 (validLab_none_iff.mp b') e e'⟩
  | congSletLab h g =>
    obtain ⟨b, d, e⟩ := h.2 a
    obtain ⟨b', d', e'⟩ := g.2 a
    exact ⟨ValidLab.slet Std.equivariant Std.noInvent Heap.w1 b ((validLab_none_set_iff .none).mpr b'),
      ValidLab.slet Std.equivariant Std.noInvent Heap.w1 d ((validLab_none_set_iff .none).mpr d'),
      AgreeLab.slet Std.equivariant Std.noInvent Heap.w1 (validLab_none_iff.mp b') e e'⟩
  | andBeta1 b d =>
    refine ⟨(b.2 a _ Keys.permit).none, (d.2 a _ Keys.permit).none, ?_⟩
    exact AgreeLab.of_eq (fun γ => RTm.den_fst_pair _ _ γ) _
  | andBeta2 b d =>
    refine ⟨(b.2 a _ Keys.permit).none, (d.2 a _ Keys.permit).none, ?_⟩
    exact AgreeLab.of_eq (fun γ => RTm.den_snd_pair _ _ γ) _
  | andEta b d =>
    refine ⟨(b.2 a _ Keys.permit).none, (d.2 a _ Keys.permit).none, ?_⟩
    exact AgreeLab.of_eq (fun γ => RTm.den_pair_eta _ γ) _
  | topEta b d =>
    refine ⟨(b.2 a _ Keys.permit).none, (d.2 a _ Keys.permit).none, ?_⟩
    exact AgreeLab.of_eq (fun γ => RTm.den_top_eta _ _ γ) _
  | arrEta b d =>
    refine ⟨(b.2 a _ Keys.permit).none, (d.2 a _ Keys.permit).none, ?_⟩
    simp only [instrument, instrument_wk]
    exact AgreeLab.of_eq (fun γ => RTm.den_lam_eta _ γ) _
  | stoupBetaLab b d =>
    refine ⟨(b.2 a _ Keys.permit).none, (d.2 a _ Keys.permit).none, ?_⟩
    simp only [instrument, instrument_ssubst]
    exact AgreeLab.of_eq (fun γ => RTm.den_slet_beta _ _ γ) _
  | fixBeta b d =>
    refine ⟨(b.2 a _ Keys.permit).none, (d.2 a _ Keys.permit).none, ?_⟩
    simp only [instrument, instrument_ssubst]
    exact AgreeLab.of_eq (fun γ => RTm.den_fix_beta _ _ γ) _
  | fixNat b d =>
    refine ⟨(b.2 a _ Keys.permit).none, (d.2 a _ Keys.permit).none, ?_⟩
    simp only [instrument, instrument_ssubst]
    exact AgreeLab.of_eq (fun γ => RTm.den_fix_nat _ _ _ γ) _
  | fixDiag b d =>
    refine ⟨(b.2 a _ Keys.permit).none, (d.2 a _ Keys.permit).none, ?_⟩
    simp only [instrument, instrument_ssubst]
    exact AgreeLab.of_eq (fun γ => RTm.den_fix_diag _ _ γ) _
  | fixUnique ρ e wf b f g =>
    refine ⟨(g.2 a).1, (f.2 a _ Keys.permit).none, ?_⟩
    have h := b.2 a.wk _ Keys.permit
    rw [instrument_wk, Keys.cells_wk, LTyR.star_prod, ← LTyR.wk_star, LTyR.lower_star_wk] at h
    have q := (g.2 a).2.2
    rw [LTyR.ex_star, instrument_ssubst, instrument] at q
    rw [LTyR.ex_star]
    exact AgreeLab.fixUnique Std.equivariant Std.noInvent Heap.w1 ρ e wf h.typ q
  | fixSim side b b' h f f' g =>
    refine ⟨(f.2 a _ Keys.permit).none, (f'.2 a _ Keys.permit).none, ?_⟩
    have s := b.2 a _ Keys.permit
    have s' := b'.2 a _ Keys.permit
    have k := h.2 a _ Keys.permit
    simp only [← LTyR.set_star, LTyR.star_prod] at s s' k
    have q := (g.2 a).2.2
    simp only [instrument_ssubst, instrument] at q ⊢
    exact AgreeLab.fixSim Std.equivariant Std.noInvent Heap.w1 s s' k side q

end Proofs

end SSA.BasePreservation.InlineModel
