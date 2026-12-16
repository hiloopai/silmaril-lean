module

public import Silmaril.SSA.Refinement.NoFault.Bridge.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolResume.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolSeq.Thms
import Silmaril.Proofs.SSA.Refinement.Context.Resumed
import Silmaril.Proofs.SSA.Refinement.Context.Stuck

/-! Adapted from Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Thread/PoolSeq.lean`.
The split uses run soundness and the fifth test includes joint deadlock. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.Context.Proofs

universe u

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A Y : Type u} [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}
  {E : Pool.Env 𝔸 W Fml Y}

variable {Z : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

section Left

variable {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R Z}
  {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}

omit [Nominal 𝔸 Z] in
private theorem start_sound {T : Tbl 𝔸 W Fml} {t : 𝔸} {o : Option Fml} {x σ q}
    (b : BRel sem E d (D, Cfg.one T t c p o, x) (D, σ, q)) (hs : Sound M sem E (D, σ, q)) :
    FRelOf sem E (Sound M sem E) d (D, σ, q) (D, Cfg.one T t c p o, x) := by
  obtain ⟨τ, ρ, undo, pr, pair, ids⟩ := b
  have eq := (show Unret ∅ (Cfg.one T t c p o) τ from undo).eq_of_empty
  subst τ
  exact ⟨ρ, pr, pair, Finset.Subset.refl _, fun _ _ => Finset.subset_union_left, hs, ids⟩

theorem bind_left (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {sd : Finset 𝔸}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D) (h : NoFault.LeS M sem Sp D c c' p)
    (hs : NoFault.Domain M sem Sp D (Tree.bind c d) p)
    (hs' : NoFault.Domain M sem Sp D (Tree.bind c' d) p) :
    NoFault.LeS M sem Sp D (Tree.bind c d) (Tree.bind c' d) p := by
  refine ⟨hs, hs', fun E _ D₁ q t T o hD hK hSp hF => ?_⟩
  obtain ⟨g₁, hside, hfit₁, hFR, hBR⟩ := seq_startRev (M := M) (D := D₁) (d := d) (c := c) hK.id hF
  -- the names of the state of the environment that goes on are known
  have hK₁ : Known E D₁ (Cfg.one T t (Tree.bind c d) p o) q :=
    hK.known (hs.supports.mono (Finset.coe_subset.2 hD))
  have hσ₂ : Supports (↑D₁ : Set 𝔸)
      ((((Cfg.one T t (Tree.bind c d) p o).dropThr t).dropTok t).withTbl Tbl.nil) :=
    Cfg.supports_withTbl (Cfg.supports_dropTok
      (Cfg.supports_dropThr hK₁.pool (Finset.mem_coe.2 hK.id)) (Finset.mem_coe.2 hK.id))
      Tbl.supports_nil
  have hg₁ : Supports (↑D₁ : Set 𝔸) g₁ := Cfg.supports_prod hσ₂
    (supports_iff_supp.2 (hK.env.supp_part (Finset.Subset.refl _) hK.state)) hside
  let x := ((((Cfg.one T t (Tree.bind c d) p o).dropThr t).dropTok t).withTbl Tbl.nil, g₁, q)
  let E' := E.resume M sem d fun _ => False
  have start : Start E' D₁ T t p o x :=
    ⟨hK.env.resume hW hM hE hI hsem hd (hsd.trans hD) (fun _ _ _ hf => hf), hK.id, hK.tbl, hK.part,
      hK.tok, supports_pair hσ₂ (supports_pair hg₁ hK.state)⟩
  have ple := h.pool E' D₁ x t T o hD start hSp hfit₁
  have hG := Sound.of_known hW (u := (D₁, _, q)) hK₁ hF
    (NoFault.free_iff_no_lFault.mp (hs.free E _ _ _ _ _ hD hK hSp hF))
  have hR := start_sound (hBR c) hG
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro σ' q' ⟨he, D', hr⟩
    obtain ⟨D'', hr'⟩ := sound_ends hW hM ple.base hR (hBR c') hr he
    exact ⟨he, D'', hr'⟩
  · rintro q' ⟨D', σ', hr⟩
    obtain ⟨⟨D'', σ'', q''⟩, hr', rfl⟩ :=
      sound_reach hW hM ple.base hR (hBR c') hr
    exact ⟨D'', σ'', hr'⟩
  · rintro q' ⟨D', σ', hr, hd'⟩
    -- beside `E`, which may halt at `q'`, renamed
    let H : E.Q → Prop := fun q₁ => ∃ π : FinPerm 𝔸, (∀ a ∈ D₁, π a = a) ∧ q₁ = π • q'
    have hH : ∀ π : FinPerm 𝔸, (∀ a ∈ D₁, π a = a) → ∀ q₁, H q₁ → H (π • q₁) := by
      rintro π hπ _ ⟨ρ, hρ, rfl⟩
      exact ⟨π * ρ, fun a ha => by
        rw [FinPerm.mul_apply, hρ a ha, hπ a ha], (mul_smul π ρ q').symm⟩
    have hHq' : H q' := ⟨1, fun _ _ => rfl, (one_smul _ q').symm⟩
    obtain ⟨b, hb, hr₀⟩ := halt_reach (H := H) hr hHq'
    have hd₀ : (sys M sem (E.halt H)).Div (D', σ', (q', true)) := halt_div true hd'
    obtain ⟨g₁h, hsideh, hfit₁h, hFRh, hBRh⟩ :=
      seq_startRev (M := M) (D := D₁) (E := E.halt H) (q := (q, b)) (d := d) (c := c) hK.id hF
    have hNh := hK.env.halt hH
    have hqb : Supports (X := (E.halt H).Q) (↑D₁ : Set 𝔸) (q, b) := fun π hπ =>
      Prod.ext (hK.state π hπ) rfl
    have hg₁h : Supports (↑D₁ : Set 𝔸) g₁h := Cfg.supports_prod hσ₂
      (supports_iff_supp.2 (hNh.supp_part (Finset.Subset.refl _) hqb)) hsideh
    have initial : Start (E.halt H) D₁ T t p o (q, b) :=
      ⟨hNh, hK.id, hK.tbl, hK.part, hK.tok, hqb⟩
    have halted := Sound.of_known hW (E := E.halt H) (u := (D₁, _, (q, b))) (initial.known (hs.supports.mono hD)) hF
      (NoFault.free_iff_no_lFault.mp (hs.free (E.halt H) D₁ (q, b) t T o hD initial hSp hF))
    obtain ⟨⟨D'', σ'', q''⟩, hr', hF', hd''⟩ := sound_div (E := E.halt H) hW hM
      (fun x => x.2 = true ∧ H x.1)
      (showsLeS_iff.1 h.shows ((E.halt H).resume M sem d _) D₁ _ t T o hD
        ⟨hNh.resume hW hM hE hI hsem hd (hsd.trans hD)
          (fun π hπ x hx => ⟨hx.1, hH π hπ _ hx.2⟩), hK.id, hK.tbl, hK.part,
          hK.tok, supports_pair hσ₂ (supports_pair hg₁h hqb)⟩ hSp hfit₁h)
      (start_sound (hBRh c) halted) (hBRh c')
      (fun _ _ _ _ _ hm => Bool.noConfusion hm.2.1)
      (fun x hx _ _ _ _ _ hm => Bool.noConfusion (hx.1.symm.trans hm.1))
      hr₀ ⟨rfl, hHq'⟩ hd₀
    obtain ⟨q₁, b₁⟩ := q''
    obtain ⟨rfl, π, hπ, rfl⟩ : b₁ = true ∧ H q₁ := hF'
    obtain ⟨_, hr'', rfl⟩ := (halt_sim H).reach
      (R := fun v u => u = (v.1, v.2.1, v.2.2.1)) rfl hr'
    exact DivAt.rename hE hsem (hK.known (hs'.supports.mono (Finset.coe_subset.2 hD))) hπ
      ⟨D'', σ'', hr'', (halt_sim H).div (R := fun v u => u = (v.1, v.2.1, v.2.2.1)) rfl hd''⟩
  · exact sound_infs hW hM ple.base hR (hBR c')
  · rintro _ rfl q' hit
    have kl := start.known (h.left.supports.mono hD)
    have kr := start.known (h.right.supports.mono hD)
    have fr := (fits_one_iff (c' := c')).mp hfit₁
    have sl := Sound.of_known hW (E := E') (u := (D₁, _, x)) kl hfit₁
      (NoFault.free_iff_no_lFault.mp (h.left.free E' D₁ x t T o hD start hSp hfit₁))
    have sr := Sound.of_known hW (E := E') (u := (D₁, _, x)) kr fr
      (NoFault.free_iff_no_lFault.mp (h.right.free E' D₁ x t T o hD start hSp fr))
    exact seq_dead hW hM hE hsem ple hR (hBR c') sl sr kr (hK.known (hs'.supports.mono hD))
      (hs'.free E D₁ q t T o hD hK hSp (fits_one_iff.mp hF)) hit

end Left

end SSA.Refinement.Context.Proofs
