module

public import Silmaril.SSA.Refinement.NoFault.Split.Thms

/-!
# The four original observations under replacement

Adapted from **Neel Krishnaswami**, *ssa-v2*, `lean/SSA/Thread/PoolReplace.lean`,
revised public port. The orbit and divergence arguments are his. The new
invariant implements `notes/concurrent/refinement.md` §4.11 (O1–O2),
revision `a2ebf544f396e3308a97fe978015623e04822480`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Refinement.NoFault.Proofs

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

section Core

variable {E : Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {D s : Finset 𝔸} {t : 𝔸}
  {T : Tbl 𝔸 W Fml} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
  {x : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q} {u u₂ : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {o : Option Fml}

private theorem stopped (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : ShowsLeS M sem Sp s c c' p) (hsD : s ⊆ D) (hN : E.Named D) (htD : t ∈ D)
    (hT : Supports (↑D : Set 𝔸) T) (hp : supp p ⊆ D) (hx : Supports (↑D : Set 𝔸) x)
    (ho : ∀ Q, o = some Q → supp Q ⊆ D)
    (hSp : StopOk sem Sp o) (hJ : JRel sem E u (D, Cfg.one T t c p o, x))
    (hD : u.1 = D)
    (hk : Known E u.1 u.2.1 u.2.2) (hf : Free M sem E u)
    (hJ₂ : JRel sem E u₂ (D, Cfg.one T t c' p o, x))
    (hfit : Fits sem (Cfg.one T t c p o) x.2.1) (F : E.Q → Prop)
    (hFπ : ∀ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) → ∀ q, F q → F (π • q))
    (hmk : ∀ q B N l q', ¬ E.move q B N l true q')
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hr : (sys M sem E).Reach u u') (hFu : F u'.2.2)
    (hd : (sys M sem E).Div u') :
    ∃ u₂', (sys M sem E).Reach u₂ u₂' ∧ F u₂'.2.2 ∧ (sys M sem E).Div u₂' := by
  obtain ⟨v', hr₁, hJ', hD', hG'⟩ := (NoFault.split_sim hW).reach
    ⟨hJ, hD, hk, hf⟩ hr
  have hd₁ : (W3 M sem E).joined.Div v' := (NoFault.split_sim hW).div
    ⟨hJ', hD', hG'⟩ hd
  have hFv' : F v'.2.2.2.2 := by
    cases hJ'
    exact hFu
  have hkeep := w3_keep (M := M) (sem := sem) F
  have hkeepS : ∀ s s', (W3 M sem E).joined.SReach s s' → F s.2.2.2.2 → F s'.2.2.2.2 := by
    intro s s' hs hF
    induction hs with
    | refl => exact hF
    | tail _ ht ih => exact hkeep _ _ ih ht
  have hnomark : ∀ s s', ¬ (W3 M sem E).m s true s' := fun s s' hm => by
    obtain ⟨B, N, l, hmE⟩ := w3_move hm
    exact hmk _ _ _ _ _ hmE
  have hstuck' : ∀ s acc s', F s.2.2.2.2 → ¬ (W3 M sem E).m s acc s' := fun s acc s' hF hm => by
    obtain ⟨B, N, l, hmE⟩ := w3_move hm
    exact hstuck _ hF _ _ _ _ _ hmE
  rcases Sys3.div_cases (fun v => F v.2.2.2.2) hd₁ with ⟨s', hs, hdiv⟩ | ⟨s', hs, hbot⟩ | hinf
  · -- the pool of `t` diverges
    have hFs := hkeepS _ _ hs hFv'
    obtain ⟨D₁, σ₁', x'⟩ := s'
    have hda : DivAt M sem (E.beside M sem F) D (Cfg.one T t c p o) x x' :=
      ⟨D₁, σ₁', reach_beside_iff.2 (hr₁.trans hs.reach), div_beside_iff.2 hdiv⟩
    obtain ⟨D₂, σ₁'', hr₂, hd₂⟩ := h.divAt (E.beside M sem F) D x t T o hsD
      ⟨hN.beside hW hM hE hI hsem hFπ, htD, hT, hp, ho, hx⟩ hSp hfit x' hda
    obtain ⟨u₂', hr₃, hJ₃⟩ := (merge_sim hW hM).reach (R := fun v u => JRel sem E u v) hJ₂
      (reach_beside_iff.1 hr₂)
    refine ⟨u₂', hr₃, ?_, (merge_sim hW hM).div (R := fun v u => JRel sem E u v) hJ₃
      (Sys3.div_joined_of_apart (div_beside_iff.1 hd₂))⟩
    cases hJ₃
    exact hFs
  · -- a thread beside it is at `⊥`
    have hFs := hkeepS _ _ hs hFv'
    obtain ⟨D₁, σ₁', x'⟩ := s'
    have hc : Covers M sem (E.beside M sem F) D (Cfg.one T t c p o) x x' :=
      ⟨D₁, σ₁', reach_beside_iff.2 (hr₁.trans hs.reach)⟩
    obtain ⟨D₂, σ₁'', hr₂⟩ := h.covers (E.beside M sem F) D x t T o hsD
      ⟨hN.beside hW hM hE hI hsem hFπ, htD, hT, hp, ho, hx⟩ hSp hfit x' hc
    obtain ⟨u₂', hr₃, hJ₃⟩ := (merge_sim hW hM).reach (R := fun v u => JRel sem E u v) hJ₂
      (reach_beside_iff.1 hr₂)
    refine ⟨u₂', hr₃, ?_, Sys.Div.of_bot ?_⟩
    · cases hJ₃
      exact hFs
    · cases hJ₃ with
      | mk hsp _ _ _ _ => exact hsp.atBot_iff.2 (Or.inr hbot)
  · -- the threads beside it step for ever
    have hi : ((W3 M sem E).apart fun v => F v.2.2.2.2).Inf v' :=
      Sys3.inf_apart_of_infB hkeep hFv' hinf
    have hi₀ : Infs M sem (E.beside M sem F) D (Cfg.one T t c p o) x :=
      inf_beside_iff.2 (Sys.Inf.of_reach (Sys3.reach_apart_iff.2 hr₁) hi)
    have hi₂ := inf_beside_iff.1 (h.infs (E.beside M sem F) D x t T o hsD
      ⟨hN.beside hW hM hE hI hsem hFπ, htD, hT, hp, ho, hx⟩ hSp hfit hi₀)
    obtain ⟨s₁, hr₂, hFs₁, hi₃⟩ := Sys3.inf_apart_reach hnomark hi₂
    have hd₃ : (W3 M sem E).joined.Div s₁ := Sys3.div_of_inf_apart hkeep hstuck' hFs₁ hi₃
    obtain ⟨u₂', hr₃, hJ₃⟩ := (merge_sim hW hM).reach (R := fun v u => JRel sem E u v) hJ₂ hr₂
    refine ⟨u₂', hr₃, ?_, (merge_sim hW hM).div (R := fun v u => JRel sem E u v) hJ₃ hd₃⟩
    cases hJ₃
    exact hFs₁

end Core

section Replace

variable {E : Pool.Env 𝔸 W Fml X} {D s : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {t : 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

variable [MulAction (FinPerm 𝔸) E.Q]

theorem replace_four (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : ShowsLeS M sem Sp s c c' p) (hsD : s ⊆ D) (ht : σ.pool.val t = some (c, p)) {q : E.Q}
    (hK : Known E D σ q) (hfit : Fits sem σ (E.part q))
    (hf : Free M sem E (D, σ, q)) (hc' : Supports (↑D : Set 𝔸) c') (hSp : StopOk sem Sp (σ.tok.val t)) :
    PoolLe M sem E D σ (σ.setThr t c' p) q := by
  obtain ⟨g₁, hside, hfit₁, hrest⟩ := replace_start ht hfit
  obtain ⟨htD, -, hp⟩ := Cfg.supports_thr hK.pool ht
  have hT : Supports (↑D : Set 𝔸) σ.toTbl := Cfg.supports_tbl hK.pool
  have hσ₂ : Supports (↑D : Set 𝔸) (((σ.dropThr t).dropTok t).withTbl Tbl.nil) :=
    Cfg.supports_withTbl (Cfg.supports_dropTok
      (Cfg.supports_dropThr hK.pool (Finset.mem_coe.2 htD)) (Finset.mem_coe.2 htD))
      Tbl.supports_nil
  have ho : ∀ Q, σ.tok.val t = some Q → supp Q ⊆ D := fun Q hQ =>
    (Cfg.supports_tok hK.pool hQ).2
  have hg₁ : Supports (↑D : Set 𝔸) g₁ := Cfg.supports_prod hσ₂
    (supports_iff_supp.2 (hK.env.supp_part (Finset.Subset.refl _) hK.state)) hside
  have hx : Supports (↑D : Set 𝔸) (((σ.dropThr t).dropTok t).withTbl Tbl.nil, g₁, q) :=
    supports_pair hσ₂ (supports_pair hg₁ hK.state)
  have hids' : (((σ.dropThr t).dropTok t).withTbl Tbl.nil).pool.dom ∪ (((σ.dropThr t).dropTok t).withTbl Tbl.nil).out.dom
      ⊆ D := Cfg.ids_subset hσ₂
  have hto : t ∉ σ.out.dom := by
    obtain ⟨z, hF⟩ := hfit
    exact fun hm => Finset.disjoint_left.1 hF.out (FMap.mem_dom_of_eq_some ht) hm
  have hJ : JRel sem E (D, σ, q)
      (D, Cfg.one σ.toTbl t c p (σ.tok.val t), (((σ.dropThr t).dropTok t).withTbl Tbl.nil, g₁, q)) :=
    JRel.mk (Split.start ht hto) hside hfit (Finset.Subset.refl _) hids'
  have hJ₂ : JRel sem E (D, σ.setThr t c' p, q)
      (D, Cfg.one σ.toTbl t c' p (σ.tok.val t), (((σ.dropThr t).dropTok t).withTbl Tbl.nil, g₁, q)) :=
    JRel.mk (hrest c').1 hside (hrest c').2 (Finset.Subset.refl _) hids'
  let B := E.beside M sem (fun _ => False)
  let y : B.Q := (((σ.dropThr t).dropTok t).withTbl Tbl.nil, g₁, q)
  have start : Start B D σ.toTbl t p (σ.tok.val t) y :=
    ⟨hK.env.beside hW hM hE hI hsem fun _ _ _ h => h, htD, hT, hp, ho, hx⟩
  have cmp := showsLeS_iff.mp h B D y t _ _ hsD start hSp hfit₁
  have fwd := NoFault.split_sim (M := M) (sem := sem) (E := E) hW
  have back := merge_sim (sem := sem) (E := E) hW hM
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro τ q' ⟨he, D', hr⟩
    obtain ⟨_, r, j, _⟩ := fwd.reach ⟨hJ, rfl, hK, hf⟩ hr
    cases j with
    | @mk _ B₁ _ ρ β g _ sp _ _ _ _ =>
      have empty : ρ.pool.dom = ∅ := Finset.subset_empty.mp (he ▸ sp.pool_sub_left)
      obtain ⟨_, _, r'⟩ := cmp.ends ρ (β, g, q') ⟨empty, B₁, reach_beside_iff.mpr r⟩
      obtain ⟨_, run, j'⟩ := back.reach hJ₂ (reach_beside_iff.mp r')
      cases j' with
      | mk sp' _ _ _ _ =>
        rw [sp'.func sp] at run
        exact ⟨he, _, run⟩
  · rintro q' ⟨_, _, hr⟩
    obtain ⟨_, r, j, _⟩ := fwd.reach ⟨hJ, rfl, hK, hf⟩ hr
    cases j with
    | @mk _ B₁ _ ρ β g _ _ _ _ _ _ =>
      obtain ⟨_, _, r'⟩ := cmp.covers (β, g, q') ⟨B₁, ρ, reach_beside_iff.mpr r⟩
      obtain ⟨_, run, j'⟩ := back.reach hJ₂ (reach_beside_iff.mp r')
      cases j' with
      | mk _ _ _ _ _ => exact ⟨_, _, run⟩
  · rintro q' ⟨D', σ', hr, hd⟩
    -- beside `E`, which may halt at `q'`, renamed
    let H : E.Q → Prop := fun q₁ => ∃ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) ∧ q₁ = π • q'
    have hH : ∀ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) → ∀ q₁, H q₁ → H (π • q₁) := by
      rintro π hπ _ ⟨ρ, hρ, rfl⟩
      exact ⟨π * ρ, fun a ha => by
        rw [FinPerm.mul_apply, hρ a ha, hπ a ha], (mul_smul π ρ q').symm⟩
    have hHq' : H q' := ⟨1, fun _ _ => rfl, (one_smul _ q').symm⟩
    obtain ⟨b, hb, hr₀⟩ := halt_reach (H := H) hr hHq'
    have hd₀ : (sys M sem (E.halt H)).Div (D', σ', (q', true)) := halt_div true hd
    have hJh : JRel sem (E.halt H) (D, σ, (q, b))
        (D, Cfg.one σ.toTbl t c p (σ.tok.val t), (((σ.dropThr t).dropTok t).withTbl Tbl.nil, g₁, (q, b))) :=
      JRel.mk (E := E.halt H) (q := (q, b)) (Split.start ht hto) hside hfit
        (Finset.Subset.refl _) hids'
    have hJh₂ : JRel sem (E.halt H) (D, σ.setThr t c' p, (q, b))
        (D, Cfg.one σ.toTbl t c' p (σ.tok.val t), (((σ.dropThr t).dropTok t).withTbl Tbl.nil, g₁, (q, b))) :=
      JRel.mk (E := E.halt H) (q := (q, b)) (hrest c').1 hside (hrest c').2
        (Finset.Subset.refl _) hids'
    have hqb : Supports (X := (E.halt H).Q) (↑D : Set 𝔸) (q, b) := fun π hπ =>
      Prod.ext (hK.state π hπ) rfl
    have hxh : Supports (↑D : Set 𝔸)
        ((((σ.dropThr t).dropTok t).withTbl Tbl.nil, g₁, (q, b)) :
          Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × (E.halt H).Q) :=
      supports_pair hσ₂ (supports_pair hg₁ hqb)
    obtain ⟨⟨D'', σ'', q''⟩, hr', hF', hd'⟩ := stopped (E := E.halt H) hW hM hE hI hsem h
      hsD (hK.env.halt hH) htD hT hp hxh ho hSp hJh rfl
      ⟨hK.env.halt hH, hK.pool, hqb⟩ (hf.halt H b) hJh₂ hfit₁
      (fun x => x.2 = true ∧ H x.1)
      (fun π hπ x hx => ⟨hx.1, hH π hπ _ hx.2⟩)
      (fun _ _ _ _ _ hm => Bool.noConfusion hm.2.1)
      (fun x hx _ _ _ _ _ hm => Bool.noConfusion (hx.1.symm.trans hm.1))
      hr₀ ⟨rfl, hHq'⟩ hd₀
    obtain ⟨q₁, b₁⟩ := q''
    obtain ⟨rfl, π, hπ, rfl⟩ : b₁ = true ∧ H q₁ := hF'
    obtain ⟨_, hr'', rfl⟩ := (halt_sim H).reach
      (R := fun v u => u = (v.1, v.2.1, v.2.2.1)) rfl hr'
    exact DivAt.rename hE hsem
      (hK.setThr ht hc') hπ
      ⟨D'', σ'', hr'', (halt_sim H).div (R := fun v u => u = (v.1, v.2.1, v.2.2.1)) rfl hd'⟩
  · intro hi
    have split := fwd.inf ⟨hJ, rfl, hK, hf⟩ hi
    have matched := cmp.infs (inf_beside_iff.mpr (Sys3.inf_apart_false_iff.mpr split))
    exact back.inf hJ₂ (Sys3.inf_apart_false_iff.mp (inf_beside_iff.mp matched))

end Replace

end SSA.Refinement.NoFault.Proofs
