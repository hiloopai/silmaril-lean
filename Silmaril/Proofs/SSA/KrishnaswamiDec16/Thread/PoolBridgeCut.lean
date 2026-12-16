module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolBridgeCut.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolBridge.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolBridgeCut.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

universe u

namespace SSA

open Nom SepAlg Machine

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

section Shows

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸} {D : Finset 𝔸}
  {σ : Cfg 𝔸 S W Fml X} {q : E.Q} {c : Tree (thrSigF 𝔸 Fml S).R X} {h : W} {k : Tok 𝔸 Fml}
  {z₀ : Part 𝔸 W Fml}

theorem proof_exits_segSys (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E D σ q) (ht : σ.pool.val t = some (c, (h, k)))
    (hF₀ : FitsAt sem (σ.hole t k) (E.part q) z₀) (hf : ∃ w, Join h z₀.1 w)
    {B N : Finset 𝔸} {e : Tree.End 𝔸 Fml S X} {h₁ : W} {σ₀ : Cfg 𝔸 S W Fml X} {q₁ : E.Q}
    {z₁ : Part 𝔸 W Fml}
    (hx : M.AExits (E.seg S sem) D (Tree.cut c) h (σ.hole t k, q, z₀) B N e h₁ (σ₀, q₁, z₁)) :
    ∃ (σ₁ : Cfg 𝔸 S W Fml X) (c₁ : Tree (thrSigF 𝔸 Fml S).R X) (k₁ : Tok 𝔸 Fml)
      (π : FinPerm 𝔸) (Dp : Finset 𝔸), σ₁.pool.val t = some (c₁, (h₁, k₁)) ∧
        Tree.cut c₁ = Tree.ret e ∧ σ₁.hole t k₁ = σ₀ ∧ Known E (D ∪ B ∪ N) σ₁ q₁ ∧
        (∀ a ∈ D, π a = a) ∧ (segSys M sem E t).Reach (D, σ, q) (Dp, π • σ₁, π • q₁) := by
  obtain ⟨⟨Dp, σu, qu⟩, hu, σ₁, q₁', π, -, hK₁, ⟨c₁, k₁, z₁', ht₁, ec, es, -⟩, -, hπ, eu⟩ :=
    (along_segD16 (t := t) hW hE hI hsem hK.env (Cfg.supports_thr hK.pool ht).1).reach
      (alongRel_start hK ht hF₀ hf) hx.runs.reach
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eu
  obtain ⟨rfl, e2⟩ := Prod.mk.inj es
  obtain ⟨rfl, -⟩ := Prod.mk.inj e2
  exact ⟨σ₁, c₁, k₁, π, Dp, ht₁, ec.symm, rfl, hK₁, hπ, hu⟩

theorem proof_divAt_segSys (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E D σ q) (ht : σ.pool.val t = some (c, (h, k)))
    (hF₀ : FitsAt sem (σ.hole t k) (E.part q) z₀) (hf : ∃ w, Join h z₀.1 w)
    {σ₀ : Cfg 𝔸 S W Fml X} {q₁ : E.Q} {z₁ : Part 𝔸 W Fml}
    (hx : M.ADivAt (E.seg S sem) D (Tree.cut c) h (σ.hole t k, q, z₀) (σ₀, q₁, z₁)) :
    ∃ (π : FinPerm 𝔸) (Dp : Finset 𝔸) (σ₁ : Cfg 𝔸 S W Fml X), (∀ a ∈ D, π a = a) ∧
      (segSys M sem E t).Reach (D, σ, q) (Dp, σ₁, π • q₁) ∧
        (segSys M sem E t).Div (Dp, σ₁, π • q₁) := by
  obtain ⟨D₂, c₂, h₂, hr, hd⟩ := hx
  have hsim := along_segD16 (t := t) hW hE hI hsem hK.env (Cfg.supports_thr hK.pool ht).1
  obtain ⟨⟨Dp, σu, qu⟩, hu, hR⟩ := hsim.reach (alongRel_start hK ht hF₀ hf) hr
  have hd' := hsim.div hR hd
  obtain ⟨σ₁, q₁', π, -, -, ⟨c₁, k₁, z₁', -, -, es, -⟩, -, hπ, eu⟩ := hR
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eu
  obtain ⟨-, e2⟩ := Prod.mk.inj es
  obtain ⟨rfl, -⟩ := Prod.mk.inj e2
  exact ⟨π, Dp, _, hπ, hu, hd'⟩

theorem proof_infs_segSys (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E D σ q) (ht : σ.pool.val t = some (c, (h, k)))
    (hF₀ : FitsAt sem (σ.hole t k) (E.part q) z₀) (hf : ∃ w, Join h z₀.1 w)
    (hx : M.AInfs (E.seg S sem) D (Tree.cut c) h (σ.hole t k, q, z₀)) :
    (segSys M sem E t).Inf (D, σ, q) :=
  (along_segD16 (t := t) hW hE hI hsem hK.env (Cfg.supports_thr hK.pool ht).1).inf
    (alongRel_start hK ht hF₀ hf) hx

end Shows

section Same

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸} {D : Finset 𝔸}
  {σ σ' : Cfg 𝔸 S W Fml X} {q : E.Q} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {h : W} {k : Tok 𝔸 Fml}
  {z₀ : Part 𝔸 W Fml}

theorem proof_div_in_seg (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E D σ q) (ht : σ.pool.val t = some (c, (h, k)))
    (hK' : Known E D σ' q) (ht' : σ'.pool.val t = some (c', (h, k)))
    (hh : σ'.hole t k = σ.hole t k) (hF₀ : FitsAt sem (σ.hole t k) (E.part q) z₀)
    (hf : ∃ w, Join h z₀.1 w)
    (hdiv : ∀ s₁, M.ADivAt (E.seg S sem) D (Tree.cut c) h (σ.hole t k, q, z₀) s₁ →
      M.ADivAt (E.seg S sem) D (Tree.cut c') h (σ.hole t k, q, z₀) s₁)
    {D₁ : Finset 𝔸} {σ₁ : Cfg 𝔸 S W Fml X} {q₁ : E.Q}
    (hseg : (segSys M sem E t).Reach (D, σ, q) (D₁, σ₁, q₁))
    (hd : (segSys M sem E t).Div (D₁, σ₁, q₁)) :
    ∃ (π : FinPerm 𝔸) (Dp : Finset 𝔸) (σ₁' : Cfg 𝔸 S W Fml X), (∀ a ∈ D, π a = a) ∧
      (segSys M sem E t).Reach (D, σ', q) (Dp, σ₁', π • q₁) ∧
        (segSys M sem E t).Div (Dp, σ₁', π • q₁) := by
  have hF₀' : FitsAt sem (σ'.hole t k) (E.part q) z₀ := by rw [hh]; exact hF₀
  obtain ⟨σ₀, z₁, hx⟩ := seg_divAt hW hK ht hF₀ hseg hd
  have hx' := hdiv _ hx
  rw [← hh] at hx'
  exact proof_divAt_segSys hW hE hI hsem hK' ht' hF₀' hf hx'

theorem proof_inf_in_seg (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E D σ q) (ht : σ.pool.val t = some (c, (h, k)))
    (hK' : Known E D σ' q) (ht' : σ'.pool.val t = some (c', (h, k)))
    (hh : σ'.hole t k = σ.hole t k) (hF₀ : FitsAt sem (σ.hole t k) (E.part q) z₀)
    (hf : ∃ w, Join h z₀.1 w)
    (hinf : M.AInfs (E.seg S sem) D (Tree.cut c) h (σ.hole t k, q, z₀) →
      M.AInfs (E.seg S sem) D (Tree.cut c') h (σ.hole t k, q, z₀))
    (hi : (segSys M sem E t).Inf (D, σ, q)) : (segSys M sem E t).Inf (D, σ', q) := by
  have hF₀' : FitsAt sem (σ'.hole t k) (E.part q) z₀ := by rw [hh]; exact hF₀
  have hx := hinf (seg_infs hW hK ht hF₀ hi)
  rw [← hh] at hx
  exact proof_infs_segSys hW hE hI hsem hK' ht' hF₀' hf hx

theorem proof_end_rel_seg (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {ρ : Finset 𝔸 → Tree.End 𝔸 Fml S X → Tree.End 𝔸 Fml S X → W → Prop}
    (hK : Known E D σ q) (ht : σ.pool.val t = some (c, (h, k)))
    (hK' : Known E D σ' q) (ht' : σ'.pool.val t = some (c', (h, k)))
    (hh : σ'.hole t k = σ.hole t k) (hF₀ : FitsAt sem (σ.hole t k) (E.part q) z₀)
    (hf : ∃ w, Join h z₀.1 w)
    (hex : ∀ (B N : Finset 𝔸) (e : Tree.End 𝔸 Fml S X) (h₁ : W) (s₁ : (E.seg S sem).Q),
      M.AExits (E.seg S sem) D (Tree.cut c) h (σ.hole t k, q, z₀) B N e h₁ s₁ →
      ∀ F : Finset 𝔸, ∃ (B' : Finset 𝔸) (e' : Tree.End 𝔸 Fml S X),
        M.AExits (E.seg S sem) D (Tree.cut c') h (σ.hole t k, q, z₀) B' N e' h₁ s₁ ∧
          Disjoint (B' \ B) F ∧ ρ (D ∪ N ∪ (B ∪ B')) e e' h₁)
    {D₁ : Finset 𝔸} {σ₁ : Cfg 𝔸 S W Fml X} {q₁ : E.Q}
    (hr : (segSys M sem E t).Reach (D, σ, q) (D₁, σ₁, q₁))
    {c₁ : Tree (thrSigF 𝔸 Fml S).R X} {p₁ : Part 𝔸 W Fml} {e : Tree.End 𝔸 Fml S X}
    (ht₁ : σ₁.pool.val t = some (c₁, p₁)) (he : Tree.cut c₁ = Tree.ret e) (F : Finset 𝔸) :
    ∃ (B B' N : Finset 𝔸) (e' : Tree.End 𝔸 Fml S X) (c₁' : Tree (thrSigF 𝔸 Fml S).R X)
      (π : FinPerm 𝔸) (Dp : Finset 𝔸), D ∪ B ∪ N ⊆ D₁ ∧ Disjoint (B' \ B) F ∧
        ρ (D ∪ N ∪ (B ∪ B')) e e' p₁.1 ∧ Tree.cut c₁' = Tree.ret e' ∧ Known E D₁ σ₁ q₁ ∧
        Known E (D ∪ B' ∪ N) (σ₁.setThr t c₁' p₁) q₁ ∧ (∀ a ∈ D, π a = a) ∧
        (segSys M sem E t).Reach (D, σ', q) (Dp, π • σ₁.setThr t c₁' p₁, π • q₁) := by
  obtain ⟨B, N, z₁, hx, hsub, hK₁, -⟩ := seg_exits hW hK ht hF₀ hr ht₁ he
  have hF₀' : FitsAt sem (σ'.hole t k) (E.part q) z₀ := by rw [hh]; exact hF₀
  obtain ⟨B', e', hx', hd, hρ⟩ := hex B N e p₁.1 _ hx F
  rw [← hh] at hx'
  obtain ⟨σ₂, c₂, k₂, π, Dp, ht₂, hc₂, hh₂, hK₂, hπ, hreach⟩ :=
    proof_exits_segSys hW hE hI hsem hK' ht' hF₀' hf hx'
  obtain rfl : σ₂ = σ₁.setThr t c₂ p₁ :=
    Cfg.eq_of_hole (k' := p₁.2) (hh₂.trans (Cfg.hole_setThr σ₁ t p₁.2 c₂ p₁).symm) ht₂
      (FMap.val_insert_self _ _ _)
  exact ⟨B, B', N, e', c₂, π, Dp, hsub, hd, hρ, hc₂, hK₁, hK₂, hπ, hreach⟩

end Same

end Pool

end SSA
