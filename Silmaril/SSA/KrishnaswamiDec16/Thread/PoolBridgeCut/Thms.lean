module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolBridgeCut.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolBridge.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Thread.PoolBridgeCut

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolBridgeCut.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg Machine

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

/-! ## What the pool shows in the first segment, and what the first segment shows -/

section Shows

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸} {D : Finset 𝔸}
  {σ : Cfg 𝔸 S W Fml X} {q : E.Q} {c : Tree (thrSigF 𝔸 Fml S).R X} {h : W} {k : Tok 𝔸 Fml}
  {z₀ : Part 𝔸 W Fml}

/-- **The end of the first segment, to the pool.**  A run of the first segment beside `E.seg` that
exits at `e` is, renamed, a run of the pool to a pool in which `t` is at the end `e`, with the state
of the exit, and which is the pool of the exit but for the hole.  In the run `t` stays in its first
segment.  The renaming fixes the names known at the start. -/
theorem exits_segSys (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E D σ q) (ht : σ.pool.val t = some (c, (h, k)))
    (hF₀ : FitsAt sem (σ.hole t k) (E.part q) z₀) (hf : ∃ w, Join h z₀.1 w)
    {B N : Finset 𝔸} {e : Tree.End 𝔸 Fml S X} {h₁ : W} {σ₀ : Cfg 𝔸 S W Fml X} {q₁ : E.Q}
    {z₁ : Part 𝔸 W Fml}
    (hx : M.AExits (E.seg S sem) D (Tree.cut c) h (σ.hole t k, q, z₀) B N e h₁ (σ₀, q₁, z₁)) :
    ∃ (σ₁ : Cfg 𝔸 S W Fml X) (c₁ : Tree (thrSigF 𝔸 Fml S).R X) (k₁ : Tok 𝔸 Fml)
      (π : FinPerm 𝔸) (Dp : Finset 𝔸), σ₁.pool.val t = some (c₁, (h₁, k₁)) ∧
        Tree.cut c₁ = Tree.ret e ∧ σ₁.hole t k₁ = σ₀ ∧ Known E (D ∪ B ∪ N) σ₁ q₁ ∧
        (∀ a ∈ D, π a = a) ∧ (segSys M sem E t).Reach (D, σ, q) (Dp, π • σ₁, π • q₁) :=
  proof_exits_segSys hW hE hI hsem hK ht hF₀ hf hx

/-- **A divergence of the first segment, to the pool.**  The pool comes, with `t` in its first
segment, to the state of `E` renamed, and diverges there with `t` in its first segment.  The
renaming fixes the names known at the start. -/
theorem divAt_segSys (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E D σ q) (ht : σ.pool.val t = some (c, (h, k)))
    (hF₀ : FitsAt sem (σ.hole t k) (E.part q) z₀) (hf : ∃ w, Join h z₀.1 w)
    {σ₀ : Cfg 𝔸 S W Fml X} {q₁ : E.Q} {z₁ : Part 𝔸 W Fml}
    (hx : M.ADivAt (E.seg S sem) D (Tree.cut c) h (σ.hole t k, q, z₀) (σ₀, q₁, z₁)) :
    ∃ (π : FinPerm 𝔸) (Dp : Finset 𝔸) (σ₁ : Cfg 𝔸 S W Fml X), (∀ a ∈ D, π a = a) ∧
      (segSys M sem E t).Reach (D, σ, q) (Dp, σ₁, π • q₁) ∧
        (segSys M sem E t).Div (Dp, σ₁, π • q₁) :=
  proof_divAt_segSys hW hE hI hsem hK ht hF₀ hf hx

/-- **Infinitely many marked moves of the first segment, to the pool**, with `t` in its first
segment. -/
theorem infs_segSys (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E D σ q) (ht : σ.pool.val t = some (c, (h, k)))
    (hF₀ : FitsAt sem (σ.hole t k) (E.part q) z₀) (hf : ∃ w, Join h z₀.1 w)
    (hx : M.AInfs (E.seg S sem) D (Tree.cut c) h (σ.hole t k, q, z₀)) :
    (segSys M sem E t).Inf (D, σ, q) :=
  proof_infs_segSys hW hE hI hsem hK ht hF₀ hf hx

end Shows

/-! ## The same first segment -/

section Same

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸} {D : Finset 𝔸}
  {σ σ' : Cfg 𝔸 S W Fml X} {q : E.Q} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {h : W} {k : Tok 𝔸 Fml}
  {z₀ : Part 𝔸 W Fml}

/-- **A divergence in the first segment, in the first segment.**  If the first segment of `c'`
diverges beside `E.seg` where that of `c` does, then where the pool of `c` diverges with `t` in its
first segment, the pool of `c'` comes to the state of `E` renamed and diverges there, with `t` in
its first segment.  The renaming fixes the names known at the start. -/
theorem div_in_seg (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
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
        (segSys M sem E t).Div (Dp, σ₁', π • q₁) :=
  proof_div_in_seg hW hE hI hsem hK ht hK' ht' hh hF₀ hf hdiv hseg hd

/-- **Infinitely many marked moves in the first segment, in the first segment.** -/
theorem inf_in_seg (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E D σ q) (ht : σ.pool.val t = some (c, (h, k)))
    (hK' : Known E D σ' q) (ht' : σ'.pool.val t = some (c', (h, k)))
    (hh : σ'.hole t k = σ.hole t k) (hF₀ : FitsAt sem (σ.hole t k) (E.part q) z₀)
    (hf : ∃ w, Join h z₀.1 w)
    (hinf : M.AInfs (E.seg S sem) D (Tree.cut c) h (σ.hole t k, q, z₀) →
      M.AInfs (E.seg S sem) D (Tree.cut c') h (σ.hole t k, q, z₀))
    (hi : (segSys M sem E t).Inf (D, σ, q)) : (segSys M sem E t).Inf (D, σ', q) :=
  proof_inf_in_seg hW hE hI hsem hK ht hK' ht' hh hF₀ hf hinf hi

/-- **The end of the first segment, with related ends.**  If each exit of the first segment of `c`
beside `E.seg` has an exit of that of `c'`, at the same state and with the same part, with an end
related by `ρ`, then where the pool of `c` has `t` at an end `e` of its first segment, the pool of
`c'` comes, renamed, to the same pool with `t` at an end related to `e`.  The names that the run of
`c'` made and that of `c` did not are apart from any finite set `F`, and the renaming fixes the
names known at the start.  In the run of `c'` the thread stays in its first segment.  This is the
first segment of (P7), for any relation on ends. -/
theorem end_rel_seg (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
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
        (segSys M sem E t).Reach (D, σ', q) (Dp, π • σ₁.setThr t c₁' p₁, π • q₁) :=
  proof_end_rel_seg hW hE hI hsem hK ht hK' ht' hh hF₀ hf hex hr ht₁ he F

end Same

end Pool

end SSA
