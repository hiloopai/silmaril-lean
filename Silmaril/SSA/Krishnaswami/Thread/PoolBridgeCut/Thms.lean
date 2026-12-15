module

public import Silmaril.SSA.Krishnaswami.Thread.PoolBridgeCut.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PoolBridgeCut

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolBridgeCut.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg Machine

open scoped Pointwise ProdAlg

namespace Tree

variable {𝔸 : Type u} [DecidableEq 𝔸] {Fml : Type u} [Nominal 𝔸 Fml] {S : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {X : Type u} [Nominal 𝔸 X]

/-- A tree with a finite support whose first segment is an end is the tree of the end: the result,
or the tree at the thread node. -/
theorem cut_eq_ret {c : Tree (thrSigF 𝔸 Fml S).R X} {e : End 𝔸 Fml S X} {s : Finset 𝔸}
    (hs : Supports (↑s : Set 𝔸) c) (h : cut c = ret e) : c = Sum.elim ret (fun f => f.1) e :=
  proof_cut_eq_ret hs h

/-- Two trees with a finite support whose first segments are the same end are the same. -/
theorem cut_ret_inj {c c' : Tree (thrSigF 𝔸 Fml S).R X} {e : End 𝔸 Fml S X} {s s' : Finset 𝔸}
    (hs : Supports (↑s : Set 𝔸) c) (hs' : Supports (↑s' : Set 𝔸) c') (h : cut c = ret e)
    (h' : cut c' = ret e) : c = c' :=
  proof_cut_ret_inj hs hs' h h'

end Tree

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

omit [Infinite 𝔸] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X] in
/-- Two pools with the same hole at `t`, and the same tree and state at `t`, are the same. -/
theorem Cfg.eq_of_hole {σ σ' : Cfg 𝔸 S W Fml X} {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {h : W}
    {k k' : Tok 𝔸 Fml} (hh : σ.hole t k = σ'.hole t k') (ht : σ.pool.val t = some (c, (h, k)))
    (ht' : σ'.pool.val t = some (c, (h, k'))) : σ = σ' :=
  Cfg.proof_eq_of_hole hh ht ht'

section Runs

variable {E : Env 𝔸 W Fml X} {t : 𝔸}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A move of the environment leaves the threads. -/
theorem move_pool {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {acc : Bool}
    (h : (sys M sem E).move u acc u') : u'.2.1.pool = u.2.1.pool :=
  proof_move_pool h

/-- A step of a pool of the one thread `t` that is not at an end of its first segment is a step of
the first segment. -/
theorem step_seg {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hs : (sys M sem E).step u u')
    (h1 : u.2.1.pool.dom = {t}) (hne : ¬ u.2.1.AtEnd t) :
    (segSys M sem E t).step u u' ∧ u'.2.1.pool.dom = {t} :=
  proof_step_seg hs h1 hne

/-- A finite run of a pool of one thread stays in the first segment, or comes to an end of it and
goes on from there. -/
theorem reach_seg {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : (sys M sem E).Reach u u')
    (h1 : u.2.1.pool.dom = {t}) :
    ((segSys M sem E t).Reach u u' ∧ u'.2.1.pool.dom = {t}) ∨
      ∃ u₁, (segSys M sem E t).Reach u u₁ ∧ u₁.2.1.AtEnd t ∧ (sys M sem E).Reach u₁ u' :=
  proof_reach_seg h h1

/-- A pool of one thread that goes on for ever with no move of `E` does so in the first segment, or
comes to an end of it with no move of `E`, and goes on for ever from there. -/
theorem div_seg {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : (sys M sem E).Div u)
    (h1 : u.2.1.pool.dom = {t}) :
    (segSys M sem E t).Div u ∨
      ∃ u₁, (segSys M sem E t).Reach u u₁ ∧ u₁.2.2 = u.2.2 ∧ u₁.2.1.AtEnd t ∧
        (sys M sem E).Div u₁ :=
  proof_div_seg h h1

/-- A pool of one thread with infinitely many marked moves of `E` has them in the first segment, or
comes to an end of it and has them from there. -/
theorem inf_seg {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : (sys M sem E).Inf u)
    (h1 : u.2.1.pool.dom = {t}) :
    (segSys M sem E t).Inf u ∨
      ∃ u₁, (segSys M sem E t).Reach u u₁ ∧ u₁.2.1.AtEnd t ∧ (sys M sem E).Inf u₁ :=
  proof_inf_seg h h1

end Runs

/-! ## A pool that has come to a state of another run -/

section Catch

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]

/-- A pool at a state of another run, renamed, comes to each state that the other run comes to,
renamed.  The renamings fix `D₀`. -/
theorem catch_reach (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D₀ : Finset 𝔸} (hN : E.Named D₀) {u₁ u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    {Dp : Finset 𝔸} {π : FinPerm 𝔸} (hD₀ : D₀ ⊆ u₁.1) (hK : Known E u₁.1 u₁.2.1 u₁.2.2)
    (hπ : ∀ a ∈ D₀, π a = a) (h : (sys M sem E).Reach u₁ u) :
    ∃ (π' : FinPerm 𝔸) (Dp' : Finset 𝔸), (∀ a ∈ D₀, π' a = a) ∧ D₀ ⊆ u.1 ∧
      Known E u.1 u.2.1 u.2.2 ∧
      (sys M sem E).Reach (Dp, π • u₁.2.1, π • u₁.2.2) (Dp', π' • u.2.1, π' • u.2.2) :=
  proof_catch_reach hW hE hsem hN hD₀ hK hπ h

/-- A pool at a state of another run, renamed, goes on for ever with no move of `E` if the other
does. -/
theorem catch_div (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D₀ : Finset 𝔸} (hN : E.Named D₀) {u₁ : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    {Dp : Finset 𝔸} {π : FinPerm 𝔸} (hD₀ : D₀ ⊆ u₁.1) (hK : Known E u₁.1 u₁.2.1 u₁.2.2)
    (hπ : ∀ a ∈ D₀, π a = a) (h : (sys M sem E).Div u₁) :
    (sys M sem E).Div (Dp, π • u₁.2.1, π • u₁.2.2) :=
  proof_catch_div hW hE hsem hN hD₀ hK hπ h

/-- A pool at a state of another run, renamed, has infinitely many marked moves of `E` if the other
has. -/
theorem catch_inf (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D₀ : Finset 𝔸} (hN : E.Named D₀) {u₁ : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    {Dp : Finset 𝔸} {π : FinPerm 𝔸} (hD₀ : D₀ ⊆ u₁.1) (hK : Known E u₁.1 u₁.2.1 u₁.2.2)
    (hπ : ∀ a ∈ D₀, π a = a) (h : (sys M sem E).Inf u₁) :
    (sys M sem E).Inf (Dp, π • u₁.2.1, π • u₁.2.2) :=
  proof_catch_inf hW hE hsem hN hD₀ hK hπ h

end Catch

/-! ## What the pool shows in the first segment, and what the first segment shows -/

section Shows

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸} {D : Finset 𝔸}
  {σ : Cfg 𝔸 S W Fml X} {q : E.Q} {c : Tree (thrSigF 𝔸 Fml S).R X} {h : W} {k : Tok 𝔸 Fml}
  {z₀ : Part 𝔸 W Fml}

/-- The names of the state of `E.seg` at the start are known. -/
theorem Known.seg_state (hK : Known E D σ q) (ht : σ.pool.val t = some (c, (h, k)))
    (hF₀ : FitsAt sem (σ.hole t k) (E.part q) z₀) :
    Supports (↑D : Set 𝔸) ((σ.hole t k, q, z₀) : (E.seg S sem).Q) :=
  Known.proof_seg_state hK ht hF₀

/-- The first segment beside `E.seg` at the start, with its names known. -/
theorem Known.seg
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E D σ q) (ht : σ.pool.val t = some (c, (h, k)))
    (hF₀ : FitsAt sem (σ.hole t k) (E.part q) z₀) :
    AKnown (S := S) (E.seg S sem) D (Tree.cut c) h (σ.hole t k, q, z₀) :=
  Known.proof_seg hsem hK ht hF₀

/-- **The end of the first segment, from the pool.**  A run of the pool in which `t` stays in its
first segment, to an end `e` of it, is a run of the first segment beside `E.seg` that exits at `e`,
with the state of the part of `t`, at the pool with a hole. -/
theorem seg_exits (hW : NomSepAlg.W1 𝔸 W) (hK : Known E D σ q)
    (ht : σ.pool.val t = some (c, (h, k))) (hF₀ : FitsAt sem (σ.hole t k) (E.part q) z₀)
    {D₁ : Finset 𝔸} {σ₁ : Cfg 𝔸 S W Fml X} {q₁ : E.Q}
    (hr : (segSys M sem E t).Reach (D, σ, q) (D₁, σ₁, q₁))
    {c₁ : Tree (thrSigF 𝔸 Fml S).R X} {p₁ : Part 𝔸 W Fml} {e : Tree.End 𝔸 Fml S X}
    (ht₁ : σ₁.pool.val t = some (c₁, p₁)) (he : Tree.cut c₁ = Tree.ret e) :
    ∃ (B N : Finset 𝔸) (z₁ : Part 𝔸 W Fml),
      M.AExits (E.seg S sem) D (Tree.cut c) h (σ.hole t k, q, z₀) B N e p₁.1
        (σ₁.hole t p₁.2, q₁, z₁) ∧
      D ∪ B ∪ N ⊆ D₁ ∧ Known E D₁ σ₁ q₁ ∧ FitsAt sem (σ₁.hole t p₁.2) (E.part q₁) z₁ :=
  proof_seg_exits hW hK ht hF₀ hr ht₁ he

/-- **A finite run in the first segment, from the pool.** -/
theorem seg_covers (hW : NomSepAlg.W1 𝔸 W) (hK : Known E D σ q)
    (ht : σ.pool.val t = some (c, (h, k))) (hF₀ : FitsAt sem (σ.hole t k) (E.part q) z₀)
    {D₁ : Finset 𝔸} {σ₁ : Cfg 𝔸 S W Fml X} {q₁ : E.Q}
    (hr : (segSys M sem E t).Reach (D, σ, q) (D₁, σ₁, q₁)) :
    ∃ (σ₀ : Cfg 𝔸 S W Fml X) (z₁ : Part 𝔸 W Fml),
      M.ACovers (E.seg S sem) D (Tree.cut c) h (σ.hole t k, q, z₀) (σ₀, q₁, z₁) :=
  proof_seg_covers hW hK ht hF₀ hr

/-- **A divergence in the first segment, from the pool.** -/
theorem seg_divAt (hW : NomSepAlg.W1 𝔸 W) (hK : Known E D σ q)
    (ht : σ.pool.val t = some (c, (h, k))) (hF₀ : FitsAt sem (σ.hole t k) (E.part q) z₀)
    {D₁ : Finset 𝔸} {σ₁ : Cfg 𝔸 S W Fml X} {q₁ : E.Q}
    (hr : (segSys M sem E t).Reach (D, σ, q) (D₁, σ₁, q₁))
    (hd : (segSys M sem E t).Div (D₁, σ₁, q₁)) :
    ∃ (σ₀ : Cfg 𝔸 S W Fml X) (z₁ : Part 𝔸 W Fml),
      M.ADivAt (E.seg S sem) D (Tree.cut c) h (σ.hole t k, q, z₀) (σ₀, q₁, z₁) :=
  proof_seg_divAt hW hK ht hF₀ hr hd

/-- **Infinitely many marked moves in the first segment, from the pool.** -/
theorem seg_infs (hW : NomSepAlg.W1 𝔸 W) (hK : Known E D σ q)
    (ht : σ.pool.val t = some (c, (h, k))) (hF₀ : FitsAt sem (σ.hole t k) (E.part q) z₀)
    (hi : (segSys M sem E t).Inf (D, σ, q)) :
    M.AInfs (E.seg S sem) D (Tree.cut c) h (σ.hole t k, q, z₀) :=
  proof_seg_infs hW hK ht hF₀ hi

/-- The first segment beside `E.seg` at the start, and the pool. -/
theorem alongRel_start (hK : Known E D σ q) (ht : σ.pool.val t = some (c, (h, k)))
    (hF₀ : FitsAt sem (σ.hole t k) (E.part q) z₀) (hf : ∃ w, Join h z₀.1 w) :
    AlongRel sem E t D (D, Tree.cut c, h, (σ.hole t k, q, z₀)) (D, σ, q) :=
  proof_alongRel_start hK ht hF₀ hf

/-- **The end of the first segment, to the pool.**  A run of the first segment beside `E.seg` that
exits at `e` is, renamed, a run of the pool to a pool in which `t` is at the end `e`, with the state
of the exit, and which is the pool of the exit but for the hole.  The renaming fixes the names
known at the start. -/
theorem exits_seg (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E D σ q) (ht : σ.pool.val t = some (c, (h, k)))
    (hF₀ : FitsAt sem (σ.hole t k) (E.part q) z₀) (hf : ∃ w, Join h z₀.1 w)
    {B N : Finset 𝔸} {e : Tree.End 𝔸 Fml S X} {h₁ : W} {σ₀ : Cfg 𝔸 S W Fml X} {q₁ : E.Q}
    {z₁ : Part 𝔸 W Fml}
    (hx : M.AExits (E.seg S sem) D (Tree.cut c) h (σ.hole t k, q, z₀) B N e h₁ (σ₀, q₁, z₁)) :
    ∃ (σ₁ : Cfg 𝔸 S W Fml X) (c₁ : Tree (thrSigF 𝔸 Fml S).R X) (k₁ : Tok 𝔸 Fml)
      (π : FinPerm 𝔸) (Dp : Finset 𝔸), σ₁.pool.val t = some (c₁, (h₁, k₁)) ∧
        Tree.cut c₁ = Tree.ret e ∧ σ₁.hole t k₁ = σ₀ ∧ Known E (D ∪ B ∪ N) σ₁ q₁ ∧
        (∀ a ∈ D, π a = a) ∧ (sys M sem E).Reach (D, σ, q) (Dp, π • σ₁, π • q₁) :=
  proof_exits_seg hW hE hI hsem hK ht hF₀ hf hx

/-- **A finite run of the first segment, to the pool.** -/
theorem covers_seg (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E D σ q) (ht : σ.pool.val t = some (c, (h, k)))
    (hF₀ : FitsAt sem (σ.hole t k) (E.part q) z₀) (hf : ∃ w, Join h z₀.1 w)
    {σ₀ : Cfg 𝔸 S W Fml X} {q₁ : E.Q} {z₁ : Part 𝔸 W Fml}
    (hx : M.ACovers (E.seg S sem) D (Tree.cut c) h (σ.hole t k, q, z₀) (σ₀, q₁, z₁)) :
    Covers M sem E D σ q q₁ :=
  proof_covers_seg hW hE hI hsem hK ht hF₀ hf hx

/-- **A divergence of the first segment, to the pool.** -/
theorem divAt_seg (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E D σ q) (ht : σ.pool.val t = some (c, (h, k)))
    (hF₀ : FitsAt sem (σ.hole t k) (E.part q) z₀) (hf : ∃ w, Join h z₀.1 w)
    {σ₀ : Cfg 𝔸 S W Fml X} {q₁ : E.Q} {z₁ : Part 𝔸 W Fml}
    (hx : M.ADivAt (E.seg S sem) D (Tree.cut c) h (σ.hole t k, q, z₀) (σ₀, q₁, z₁)) :
    DivAt M sem E D σ q q₁ :=
  proof_divAt_seg hW hE hI hsem hK ht hF₀ hf hx

/-- **Infinitely many marked moves of the first segment, to the pool.** -/
theorem infs_seg (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E D σ q) (ht : σ.pool.val t = some (c, (h, k)))
    (hF₀ : FitsAt sem (σ.hole t k) (E.part q) z₀) (hf : ∃ w, Join h z₀.1 w)
    (hx : M.AInfs (E.seg S sem) D (Tree.cut c) h (σ.hole t k, q, z₀)) :
    Infs M sem E D σ q :=
  proof_infs_seg hW hE hI hsem hK ht hF₀ hf hx

end Shows

/-! ## The same first segment -/

section Same

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸} {D : Finset 𝔸}
  {σ σ' : Cfg 𝔸 S W Fml X} {q : E.Q} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {h : W} {k : Tok 𝔸 Fml}
  {z₀ : Part 𝔸 W Fml}

/-- **In the first segment.**  If the first segment of `c'` shows beside `E.seg` what that of `c`
shows without an exit (the states that a run comes to, the states at which a run diverges, the
infinite runs), the pool of `c'` shows what the pool of `c` shows while `t` stays in its first
segment.  These are the three clauses that do not speak of an end. -/
theorem shows_in_seg (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E D σ q) (ht : σ.pool.val t = some (c, (h, k)))
    (hK' : Known E D σ' q) (ht' : σ'.pool.val t = some (c', (h, k)))
    (hh : σ'.hole t k = σ.hole t k) (hF₀ : FitsAt sem (σ.hole t k) (E.part q) z₀)
    (hf : ∃ w, Join h z₀.1 w)
    (hcov : ∀ s₁, M.ACovers (E.seg S sem) D (Tree.cut c) h (σ.hole t k, q, z₀) s₁ →
      M.ACovers (E.seg S sem) D (Tree.cut c') h (σ.hole t k, q, z₀) s₁)
    (hdiv : ∀ s₁, M.ADivAt (E.seg S sem) D (Tree.cut c) h (σ.hole t k, q, z₀) s₁ →
      M.ADivAt (E.seg S sem) D (Tree.cut c') h (σ.hole t k, q, z₀) s₁)
    (hinf : M.AInfs (E.seg S sem) D (Tree.cut c) h (σ.hole t k, q, z₀) →
      M.AInfs (E.seg S sem) D (Tree.cut c') h (σ.hole t k, q, z₀)) :
    (∀ D₁ σ₁ q₁, (segSys M sem E t).Reach (D, σ, q) (D₁, σ₁, q₁) →
        Covers M sem E D σ' q q₁) ∧
      (∀ D₁ σ₁ q₁, (segSys M sem E t).Reach (D, σ, q) (D₁, σ₁, q₁) →
        (segSys M sem E t).Div (D₁, σ₁, q₁) → DivAt M sem E D σ' q q₁) ∧
      ((segSys M sem E t).Inf (D, σ, q) → Infs M sem E D σ' q) :=
  proof_shows_in_seg hW hE hI hsem hK ht hK' ht' hh hF₀ hf hcov hdiv hinf

/-- **The end of the first segment, with related ends.**  If each exit of the first segment of `c`
beside `E.seg` has an exit of that of `c'`, at the same state and with the same part, with an end
related by `ρ`, then where the pool of `c` has `t` at an end `e` of its first segment, the pool of
`c'` comes, renamed, to the same pool with `t` at an end related to `e`.  The names that the run of
`c'` made and that of `c` did not are apart from any finite set `F`, and the renaming fixes the
names known at the start.  This is the first segment of (P7), for any relation on ends. -/
theorem end_rel (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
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
        (sys M sem E).Reach (D, σ', q) (Dp, π • σ₁.setThr t c₁' p₁, π • q₁) :=
  proof_end_rel hW hE hI hsem hK ht hK' ht' hh hF₀ hf hex hr ht₁ he F

/-- If the first segment of `c'` has beside `E.seg` the exits of that of `c`, the pool of `c'` comes,
renamed, to each state at which the pool of `c` is at an end of its first segment.  The renaming
fixes the names known at the start. -/
theorem end_catch (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E D σ q) (ht : σ.pool.val t = some (c, (h, k)))
    (hK' : Known E D σ' q) (ht' : σ'.pool.val t = some (c', (h, k)))
    (hh : σ'.hole t k = σ.hole t k) (hF₀ : FitsAt sem (σ.hole t k) (E.part q) z₀)
    (hf : ∃ w, Join h z₀.1 w)
    (hex : ∀ N s₁ o, M.AExitsTo (E.seg S sem) D (Tree.cut c) h (σ.hole t k, q, z₀) N s₁ o →
      M.AExitsTo (E.seg S sem) D (Tree.cut c') h (σ.hole t k, q, z₀) N s₁ o)
    {u₁ : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hr : (segSys M sem E t).Reach (D, σ, q) u₁)
    (he : u₁.2.1.AtEnd t) :
    ∃ (π : FinPerm 𝔸) (Dp : Finset 𝔸), (∀ a ∈ D, π a = a) ∧ D ⊆ u₁.1 ∧
      Known E u₁.1 u₁.2.1 u₁.2.2 ∧
      (sys M sem E).Reach (D, σ', q) (Dp, π • u₁.2.1, π • u₁.2.2) :=
  proof_end_catch hW hE hI hsem hK ht hK' ht' hh hF₀ hf hex hr he

/-- **If the first segment of `c'` shows beside `E.seg` what that of `c` shows, with the same ends,
the pool of `c'` shows what the pool of `c` shows.**  The two pools have the one thread `t`, with
the same part, and are the same but for its tree.  A run of the pool of `c` stays in the first
segment, and is a run of it beside `E.seg`; or it comes to an end of the first segment, where the
pool of `c'` comes too, and the two pools are one from there. -/
theorem shows_of_cut (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known E D σ q) (ht : σ.pool.val t = some (c, (h, k)))
    (hK' : Known E D σ' q) (ht' : σ'.pool.val t = some (c', (h, k)))
    (hh : σ'.hole t k = σ.hole t k) (h1 : σ.pool.dom = {t})
    (hF₀ : FitsAt sem (σ.hole t k) (E.part q) z₀) (hf : ∃ w, Join h z₀.1 w)
    (hex : ∀ N s₁ o, M.AExitsTo (E.seg S sem) D (Tree.cut c) h (σ.hole t k, q, z₀) N s₁ o →
      M.AExitsTo (E.seg S sem) D (Tree.cut c') h (σ.hole t k, q, z₀) N s₁ o)
    (hcov : ∀ s₁, M.ACovers (E.seg S sem) D (Tree.cut c) h (σ.hole t k, q, z₀) s₁ →
      M.ACovers (E.seg S sem) D (Tree.cut c') h (σ.hole t k, q, z₀) s₁)
    (hdiv : ∀ s₁, M.ADivAt (E.seg S sem) D (Tree.cut c) h (σ.hole t k, q, z₀) s₁ →
      M.ADivAt (E.seg S sem) D (Tree.cut c') h (σ.hole t k, q, z₀) s₁)
    (hinf : M.AInfs (E.seg S sem) D (Tree.cut c) h (σ.hole t k, q, z₀) →
      M.AInfs (E.seg S sem) D (Tree.cut c') h (σ.hole t k, q, z₀)) :
    (∀ σ₂ q₂, Ends M sem E D σ q σ₂ q₂ → Ends M sem E D σ' q σ₂ q₂) ∧
      (∀ q₂, Covers M sem E D σ q q₂ → Covers M sem E D σ' q q₂) ∧
      (∀ q₂, DivAt M sem E D σ q q₂ → DivAt M sem E D σ' q q₂) ∧
      (Infs M sem E D σ q → Infs M sem E D σ' q) :=
  proof_shows_of_cut hW hE hI hsem hK ht hK' ht' hh h1 hF₀ hf hex hcov hdiv hinf

end Same

/-! ## Refinement of the first segments, and the bridge -/

section Bridge

variable {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {p : Part 𝔸 W Fml}

/-- The pools of one thread of two trees, at the start: their names are known, they are the same
but for the tree, and the pool with a hole fits; the environment of the segment has names, and the
names of its state are known. -/
theorem one_start
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {q : E.Q} {t : 𝔸} {T : Tbl 𝔸 W Fml}
    {o : Option Fml}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} (hc : Supports (↑D : Set 𝔸) c)
    (hc' : Supports (↑D : Set 𝔸) c') (hS : Start E D T t p o q)
    (hfit : Fits sem (Cfg.one T t c p o) (E.part q)) :
    ∃ z₀ : Part 𝔸 W Fml, Known E D (Cfg.one T t c p o) q ∧ Known E D (Cfg.one T t c' p o) q ∧
      (Cfg.one T t c p o : Cfg 𝔸 S W Fml X).pool.val t = some (c, (p.1, p.2)) ∧
      (Cfg.one T t c' p o : Cfg 𝔸 S W Fml X).pool.val t = some (c', (p.1, p.2)) ∧
      (Cfg.one T t c' p o : Cfg 𝔸 S W Fml X).hole t p.2 = (Cfg.one T t c p o).hole t p.2 ∧
      FitsAt sem ((Cfg.one T t c p o).hole t p.2) (E.part q) z₀ ∧ (∃ w, Join p.1 z₀.1 w) ∧
      (E.seg S sem).Named D ∧
      Supports (↑D : Set 𝔸) (((Cfg.one T t c p o).hole t p.2, q, z₀) : (E.seg S sem).Q) :=
  proof_one_start hsem hc hc' hS hfit

/-- **Refinement along frames of the first segments gives what the pools show.**  The trees may
have thread nodes: the ends of the first segments are the same, so at a thread node the two trees
are the same. -/
theorem ShowsLeS.of_cut (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} (hc : Supports (↑D : Set 𝔸) c)
    (hc' : Supports (↑D : Set 𝔸) c') (href : M.RefNom D (Tree.cut c) (Tree.cut c') p.1) :
    ShowsLeS M sem Sp D c c' p :=
  ShowsLeS.proof_of_cut hW hE hI hsem hc hc' href

/-- Refinement along frames of the first segments gives `≤`, for two safe trees. -/
theorem LeS.of_cut (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} (hc : Supports (↑D : Set 𝔸) c)
    (hc' : Supports (↑D : Set 𝔸) c') (hs : M.SafeD sem (fun _ => Set.univ) Sp D c p)
    (hs' : M.SafeD sem (fun _ => Set.univ) Sp D c' p)
    (href : M.RefNom D (Tree.cut c) (Tree.cut c') p.1) : LeS M sem Sp D c c' p :=
  LeS.proof_of_cut hW hE hI hsem hc hc' hs hs' href

/-- Agreement along frames of the first segments gives `≃`, for two safe trees. -/
theorem EquivS.of_cut (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} (hc : Supports (↑D : Set 𝔸) c)
    (hc' : Supports (↑D : Set 𝔸) c') (hs : M.SafeD sem (fun _ => Set.univ) Sp D c p)
    (hs' : M.SafeD sem (fun _ => Set.univ) Sp D c' p)
    (hag : M.AgreeNom D (Tree.cut c) (Tree.cut c') p.1) : EquivS M sem Sp D c c' p :=
  EquivS.proof_of_cut hW hE hI hsem hc hc' hs hs' hag

/-- **The bridge, (P9) (a).**  Two trees of the model that agree along frames at the state of a
part, knowing a set of names that has the names of the part and supports the trees, and that are
safe as thread trees with the part, show the same as pools. -/
theorem Equiv.of_agreeNom (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {c c' : Tree S.R X} (hp : supp p ⊆ D) (hc : Supports (↑D : Set 𝔸) c)
    (hc' : Supports (↑D : Set 𝔸) c') (hs : SafeRet M sem D (Tree.thrF c) p)
    (hs' : SafeRet M sem D (Tree.thrF c') p) (hag : M.AgreeNom D c c' p.1) :
    Equiv M sem D (Tree.thrF c) (Tree.thrF c') p :=
  Equiv.proof_of_agreeNom hW hE hI hsem hp hc hc' hs hs' hag

end Bridge

end Pool

end SSA
