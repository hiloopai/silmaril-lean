module

public import Silmaril.SSA.KrishnaswamiPoolRounds.Thread.PoolRounds.Defs
import Silmaril.Proofs.SSA.KrishnaswamiPoolRounds.Thread.PoolRounds

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolRounds.lean
   Revision 488dd80e56e92af0a1f7b2bed52e6e11b609dd8e. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

universe u

namespace SSA.SC.Pool

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A Y : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W}

section Round

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {F : E.Q → Prop}
  {Mid : Finset 𝔸 → Set ((Y ⊕ A) × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {t : 𝔸}
  {s : RStart 𝔸 S W Fml Y A E.Q} {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}
  {v : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}

/-- **The cut (S1): a run of the pool of the loop is a run of each round**, beside the environment that
goes on.  The start of the round stays. -/
theorem RoundAt.reach' (hW : NomSepAlg.W1 𝔸 W) (h : RoundAt M sem E c F Mid Sp t s u v)
    (hr : (sys M sem E).Reach u u') : ∃ v', RoundAt M sem E c F Mid Sp t s u' v' :=
  RoundAt.proof_reach' hW h hr

/-- A transition of the pool of the loop keeps the reading of a round, with the same start. -/
theorem RoundAt.tr (hW : NomSepAlg.W1 𝔸 W) (h : RoundAt M sem E c F Mid Sp t s u v)
    (ht : (sys M sem E).tr u u') : ∃ v', RoundAt M sem E c F Mid Sp t s u' v' :=
  RoundAt.proof_tr hW h ht

/-- The names of a reading are known. -/
theorem RoundAt.known (hW : NomSepAlg.W1 𝔸 W) (h : RoundAt M sem E c F Mid Sp t s u v) :
    Known (E.resume M sem (Tree.go c) F) v.1 v.2.1 v.2.2 :=
  Known.reach hW h.reach (h.start.known h.sup)

/-- **A round that has come to `ret (inr x')`.**  In the pool of the loop the thread `t` is at the loop from
`x'`, with the same part.  The two states know the same names, the result is in the postcondition
of a round, and its names are known. -/
theorem RoundAt.ret (hK : Known E u.1 u.2.1 u.2.2) (h : RoundAt M sem E c F Mid Sp t s u v)
    {x' : A} {p' : Part 𝔸 W Fml}
    (hs : v.2.1.pool.val t = some (Tree.ret (Sum.inr x'), p')) :
    u.2.1.pool.val t = some (Tree.dagger c x', p') ∧ v.1 = u.1 ∧
      (Sum.inr x', p') ∈ Mid u.1 ∧ Supports (↑u.1 : Set 𝔸) x' :=
  RoundAt.proof_ret hK h hs

/-- **The reading of a round at its start.**  The names of the pool of the loop beside `E` are known, the
pool is good, and its thread `t` is at the loop from `x` with the part `p`.  The round of `x` is valid on runs
with `p` for `Mid`.  Then the pool of the one thread `c x`, beside the environment that goes on with the
other threads, is a reading of the round of `x`. -/
theorem RoundAt.init (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {sd : Finset 𝔸} (hc : FunSupports (↑sd : Set 𝔸) c)
    (hFπ : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q))
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q} {x : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (hK : Known E D σ q) (hG : Sound M sem E (D, σ, q))
    (ht : σ.pool.val t = some (Tree.dagger c x, p))
    (hv : ValidRuns M sem Mid Sp D (c x) p) (hSp : StopOk sem Sp (σ.tok.val t)) :
    ∃ g₁, RoundAt M sem E c F Mid Sp t ⟨D, σ.toTbl, x, p, σ.tok.val t, (σ.sansD16 t, g₁, q)⟩
      (D, σ, q) (D, Cfg.one σ.toTbl t (c x) p (σ.tok.val t), (σ.sansD16 t, g₁, q)) :=
  RoundAt.proof_init hW hM hE hI hsem hc hFπ hsd hK hG ht hv hSp

end Round

/-- The second components of a list of pairs, chosen again. -/
theorem list_choose {α β : Type*} {P : α → β → Prop} (L : List (α × β))
    (h : ∀ e ∈ L, ∃ v', P e.1 v') :
    ∃ L' : List (α × β), L'.map Prod.fst = L.map Prod.fst ∧ ∀ e ∈ L', P e.1 e.2 :=
  proof_list_choose L h

section Rounds

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {F : E.Q → Prop}
  {Mid : Finset 𝔸 → Set ((Y ⊕ A) × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {t : 𝔸}
  {o : Option Fml} {D₀ : Finset 𝔸} {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}
  {L : List (RStart 𝔸 S W Fml Y A E.Q ×
    (Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)))}

/-- **A transition of the pool of the loop keeps the rounds begun**: each has a reading at the new state,
with the same start. -/
theorem Rounds.tr (hW : NomSepAlg.W1 𝔸 W) (h : Rounds M sem E c F Mid Sp t o D₀ u L)
    (ht : (sys M sem E).tr u u') :
    ∃ L', L'.map Prod.fst = L.map Prod.fst ∧ Rounds M sem E c F Mid Sp t o D₀ u' L' :=
  Rounds.proof_tr hW h ht

/-- Each state that the pool of the loop reaches has the rounds begun, with the same starts. -/
theorem Rounds.reach (hW : NomSepAlg.W1 𝔸 W) (h : Rounds M sem E c F Mid Sp t o D₀ u L)
    (hr : (sys M sem E).Reach u u') :
    ∃ L', L'.map Prod.fst = L.map Prod.fst ∧ Rounds M sem E c F Mid Sp t o D₀ u' L' :=
  Rounds.proof_reach hW h hr

variable (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant) (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
  (hc : FunSupports (↑D₀ : Set 𝔸) c)
  (hFπ : ∀ π : FinPerm 𝔸, (∀ a ∈ D₀, π a = a) → ∀ q, F q → F (π • q))
  (hSp : StopOk sem Sp o)
  (hk : ∀ D x p, D₀ ⊆ D → Supports (↑D : Set 𝔸) x → (Sum.inr x, p) ∈ Mid D →
    ValidRuns M sem Mid Sp D (c x) p)

include hW hM hE hI hsem hc hFπ hSp hk

/-- **The next round begins.**  A round begun has come to `ret (inr x')`, with the part `p'`.  Then the round of
`x'` begins at the same state: it is one more entry of the list, with the start at the names known
now. -/
theorem Rounds.snoc (h : Rounds M sem E c F Mid Sp t o D₀ u L)
    {e : RStart 𝔸 S W Fml Y A E.Q ×
      (Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q))}
    (he : e ∈ L) {x' : A} {p' : Part 𝔸 W Fml}
    (hs : e.2.2.1.pool.val t = some (Tree.ret (Sum.inr x'), p')) :
    ∃ e', Rounds M sem E c F Mid Sp t o D₀ u (L ++ [e']) ∧ e'.1.x = x' ∧ e'.1.p = p' ∧
      e'.1.D = u.1 :=
  Rounds.proof_snoc hW hM hE hI hsem hc hFπ hSp hk h he hs

omit hk in
/-- **The rounds of the pool of the one thread of the loop**, at a start: the first round has begun. -/
theorem Rounds.init {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {p : Part 𝔸 W Fml} {q : E.Q} {a : A}
    (hD : D₀ ⊆ D) (hSt : Start E D T t p o q)
    (hG : Sound M sem E (D, Cfg.one T t (Tree.dagger c a) p o, q))
    (hv : ValidRuns M sem Mid Sp D (c a) p) :
    ∃ e, Rounds M sem E c F Mid Sp t o D₀ (D, Cfg.one T t (Tree.dagger c a) p o, q) [e] ∧
      e.1.x = a ∧ e.1.p = p ∧ e.1.D = D :=
  Rounds.proof_init hW hM hE hI hsem hc hFπ hSp hD hSt hG hv

end Rounds

end SSA.SC.Pool
