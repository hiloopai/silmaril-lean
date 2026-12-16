module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolSloppyElim.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Thread.PoolSloppyElim

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolSloppyElim.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}

/-- **At a state of `F` the budget does not matter**: the pool with exchanges has the same runs
from the state with another budget. -/
theorem gbudUp_sim {G : Finset 𝔸} (hFm : E.Marks F G) :
    Sys.Sim (gsys M sem E F) (gsys M sem E F) (GBudUp (S := S) E F) :=
  proof_gbudUp_sim hFm

theorem BGe.pred {k : ℕ} {b : Option ℕ} (h : BGe (k + 1) b) : BGe k b :=
  BGe.proof_pred h

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- A step from a budget of at least `k + 1` leaves one of at least `k`. -/
theorem BudStep.exists_ge (cost : Prop) {k : ℕ} {b : Option ℕ} (h : BGe (k + 1) b) :
    ∃ b', BudStep cost b b' ∧ BGe k b' :=
  BudStep.proof_exists_ge cost h

omit [MulAction (FinPerm 𝔸) E.Q] in
/-- A move of the pool with exchanges, from the state with a budget of at least `k + 1`: it
leaves one of at least `k`. -/
theorem gsys_move_budget {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.ghost.Q} {acc : Bool}
    (hm : (gsys M sem E F).move u acc u') {k : ℕ} {b₀ : Option ℕ} (hb₀ : BGe (k + 1) b₀) :
    ∃ b₀', BGe k b₀' ∧
      (gsys M sem E F).move (u.1, u.2.1, (b₀, u.2.2.2)) acc (u'.1, u'.2.1, (b₀', u'.2.2.2)) :=
  proof_gsys_move_budget hm hb₀

omit [MulAction (FinPerm 𝔸) E.Q] in
/-- A finite run of the pool with exchanges, from the state with a budget that is large
enough. -/
theorem gsys_reach_budget {u u₁ : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.ghost.Q}
    (hr : (gsys M sem E F).Reach u u₁) :
    ∃ k, ∀ b₀, BGe k b₀ → ∃ b₁, (gsys M sem E F).Reach (u.1, u.2.1, (b₀, u.2.2.2))
      (u₁.1, u₁.2.1, (b₁, u₁.2.2.2)) :=
  proof_gsys_reach_budget hr

/-- **An infinite run has a bounded budget**, up to its first marked move. -/
theorem gsys_inf_bounded {G : Finset 𝔸} (hFm : E.Marks F G) {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml X} {b : Option ℕ} {K : KMap 𝔸} {q : E.Q}
    (hi : (gsys M sem E F).Inf (D, σ, (b, K, q))) :
    ∃ k, (gsys M sem E F).Inf (D, σ, (some k, K, q)) :=
  proof_gsys_inf_bounded hFm hi

theorem Comes.of_reach {x x' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (hr : (markSys M sem E F).Reach x x') (h : Comes M sem E F x') : Comes M sem E F x :=
  Comes.proof_of_reach hr h

/-- **One move of the pool with exchanges**, from a state with the budget `k`, as a move of the
pool: the pool comes to a marked move, or the move is not marked and the pool comes to the state
after it, with the same budget. -/
theorem gmove_real (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D Dr : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {k : ℕ} {K : KMap 𝔸} {q : E.Q} {acc : Bool}
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.ghost.Q} (hDr : Dr ⊆ D) (hFm : E.Marks F D)
    (hG : GInv M sem E (D, σ, (some k, K, q)))
    (hm : (gsys M sem E F).move (D, σ, (some k, K, q)) acc u')
    (hi : (gsys M sem E F).Inf u')
    (ih : ∀ j, j < k → ∀ x, EInv M sem E F (some j) x → Comes M sem E F x) :
    Comes M sem E F (Dr, σ, q) ∨
      (acc = false ∧ ∃ x' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q,
        (markSys M sem E F).Reach (Dr, σ, q) x' ∧ x'.1 ⊆ u'.1 ∧ u'.2.1 = x'.2.1 ∧
        u'.2.2.2.2 = x'.2.2 ∧ u'.2.2.1 = some k ∧ E.Marks F u'.1 ∧ GInv M sem E u') :=
  proof_gmove_real hW hM hE hI hsem hDr hFm hG hm hi ih

/-! ## The pool comes to a marked move -/

/-- **From a state of the invariant with a bounded budget the pool comes to a marked move.**  By
induction on the budget, and on the moves of the run of the pool with exchanges up to its marked
move. -/
theorem real_of_bounded (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (k : ℕ) : ∀ x, EInv M sem E F (some k) x → Comes M sem E F x :=
  proof_real_of_bounded hW hM hE hI hsem k

/-- **The exchanges are taken out.**  A state of the pool, which with more names known, a budget
and names for the threads is a state of the pool with exchanges with an infinite run, has an
infinite run of the pool with its steps as moves, marked at the states of `E` in `F`. -/
theorem gsys_inf_real (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {x : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {b : Option ℕ} (h : EInv M sem E F b x) :
    (markSys M sem E F).Inf x :=
  proof_gsys_inf_real hW hM hE hI hsem h

end Pool

end SSA
