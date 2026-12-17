module

public import Silmaril.SSA.KrishnaswamiPoolLiberal.Thread.PoolColoursAdv.Defs
import Silmaril.Proofs.SSA.KrishnaswamiPoolLiberal.Thread.PoolColoursAdv

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolColoursAdv.lean
   Revision c93ed2c83d55637022dc372f55ffaeef75a74928. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA

open _root_.SSA.Pool
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A Y : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W}

section Adv

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {F : E.Q → Prop}
  {Mid : Finset 𝔸 → Set ((Y ⊕ A) × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {t : 𝔸}
  {o : Option Fml} {D₀ : Finset 𝔸} {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}
  {L L' : List (Rd 𝔸 S W Fml Y A E.Q)}

omit [Nominal 𝔸 A] [Nominal 𝔸 Y] [MulAction (FinPerm 𝔸) E.Q] in
/-- The starts of the list before, in their order, are the first starts of the list after. -/
theorem Colours.Adv.starts (h : Colours.Adv M sem E c t u L L') :
    ∃ K : List (RStart 𝔸 S W Fml Y A E.Q), L'.map Prod.fst = L.map Prod.fst ++ K :=
  Colours.Adv.proof_starts h

/-- The last element of a list with one more element at its end. -/
theorem mem_getLast?_concat {α : Type*} {L : List α} {x e : α} (h : e ∈ (L ++ [x]).getLast?) :
    e = x :=
  proof_mem_getLast?_concat h

variable (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant) (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
  (hc : FunSupports (↑D₀ : Set 𝔸) c)
  (hFπ : ∀ π : FinPerm 𝔸, (∀ a ∈ D₀, π a = a) → ∀ q, F q → F (π • q))
  (hSp : StopOk sem Sp o)
  (hk : ∀ D x p, D₀ ⊆ D → Supports (↑D : Set 𝔸) x → (Sum.inr x, p) ∈ Mid D →
    ValidRuns M sem Mid Sp D (c x) p)

include hW hM hE hI hsem hc hFπ hSp hk

/-- The rounds that return at once begin, from a last reading at `ret (inr x)`, until a round of an `x₁` whose
body does not return to the loop at once. -/
theorem Colours.ready_silent {x x₁ : A} (hsil : Tree.Silent c x x₁)
    (hx₁ : ∀ x'', c x₁ ≠ Tree.ret (Sum.inr x'')) :
    ∀ (L : List (Rd 𝔸 S W Fml Y A E.Q)) (e : Rd 𝔸 S W Fml Y A E.Q) (p' : Part 𝔸 W Fml),
      Rounds M sem E c F Mid Sp t o D₀ u (L ++ [e]) → Colours t u (L ++ [e]) →
      e.2.2.1.pool.val t = some (Tree.ret (Sum.inr x), p') →
      ∃ L' : List (Rd 𝔸 S W Fml Y A E.Q), Colours.Adv M sem E c t u (L ++ [e]) L' ∧
        Rounds M sem E c F Mid Sp t o D₀ u L' ∧ Colours t u L' ∧
        ∀ e ∈ L'.getLast?, ∀ r p, e.2.2.1.pool.val t ≠ some (Tree.ret r, p) :=
  Colours.proof_ready_silent hW hM hE hI hsem hc hFπ hSp hk hsil hx₁

/-- **The rounds begin until the thread of the loop is not at `ret` in the last reading**, if it is not at
`⊥` in the state.  A loop whose rounds all return at once is `⊥` (`Tree.dagger_ne_bot`). -/
theorem Colours.ready (hR : Rounds M sem E c F Mid Sp t o D₀ u L) (hC : Colours t u L)
    (hnb : ∀ p, u.2.1.pool.val t ≠ some ((⊥ : Tree (thrSigF 𝔸 Fml S).R Y), p)) :
    ∃ L' : List (Rd 𝔸 S W Fml Y A E.Q), Colours.Adv M sem E c t u L L' ∧
      Rounds M sem E c F Mid Sp t o D₀ u L' ∧ Colours t u L' ∧
      ∀ e ∈ L'.getLast?, ∀ r p, e.2.2.1.pool.val t ≠ some (Tree.ret r, p) :=
  Colours.proof_ready hW hM hE hI hsem hc hFπ hSp hk hR hC hnb

/-- **A step of a thread of the pool of the loop.**  First the rounds begin (`Colours.Adv`, at the state
before the step), until the thread that steps is not at `ret` in the last reading; then each reading takes
one transition, as in `Colours.step`. -/
theorem Colours.step_adv {D : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml Y} {q : E.Q}
    {s : 𝔸} {B N : Finset 𝔸} {z : Part 𝔸 W Fml}
    (hR : Rounds M sem E c F Mid Sp t o D₀ (D, σ, q) L) (hC : Colours t (D, σ, q) L)
    (hF : FitsAt sem σ (E.part q) z) (hst : Step M sem σ (E.part q) s B N σ')
    (hd : Disjoint B (D ∪ supp z.1)) :
    ∃ L₁ L' : List (Rd 𝔸 S W Fml Y A E.Q),
      Colours.Adv M sem E c t (D, σ, q) L L₁ ∧
      Rounds M sem E c F Mid Sp t o D₀ (D, σ, q) L₁ ∧ Colours t (D, σ, q) L₁ ∧
      Rounds M sem E c F Mid Sp t o D₀ (D ∪ N ∪ supp z.1, σ', q) L' ∧
      Colours t (D ∪ N ∪ supp z.1, σ', q) L' ∧
      List.Forall₂ (fun e e' : Rd 𝔸 S W Fml Y A E.Q => e'.1 = e.1 ∧
        (s ∈ e.2.2.1.pool.dom → ∃ σ₁' : Cfg 𝔸 S W Fml (Y ⊕ A),
          e'.2 = (D ∪ N ∪ supp z.1, σ₁', e.2.2.2) ∧ e.2.1 = D ∧
          FitsAt sem e.2.2.1 e.2.2.2.2.1 z ∧ Step M sem e.2.2.1 e.2.2.2.2.1 s B N σ₁') ∧
        (s ∉ e.2.2.1.pool.dom → ∃ (σ₁' : Cfg 𝔸 S W Fml (Y ⊕ A))
            (x' : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) (l : MvLbl 𝔸 W Fml (Y ⊕ A))
            (l₀ : MvLbl 𝔸 W Fml Y),
          e'.2 = (D ∪ N ∪ supp z.1, σ₁', x') ∧ e.2.1 = D ∧ σ₁'.pool = e.2.2.1.pool ∧
          FitsAt sem e.2.2.1 e.2.2.2.2.1 z ∧ LRel NoRes l l₀ ∧
          BsThr M sem E e.2.2.2 B N l₀ x' ∧ Move sem e.2.2.1 e.2.2.2.2.1 l σ₁' x'.2.1)) L₁ L' :=
  Colours.proof_step_adv hW hM hE hI hsem hc hFπ hSp hk hR hC hF hst hd

end Adv

end SC.Pool

end SSA
