module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong6.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLoopCong5.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.PoolLoopCong6

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLoopCong6.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A X Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 X] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

/-! ## A stage, for the divergences -/

section Stage

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c c' : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {t : 𝔸}
  {u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {D : Finset 𝔸} {σ₁ : Cfg 𝔸 S W Fml (Y ⊕ A)}
  {x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q} {a : A} {r : Part 𝔸 W Fml}
  {σc : Cfg 𝔸 S W Fml Y} {qc : E.Q} {ρ' : Cfg 𝔸 S W Fml Y}

/-- The thread of the pool of the loop of `c'`. -/
theorem BdryAtRev.thr' (hB : BdryAtRev M sem E J sd c c' t u' D σ₁ x a r σc qc ρ') :
    u'.2.1.pool.val t = some (Tree.dagger c' a, r) :=
  BdryAtRev.proof_thr' hB

/-- **A stage, for the divergences.**  `E` has no marked move, and no move from a state in `F`.  Where
the thread is about to start a round and the pool of the loop of `c` comes to a state in `F` and then
diverges, the pool of the loop of `c'` does, or it has a run to a state in `F` where the thread is
about to start a round again, and from which the pool of the loop of `c` diverges.  That run has a
step, if the rounds of `c'`, from `ℓ` of them on, are not a result on the right. -/
theorem bdry_div_stageRev (H : LoopHypRev M sem J sd c c') {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q))
    (hmk : ∀ q B N l q', ¬ E.move q B N l true q')
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    (hB : BdryAtRev M sem E J sd c c' t u' D σ₁ x a r σc qc ρ')
    (hd : DivF M sem E F (D, σc, qc)) (ℓ : ℕ) :
    DivF M sem E F u' ∨
      ∃ (s₃ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (D₂ : Finset 𝔸)
        (σ₁₂ : Cfg 𝔸 S W Fml (Y ⊕ A)) (x₂ : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) (a₂ : A)
        (r₂ : Part 𝔸 W Fml) (σc₂ : Cfg 𝔸 S W Fml Y) (qc₂ : E.Q) (ρ'₂ : Cfg 𝔸 S W Fml Y),
        (sys M sem E).Reach u' s₃ ∧ F s₃.2.2 ∧
          BdryAtRev M sem E J sd c c' t s₃ D₂ σ₁₂ x₂ a₂ r₂ σc₂ qc₂ ρ'₂ ∧
          DivF M sem E F (D₂, σc₂, qc₂) ∧
          ((∀ m, ℓ ≤ m → ∀ a', Tree.rounds c' m a ≠ Tree.ret (Sum.inr a')) →
            ∃ v₁ v₂, (sys M sem E).Reach u' v₁ ∧ (sys M sem E).step v₁ v₂ ∧
              (sys M sem E).Reach v₂ s₃) :=
  proof_bdry_div_stageRev H hF hmk hstuck hB hd ℓ

/-- **The divergences, beside an environment with no marked move and a set `F` of states with no
move.**  Where the thread is about to start a round and the pool of the loop of `c` comes to a state in
`F` and then diverges, so does the pool of the loop of `c'`. -/
theorem divF_daggerRev (H : LoopHypRev M sem J sd c c') {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q))
    (hmk : ∀ q B N l q', ¬ E.move q B N l true q')
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    (hB : BdryAtRev M sem E J sd c c' t u' D σ₁ x a r σc qc ρ')
    (hd : DivF M sem E F (D, σc, qc)) : DivF M sem E F u' :=
  proof_divF_daggerRev H hF hmk hstuck hB hd

/-- **(P4), loops, the divergences.**  With the hypotheses of the congruence, if the pool of the one
thread `c† a`, at a part of the invariant, diverges at a state of an environment with names, so does the
pool of `c'† a`. -/
theorem divAt_daggerRev (H : LoopHypRev M sem J sd c c') {p : Part 𝔸 W Fml} {q : E.Q}
    {T : Tbl 𝔸 W Fml} {o : Option Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D)
    (hK : Start E D T t p o q) (hF : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    (q' : E.Q) (hd : DivAt M sem E D (Cfg.one T t (Tree.dagger c a) p o) q q') :
    DivAt M sem E D (Cfg.one T t (Tree.dagger c' a) p o) q q' :=
  proof_divAt_daggerRev H hsd ha hm hK hF q' hd

end Stage

/-! ## The congruence -/

section Congruence

variable {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c c' : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}

/-- **(P4), loops.**  Let the bodies `c` and `c'` be safe from each part of the invariant `J`, for `J`
again where they do not exit, and let `c a ≤ c' a` at each part of `J`.  Then `c† a ≤ c'† a` at each part
of `J`. -/
theorem LeRev.dagger (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂)
    (hcs : FunSupports (↑sd : Set 𝔸) c) (hcs' : FunSupports (↑sd : Set 𝔸) c')
    (hc : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      M.SafeDRev sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c a) p)
    (hc' : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      M.SafeDRev sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c' a) p)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      LeRev M sem D (c a) (c' a) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    LeRev M sem D (Tree.dagger c a) (Tree.dagger c' a) p :=
  LeRev.proof_dagger hW hM hE hI hsem hJ hcs hcs' hc hc' hle hsd ha hm

/-- **(P4), loops, for `≃`.** -/
theorem EquivRev.dagger (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂)
    (hcs : FunSupports (↑sd : Set 𝔸) c) (hcs' : FunSupports (↑sd : Set 𝔸) c')
    (hc : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      M.SafeDRev sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c a) p)
    (hc' : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      M.SafeDRev sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c' a) p)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      EquivRev M sem D (c a) (c' a) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    EquivRev M sem D (Tree.dagger c a) (Tree.dagger c' a) p :=
  EquivRev.proof_dagger hW hM hE hI hsem hJ hcs hcs' hc hc' hle hsd ha hm

end Congruence

end Pool

end SSA
