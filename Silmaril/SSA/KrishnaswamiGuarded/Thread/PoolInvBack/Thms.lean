module

public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolUnion.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolValidForget.Thms
import Silmaril.Proofs.SSA.KrishnaswamiGuarded.Thread.PoolInvBack

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolInvBack.lean
   Revision 899e2461a94d6d3108c5cbcc73d59fafacb5d69e. See docs/ssa/ssa-v2/krishnaswami-guarded.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X}

/-- **A transition of a pool, read apart, from a state with no fault.**  The state has no fault, and
the names known support its trees; nothing is asked of the state after. -/
theorem split_tr (hW : NomSepAlg.W1 𝔸 W) {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q)}
    (hJ : JRel sem E u v) (hD : u.1 = v.1) (hnf : ¬ LFault M sem u.1 u.2.1)
    (hsup : ∀ t c p, u.2.1.pool.val t = some (c, p) → Supports (↑u.1 : Set 𝔸) c)
    (ht : (sys M sem E).tr u u') :
    ∃ v', (W3 M sem E).joined.tr v v' ∧ JRel sem E u' v' ∧ u'.1 = v'.1 :=
  proof_split_tr hW hJ hD hnf hsup ht

variable [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q} {t : 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

/-- **The invariant, back along what the pools show.**  The pool `σ` has the thread `t` at `c`.  Beside
`E` with the other threads of `σ`, the pool of `c` comes to no fault (`hnf`), and each state of that
environment that it comes to, the pool of `c'` comes to (`hcov`).  If no run of the pool with `c'` for
`t` comes to a fault, no run of `σ` does. -/
theorem sound_of_covers (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (ht : σ.pool.val t = some (c, p)) (hK : Known E D σ q) (hF : Fits sem σ (E.part q))
    (hnf : ∀ x : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q,
      Start (E.beside M sem fun _ => False) D σ.toTbl t p (σ.tok.val t) x →
      Fits sem (Cfg.one σ.toTbl t c p (σ.tok.val t)) x.2.1 → ∀ D' σ' x',
      (sys M sem (E.beside M sem fun _ => False)).Reach
        (D, Cfg.one σ.toTbl t c p (σ.tok.val t), x) (D', σ', x') → ¬ LFault M sem D' σ')
    (hcov : ∀ x : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q,
      Start (E.beside M sem fun _ => False) D σ.toTbl t p (σ.tok.val t) x →
      Fits sem (Cfg.one σ.toTbl t c p (σ.tok.val t)) x.2.1 → ∀ x',
      Covers M sem (E.beside M sem fun _ => False) D (Cfg.one σ.toTbl t c p (σ.tok.val t)) x x' →
      Covers M sem (E.beside M sem fun _ => False) D (Cfg.one σ.toTbl t c' p (σ.tok.val t)) x x')
    (hG' : Sound M sem E (D, σ.setThr t c' p, q)) : Sound M sem E (D, σ, q) :=
  proof_sound_of_covers hW hM hE hI hsem ht hK hF hnf hcov hG'

section Order

variable {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {s : Finset 𝔸}
  {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}

/-- **The invariant, back along the finite part of the order.**  If `c'` shows what `c` shows on finite
runs, and `c` is valid on runs, a pool with the thread `t` at `c` has the invariant if the pool with `t`
at `c'` has it. -/
theorem ShowsFinS.sound_back (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : ShowsFinS M sem Sp s c c' p) (hsD : s ⊆ D) (hv : ValidRuns M sem Post Sp D c p)
    (ht : σ.pool.val t = some (c, p)) (hK : Known E D σ q) (hF : Fits sem σ (E.part q))
    (hSp : StopOk sem Sp (σ.tok.val t)) (hG' : Sound M sem E (D, σ.setThr t c' p, q)) :
    Sound M sem E (D, σ, q) :=
  ShowsFinS.proof_sound_back hW hM hE hI hsem h hsD hv ht hK hF hSp hG'

/-- **The invariant, back along the order.** -/
theorem ShowsLeS.sound_back (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : ShowsLeS M sem Sp s c c' p) (hsD : s ⊆ D) (hv : ValidRuns M sem Post Sp D c p)
    (ht : σ.pool.val t = some (c, p)) (hK : Known E D σ q) (hF : Fits sem σ (E.part q))
    (hSp : StopOk sem Sp (σ.tok.val t)) (hG' : Sound M sem E (D, σ.setThr t c' p, q)) :
    Sound M sem E (D, σ, q) :=
  ShowsLeS.proof_sound_back hW hM hE hI hsem h hsD hv ht hK hF hSp hG'

/-- **The invariant, back along the finite part of the order, for a tree that is safe.**  The pool of
a safe tree is good, beside any environment that it fits, so none of its runs comes to a fault. -/
theorem ShowsFinS.sound_back_safe (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (h : ShowsFinS M sem Sp s c c' p) (hsD : s ⊆ D)
    (hc : M.SafeDRev sem (fun _ => Set.univ) Sp D c p)
    (ht : σ.pool.val t = some (c, p)) (hK : Known E D σ q) (hF : Fits sem σ (E.part q))
    (hSp : StopOk sem Sp (σ.tok.val t)) (hG' : Sound M sem E (D, σ.setThr t c' p, q)) :
    Sound M sem E (D, σ, q) :=
  ShowsFinS.proof_sound_back_safe hW hM hE hI hsem h hsD hc ht hK hF hSp hG'

end Order

end Pool

end SSA
