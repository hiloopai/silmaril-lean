module

public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolValidLe.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRuns.Thread.PoolValidLe

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolValidLe.lean
   Revision 5f29657e4c03b9bd407e591ba9a912bad3c82c35. See docs/ssa/ssa-v2/krishnaswami-runs.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

variable [Nominal 𝔸 X]

section Take

variable {E : Env 𝔸 W Fml X}

/-- **`E.take` has names**, if `E` has. -/
theorem Env.Named.take [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} (hN : E.Named G) :
    E.take.Named G :=
  Env.Named.proof_take hN

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

omit [Nominal 𝔸 X] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
/-- A run beside `E` is a run beside `E.take`. -/
theorem take_lift {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : (sys M sem E).Reach u u') :
    (sys M sem E.take).Reach (u.1, u.2.1, TakeQ.run u.2.2) (u'.1, u'.2.1, TakeQ.run u'.2.2) :=
  proof_take_lift h

omit [Nominal 𝔸 X] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
/-- A run beside `E.take`, from a state of `E`, is a run beside `E`; or it is one followed by the move
that takes a result, which was in the outbox, and by steps of the pool. -/
theorem take_reach_inv {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.take.Q}
    (h : (sys M sem E.take).Reach (D, σ, TakeQ.run q) v) :
    (∀ q', v.2.2 = TakeQ.run q' → (sys M sem E).Reach (D, σ, q) (v.1, v.2.1, q')) ∧
      ∀ g l, v.2.2 = TakeQ.took g l → ∃ D₃ σ₃ q₃ t y r o,
        (sys M sem E).Reach (D, σ, q) (D₃, σ₃, q₃) ∧ l = .cont t y r o ∧
          σ₃.out.val t = some (y, r) :=
  proof_take_reach_inv h

end Take

/-! ## The order carries (R) down -/

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

/-- **The order carries validity on runs down** (decision 64).  If `c ≤ c'` at the part `p` and `c'` is
valid on runs with `p` for `Post`, then `c` is.  The order is that of today: both sides are safe for any
result.  `Post` does not tell apart two sets of names known that both have `D` and the names of the
result. -/
theorem LeSRev.validRuns (hW : NomSepAlg.W1 𝔸 W) {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hPost : ∀ (D₁ D₂ : Finset 𝔸) (e : X × Part 𝔸 W Fml), D ⊆ D₁ → D ⊆ D₂ → supp e ⊆ D₂ →
      e ∈ Post D₁ → e ∈ Post D₂)
    (h : LeSRev M sem Sp D c c' p) (hv : ValidRuns M sem Post Sp D c' p) :
    ValidRuns M sem Post Sp D c p :=
  LeSRev.proof_validRuns hW hSp hPost h hv

/-- **Equal trees have the same triples**, read on runs. -/
theorem EquivSRev.validRuns_iff (hW : NomSepAlg.W1 𝔸 W)
    {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hSp : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂) {D : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hPost : ∀ (D₁ D₂ : Finset 𝔸) (e : X × Part 𝔸 W Fml), D ⊆ D₁ → D ⊆ D₂ → supp e ⊆ D₂ →
      e ∈ Post D₁ → e ∈ Post D₂)
    (h : EquivSRev M sem Sp D c c' p) :
    ValidRuns M sem Post Sp D c p ↔ ValidRuns M sem Post Sp D c' p :=
  ⟨LeSRev.validRuns hW hSp hPost h.2, LeSRev.validRuns hW hSp hPost h.1⟩

end Pool

end SSA
