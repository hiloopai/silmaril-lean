module

public import Silmaril.SSA.Krishnaswami.Thread.PoolSync.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PoolCong

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolCong.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# `≤` is kept by sequencing on the right, and by a node (lab-assertions-monad.md 4.7, (P4))

* `LeS.bind_elim`: **`c ; [ret, d] ≤ c ; [ret, d']`**, if `d z ≤ d' z` at every part that `c` can exit with on the right.
* `LeS.bind_right`: **`c ; d ≤ c ; d'`**, if `d z ≤ d' z` at every part that `c` can exit with.
* `LeS.node`: **a node followed by `κ` is below the node followed by `κ'`**, if `κ r ≤ κ' r` at every part
  that the node alone gives with the result `r`.

The trees may stop their thread with a part of `Sp`.  For a thread that does not stop, `Sp` is empty
and the order is `Le`.

The hypotheses on the continuations are asked at the names known at the exit, which include the
names known at the start.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {Y Z : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

/-- The pool of one thread, whose tree goes on with `d` and with `d'` at its results on the right. -/
theorem Sync.one {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z)}
    {d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y} {p g : Part 𝔸 W Fml}
    {Q : Finset 𝔸 → Set ((Y ⊕ Z) × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hc : M.SafeD sem Q Sp D c p)
    (hs : M.SafeD sem (fun _ => Set.univ) Sp D (Tree.bind c (Sum.elim Tree.ret d)) p)
    {T : Tbl 𝔸 W Fml} {t : 𝔸} {o : Option Fml} (hSp : StopOk sem Sp o)
    (hF : Fits sem (Cfg.one T t (Tree.bind c (Sum.elim Tree.ret d)) p o) g) :
    Sync M sem d d' t
      (fun D' => {e | D ⊆ D' ∧
        Supports (↑D' : Set 𝔸) (Tree.ret e.1 : Tree (thrSigF 𝔸 Fml S).R Z) ∧
        (Sum.inr e.1, e.2) ∈ Q D'})
      D (Cfg.one T t c p o) (Cfg.one T t (Tree.bind c (Sum.elim Tree.ret d)) p o)
      (Cfg.one T t (Tree.bind c (Sum.elim Tree.ret d')) p o) g :=
  Sync.proof_one hc hs hSp hF

/-- **`c ; [ret, d] ≤ c ; [ret, d']`.**  Let `c` be safe for `Q`.  Let `d z ≤ d' z` at each part that `c` can exit
with at the result `z` on the right, knowing the names known then, or more.  Then the tree `c`
followed by `d` is below `c` followed by `d'`. -/
theorem LeS.bind_elim (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z)} {d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {p : Part 𝔸 W Fml} {Q : Finset 𝔸 → Set ((Y ⊕ Z) × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂) (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    {sd : Finset 𝔸}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hd' : FunSupports (↑sd : Set 𝔸) d') (hsd : sd ⊆ D)
    (hc : M.SafeD sem Q Sp D c p)
    (hle : ∀ D' z p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R Z) →
      (Sum.inr z, p') ∈ Q D' → LeS M sem Sp D' (d z) (d' z) p') :
    LeS M sem Sp D (Tree.bind c (Sum.elim Tree.ret d)) (Tree.bind c (Sum.elim Tree.ret d')) p :=
  LeS.proof_bind_elim hW hM hE hI hsem hQ hSpm hd hd' hsd hc hle

/-- **(P4), sequencing on the right: `c ; d ≤ c ; d'`.**  Let `c` be safe for `Q`.  Let `d z ≤ d' z` at each part
that `c` can exit with at the result `z`, knowing the names known then, or more.  Then
`c ; d ≤ c ; d'`.  The trees may stop their thread with a part of `Sp`, which grows with the names. -/
theorem LeS.bind_right (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R Z} {d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {p : Part 𝔸 W Fml} {Q : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂) (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    {sd : Finset 𝔸}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hd' : FunSupports (↑sd : Set 𝔸) d') (hsd : sd ⊆ D)
    (hc : M.SafeD sem Q Sp D c p)
    (hle : ∀ D' z p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R Z) →
      (z, p') ∈ Q D' → LeS M sem Sp D' (d z) (d' z) p') :
    LeS M sem Sp D (Tree.bind c d) (Tree.bind c d') p :=
  LeS.proof_bind_right hW hM hE hI hsem hQ hSpm hd hd' hsd hc hle

/-- **(P4), a node.**  Let the node `a` alone be safe for `Q`: `Q` has the parts that the node gives,
with its results.  Let `κ r ≤ κ' r` at each of them, knowing the names known then, or more.  Then the
node followed by `κ` is below the node followed by `κ'`.  The trees may stop their thread with a
part of `Sp`, which grows with the names. -/
theorem LeS.node (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸}
    {a : (thrSigF 𝔸 Fml S).Act}
    {κ κ' : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    {Q : Finset 𝔸 → Set ((thrSigF 𝔸 Fml S).R a × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂) (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    {sd : Finset 𝔸}
    (hκ : FunSupports (↑sd : Set 𝔸) κ) (hκ' : FunSupports (↑sd : Set 𝔸) κ') (hsd : sd ⊆ D)
    (ha : M.SafeD sem Q Sp D (Tree.op a) p)
    (hle : ∀ D' r p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret r : Tree (thrSigF 𝔸 Fml S).R ((thrSigF 𝔸 Fml S).R a)) →
      (r, p') ∈ Q D' → LeS M sem Sp D' (κ r) (κ' r) p') :
    LeS M sem Sp D (Tree.node a κ) (Tree.node a κ') p :=
  LeS.proof_node hW hM hE hI hsem hQ hSpm hκ hκ' hsd ha hle

end Pool

end SSA
