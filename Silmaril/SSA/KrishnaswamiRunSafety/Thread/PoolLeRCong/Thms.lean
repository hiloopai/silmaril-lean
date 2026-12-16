module

public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeR.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolCong.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolInvBack.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolValidSeq.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolValidSafe.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRunSafety.Thread.PoolLeRCong

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLeRCong.lean
   Revision 1df3cb17934d33043540b19d20eeca6dc938c1b3. See docs/ssa/ssa-v2/krishnaswami-run-safety.md. -/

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

/-! ## Two pools in a relation that is kept until they have the clause -/

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Y] in
/-- **The fifth clause, for two pools in a relation that is kept until they have it.**  Let `R` be kept
by the steps and the moves until states in `Sw`.  Let a dead state with a thread, in `R` with a
state, be with a dead state with a thread, at the same state of the environment.  Let states in
`Sw` have the clause.  Then two pools in `R` have it. -/
theorem stuck_of_until {E : Env 𝔸 W Fml Y}
    {R Sw : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q → Prop}
    (h : (sys M sem E).Until (sys M sem E) R Sw)
    (hdead : ∀ u v, R u v → (sys M sem E).Dead u → u.2.1.pool.dom ≠ ∅ →
      v.2.2 = u.2.2 ∧ v.2.1.pool.dom ≠ ∅ ∧ (sys M sem E).Dead v)
    (hSw : ∀ u v, Sw u v → ∀ q', StuckAt M sem E u.1 u.2.1 u.2.2 q' →
      StuckAt M sem E v.1 v.2.1 v.2.2 q')
    {u v : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (hR : R u v) {q' : E.Q}
    (hs : StuckAt M sem E u.1 u.2.1 u.2.2 q') : StuckAt M sem E v.1 v.2.1 v.2.2 q' :=
  proof_stuck_of_until h hdead hSw hR hs

/-! ## The two pools that go on with two continuations -/

section SyncRev

variable {d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y} {t : 𝔸}
  {Qt : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {σ₀ : Cfg 𝔸 S W Fml (Y ⊕ Z)} {σ σ' : Cfg 𝔸 S W Fml Y}

/-- The relation is the same with the two continuations exchanged: what is asked is asked of the
pool before the continuations. -/
theorem SyncM.symm {g : Part 𝔸 W Fml} (hS : SyncM M sem d d' t Qt D σ₀ σ σ' g) :
    SyncM M sem d' d t Qt D σ₀ σ' σ g :=
  SyncM.proof_symm hS

variable {E : Env 𝔸 W Fml Y}

/-- **A dead state.**  If `t` has not returned, and the pool that goes on with `d` is dead beside `E`, so
is the pool that goes on with `d'`: a step and a move of the second are a step and a move of the
first. -/
theorem SyncM.dead (hQt : ∀ D₁ D₂, D₁ ⊆ D₂ → Qt D₁ ⊆ Qt D₂) {q : E.Q}
    (hS : SyncM M sem d d' t Qt D σ₀ σ σ' (E.part q))
    (hnt : ∀ z p, σ₀.pool.val t ≠ some (Tree.ret (Sum.inr z), p))
    (hd : (sys M sem E).Dead (D, σ, q)) : (sys M sem E).Dead (D, σ', q) :=
  SyncM.proof_dead hQt hS hnt hd

variable [MulAction (FinPerm 𝔸) E.Q]

/-- **The fifth clause, if no thread returns on the right.** -/
theorem SyncM.stuck_none (hW : NomSepAlg.W1 𝔸 W) {q : E.Q}
    (hS : SyncM M sem d d' t (fun _ => ∅) D σ₀ σ σ' (E.part q)) (hK : Known E D σ q)
    (htD : t ∈ D) {q' : E.Q} (hs : StuckAt M sem E D σ q q') : StuckAt M sem E D σ' q q' :=
  SyncM.proof_stuck_none hW hS hK htD hs

/-- **The fifth clause, where the thread `t` has returned.**  The pool `σ` takes the steps of `σ'` with `d z`
for its thread `t`, and no thread returns on the right; that pool has the invariant, back along the
order from `σ'`, since `d z` is valid on runs; and (P3) for the fifth clause puts `d' z` for `d z`.
Nothing is asked of the runs of `σ`. -/
theorem SyncM.stuck_switch (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hle : ∀ D z p, (z, p) ∈ Qt D → LeR M sem Sp D (d z) (d' z) p) {q : E.Q}
    (hS : SyncM M sem d d' t Qt D σ₀ σ σ' (E.part q)) (hK : Known E D σ q)
    (hK' : Known E D σ' q) (hG' : Sound M sem E (D, σ', q))
    (hSp : StopOk sem Sp (σ.tok.val t)) {z : Z} {p : Part 𝔸 W Fml}
    (ht : σ₀.pool.val t = some (Tree.ret (Sum.inr z), p)) {q' : E.Q}
    (hs : StuckAt M sem E D σ q q') : StuckAt M sem E D σ' q q' :=
  SyncM.proof_stuck_switch hW hM hE hI hsem hle hS hK hK' hG' hSp ht hs

/-- **The fifth clause, for two pools that go on with two continuations.**  The pool `σ` is `σ₀` followed
by `d`, and `σ'` is `σ₀` followed by `d'`.  The thread `t` of `σ₀` returns `z` with a part of `Qt`, where `d z ≤ d' z`
on runs; no other thread returns.  No run of `σ'` beside `E` comes to a fault.  Then where `σ` is
stuck, `σ'` is. -/
theorem SyncM.stuck (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hQt : ∀ D₁ D₂, D₁ ⊆ D₂ → Qt D₁ ⊆ Qt D₂)
    (hle : ∀ D z p, (z, p) ∈ Qt D → LeR M sem Sp D (d z) (d' z) p) {q : E.Q}
    (hS : SyncM M sem d d' t Qt D σ₀ σ σ' (E.part q)) (hK : Known E D σ q)
    (hK' : Known E D σ' q) (htD : t ∈ D) (hG' : Sound M sem E (D, σ', q))
    (hSp : StopOk sem Sp (σ.tok.val t)) {q' : E.Q} (hs : StuckAt M sem E D σ q q') :
    StuckAt M sem E D σ' q q' :=
  SyncM.proof_stuck hW hM hE hI hsem hQt hle hS hK hK' htD hG' hSp hs

/-- **Two pools that go on with two continuations: the five clauses.**  The pool `σ` is `σ₀` followed by
`d`, and `σ'` is `σ₀` followed by `d'`.  The thread `t` of `σ₀` returns `z` with a part of `Qt`, where `d z ≤ d' z` on
runs; no other thread returns.  No run of `σ` and none of `σ'` beside `E` comes to a fault. -/
theorem SyncM.poolLeR (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hQt : ∀ D₁ D₂, D₁ ⊆ D₂ → Qt D₁ ⊆ Qt D₂)
    (hle : ∀ D z p, (z, p) ∈ Qt D → LeR M sem Sp D (d z) (d' z) p) {q : E.Q}
    (hS : SyncM M sem d d' t Qt D σ₀ σ σ' (E.part q)) (hK : Known E D σ q)
    (hK' : Known E D σ' q) (htD : t ∈ D) (hG : Sound M sem E (D, σ, q))
    (hG' : Sound M sem E (D, σ', q)) (hSp : StopOk sem Sp (σ.tok.val t)) :
    PoolLeR M sem E D σ σ' q :=
  SyncM.proof_poolLeR hW hM hE hI hsem hQt hle hS hK hK' htD hG hG' hSp

end SyncRev

/-! ## The congruences -/

/-- The pool of one thread, whose tree goes on with `d` and with `d'` at its results on the right: the
tree before the continuations is safe for `Q`.  Nothing is asked of the tree that goes on. -/
theorem SyncM.one {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z)}
    {d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y} {p g : Part 𝔸 W Fml}
    {Q : Finset 𝔸 → Set ((Y ⊕ Z) × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hc : M.SafeDRev sem Q Sp D c p) {T : Tbl 𝔸 W Fml} {t : 𝔸} {o : Option Fml}
    (hSp : StopOk sem Sp o)
    (hF : Fits sem (Cfg.one T t (Tree.bind c (Sum.elim Tree.ret d)) p o) g) :
    SyncM M sem d d' t
      (fun D' => {e | D ⊆ D' ∧
        Supports (↑D' : Set 𝔸) (Tree.ret e.1 : Tree (thrSigF 𝔸 Fml S).R Z) ∧
        (Sum.inr e.1, e.2) ∈ Q D'})
      D (Cfg.one T t c p o) (Cfg.one T t (Tree.bind c (Sum.elim Tree.ret d)) p o)
      (Cfg.one T t (Tree.bind c (Sum.elim Tree.ret d')) p o) g :=
  SyncM.proof_one hc hSp hF

/-- **`c ; [ret, d] ≤ c ; [ret, d']`, on runs.**  Let `c` be safe for `Q`.  Let `d z ≤ d' z` on runs at each part that
`c` can exit with at the result `z` on the right, knowing the names known then, or more.  Then the
tree `c` followed by `d` is below `c` followed by `d'`, on runs. -/
theorem LeR.bind_elim (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ Z)} {d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {p : Part 𝔸 W Fml} {Q : Finset 𝔸 → Set ((Y ⊕ Z) × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂) (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    {sd : Finset 𝔸}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hd' : FunSupports (↑sd : Set 𝔸) d') (hsd : sd ⊆ D)
    (hc : M.SafeDRev sem Q Sp D c p)
    (hle : ∀ D' z p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R Z) →
      (Sum.inr z, p') ∈ Q D' → LeR M sem Sp D' (d z) (d' z) p') :
    LeR M sem Sp D (Tree.bind c (Sum.elim Tree.ret d)) (Tree.bind c (Sum.elim Tree.ret d')) p :=
  LeR.proof_bind_elim hW hM hE hI hsem hQ hSpm hd hd' hsd hc hle

/-- **Sequencing on the right, on runs: `c ; d ≤ c ; d'`** (refinement.md 4.13, R2).  Let `c` be safe for `Q`.
Let `d z ≤ d' z` on runs at each part that `c` can exit with at the result `z`, knowing the names known
then, or more.  Then `c ; d ≤ c ; d'` on runs.  The trees may stop their thread with a part of `Sp`,
which grows with the names. -/
theorem LeR.bind_right (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R Z} {d d' : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {p : Part 𝔸 W Fml} {Q : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hQ : ∀ D₁ D₂, D₁ ⊆ D₂ → Q D₁ ⊆ Q D₂) (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Sp D₁ ⊆ Sp D₂)
    {sd : Finset 𝔸}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hd' : FunSupports (↑sd : Set 𝔸) d') (hsd : sd ⊆ D)
    (hc : M.SafeDRev sem Q Sp D c p)
    (hle : ∀ D' z p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R Z) →
      (z, p') ∈ Q D' → LeR M sem Sp D' (d z) (d' z) p') :
    LeR M sem Sp D (Tree.bind c d) (Tree.bind c d') p :=
  LeR.proof_bind_right hW hM hE hI hsem hQ hSpm hd hd' hsd hc hle

/-- **A node, on runs.**  Let the node `a` alone be safe for `Q`: `Q` has the parts that the node gives,
with its results.  Let `κ r ≤ κ' r` on runs at each of them, knowing the names known then, or more.
Then the node followed by `κ` is below the node followed by `κ'`, on runs. -/
theorem LeR.node (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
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
    (ha : M.SafeDRev sem Q Sp D (Tree.op a) p)
    (hle : ∀ D' r p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret r : Tree (thrSigF 𝔸 Fml S).R ((thrSigF 𝔸 Fml S).R a)) →
      (r, p') ∈ Q D' → LeR M sem Sp D' (κ r) (κ' r) p') :
    LeR M sem Sp D (Tree.node a κ) (Tree.node a κ') p :=
  LeR.proof_node hW hM hE hI hsem hQ hSpm hκ hκ' hsd ha hle

end Pool

end SSA
