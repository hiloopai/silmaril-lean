module

public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolValidSeq.Defs
import Silmaril.Proofs.SSA.KrishnaswamiGuarded.Thread.PoolValidSeq

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolValidSeq.lean
   Revision 899e2461a94d6d3108c5cbcc73d59fafacb5d69e. See docs/ssa/ssa-v2/krishnaswami-guarded.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X X' Y Z : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

/-! ## A fault of a thread is of its root -/

section Root

variable {D : Finset 𝔸} {p : Part 𝔸 W Fml} {o : Option Fml}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
/-- `⊥` does not fault. -/
theorem not_thrFault_bot :
    ¬ ThrFault M sem D (⊥ : Tree (thrSigF 𝔸 Fml S).R X) p o :=
  proof_not_thrFault_bot

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
/-- **A fault of a thread is of its root**: a tree with the same root faults, whatever follows. -/
theorem ThrFault.of_root {α : (thrSigF 𝔸 Fml S).Act}
    {κ : (thrSigF 𝔸 Fml S).R α → Tree (thrSigF 𝔸 Fml S).R X}
    (κ' : (thrSigF 𝔸 Fml S).R α → Tree (thrSigF 𝔸 Fml S).R X')
    (h : ThrFault M sem D (Tree.node α κ) p o) : ThrFault M sem D (Tree.node α κ') p o :=
  ThrFault.proof_of_root κ' h

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
/-- **A fault of a tree that goes on is a fault of the tree**, if it has not returned. -/
theorem ThrFault.of_bind {a : Tree (thrSigF 𝔸 Fml S).R Z} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    (hnr : ∀ y, a ≠ Tree.ret y) (h : ThrFault M sem D (Tree.bind a d) p o) :
    ThrFault M sem D a p o :=
  ThrFault.proof_of_bind hnr h

end Root

/-! ## A thread at `ret`, in a valid state -/

section Ret

variable [Nominal 𝔸 X] {E : Env 𝔸 W Fml X} {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {t : 𝔸} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q}
  {s : 𝔸} {x : X} {p : Part 𝔸 W Fml}

/-- **In a valid state a thread at `ret` is the thread `t`, and its result is in the postcondition**,
at the names that are known when it has returned. -/
theorem Valid.ret_out {z : Part 𝔸 W Fml} (h : Valid M sem E Post Sp t (D, σ, q))
    (hF : FitsAt sem σ (E.part q) z) (hs : σ.pool.val s = some (Tree.ret x, p)) :
    s = t ∧ (x, p) ∈ Post (D ∪ ∅ ∪ supp z.1) :=
  Valid.proof_ret_out h hF hs

/-- In a valid state a thread at `ret` is the thread `t`. -/
theorem Valid.ret_id (h : Valid M sem E Post Sp t (D, σ, q))
    (hs : σ.pool.val s = some (Tree.ret x, p)) : s = t :=
  Valid.proof_ret_id h hs

/-- **The rule of `ret`.**  A result is valid on runs with its part, if they are in the postcondition
knowing more. -/
theorem ValidRuns.ret
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X))
    (h : ∀ D', D ⊆ D' → (x, p) ∈ Post D') : ValidRuns M sem Post Sp D (Tree.ret x) p :=
  ValidRuns.proof_ret hx h

end Ret

variable [Nominal 𝔸 Y] [Nominal 𝔸 Z]

section Seq

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
  {Mid : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)} {Post : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {t : 𝔸} {o : Option Fml} {D₀ : Finset 𝔸}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
/-- A thread of the pool that goes on, on the left in the first reading, does not fault if its
thread in `σ₁` does not: it has not returned. -/
theorem cont_nofault {D : Finset 𝔸} {σ₁ : Cfg 𝔸 S W Fml Z} {ρ₁ : Cfg 𝔸 S W Fml Y}
    (hP : PRel (Cont d) NoRes σ₁ ρ₁) (hnr : ∀ s y p, σ₁.pool.val s ≠ some (Tree.ret y, p))
    (hn : ¬ LFault M sem D σ₁) {s : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    (hs : ρ₁.pool.val s = some (c, p)) : ¬ ThrFault M sem D c p (σ₁.tok.val s) :=
  proof_cont_nofault hP hnr hn hs

variable {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}

/-- **A state with the two readings is as validity of `c ; d` asks.**  A thread on the left in the first
reading has not returned, so it faults or is at `stop` there too; a thread or a result on the
right in the first is on the left in the second. -/
theorem SeqInv.okAt (h : SeqInv M sem E d Mid Post Sp t o D₀ u) :
    OkAt M sem Post Sp t u.1 u.2.1 :=
  SeqInv.proof_okAt h

omit [Nominal 𝔸 Y] [Nominal 𝔸 Z] [MulAction (FinPerm 𝔸) E.Q] in
/-- A transition of the reading beside the environment that goes on is a transition of its
system. -/
theorem resume_tr
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}
    (h : (W3r M sem E d).joined.tr v v') :
    (sys M sem (E.resume M sem d fun _ => False)).tr v v' :=
  proof_resume_tr h

omit [Nominal 𝔸 Y] [MulAction (FinPerm 𝔸) E.Q] in
/-- A transition of the reading beside `E` with a pool is a transition of its system. -/
theorem beside_tr
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}
    (h : (W3 M sem E).joined.tr v v') :
    (sys M sem (E.beside M sem fun _ => False)).tr v v' :=
  proof_beside_tr h

section Tr

variable (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant) (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
  (hSp : StopOk sem Sp o)
  (hk : ∀ D' z r, D₀ ⊆ D' → Supports (↑D' : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R Z) →
    (z, r) ∈ Mid D' → ValidRuns M sem Post Sp D' (d z) r)

include hW hM hE hI hsem hSp hk

/-- **The first reading, with a thread that may be at `ret`, gives the two readings.**  If no thread of `σ₁` is
at `ret`, it is the first case.  Otherwise the thread is `t`: it returns and its result `(y, r)` goes on, validity
of `c` says it is in `Mid`, and the thread at `d y` beside `E` with the others is a start that is valid for `Post`. -/
theorem SeqInv.of_first {D : Finset 𝔸} {σ ρ₁ σ₂ : Cfg 𝔸 S W Fml Y} {σ₁ : Cfg 𝔸 S W Fml Z}
    {g₁ : Part 𝔸 W Fml} {q : E.Q} (hD₀ : D₀ ⊆ D) (hK : Known E D σ q)
    (hP : PRel (Cont d) NoRes σ₁ ρ₁) (hJ : JRel sem E (D, σ, q) (D, ρ₁, (σ₂, g₁, q)))
    (hA : Valid M sem (E.resume M sem d fun _ => False) Mid Sp t (D, σ₁, (σ₂, g₁, q)))
    (he : σ₂.pool.dom ∪ σ₂.out.dom = ∅) (htok : t ∈ σ.pool.dom → σ.tok.val t = o)
    (htD : t ∈ D) : SeqInv M sem E d Mid Post Sp t o D₀ (D, σ, q) :=
  SeqInv.proof_of_first hW hM hE hI hsem hSp hk hD₀ hK hP hJ hA he htok htD

/-- **A transition of the pool that goes on keeps the two readings.**  It is a transition of each.  In
the first case the thread that steps is on the left, and the state after is the first reading, with
a thread that may be at `ret` (`SeqInv.of_first`).  In the second, a thread that steps on the right in one
reading is on the left in the other, which is in order; and a thread of `σ₁` does not come to
`ret`, for it would be `t`. -/
theorem SeqInv.tr (h : SeqInv M sem E d Mid Post Sp t o D₀ u) (ht : (sys M sem E).tr u u') :
    SeqInv M sem E d Mid Post Sp t o D₀ u' :=
  SeqInv.proof_tr hW hM hE hI hsem hSp hk h ht

/-- Each state that the pool that goes on reaches has the two readings. -/
theorem SeqInv.reach (h : SeqInv M sem E d Mid Post Sp t o D₀ u)
    (hr : (sys M sem E).Reach u u') : SeqInv M sem E d Mid Post Sp t o D₀ u' :=
  SeqInv.proof_reach hW hM hE hI hsem hSp hk h hr

end Tr

end Seq

/-! ## The rule -/

/-- **The rule of `;`, for a triple on runs.**  If `c` is valid on runs with `p` for `Mid`, and for each result
`(z, r)` of `Mid`, knowing more names, `d z` is valid with `r` for `Post`, then `c ; d` is valid with `p` for `Post`.  The
names known support `d`.  The thread may stop with a part of `Sp` in both. -/
theorem ValidRuns.bind (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {c : Tree (thrSigF 𝔸 Fml S).R Z} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
    {Mid : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)} {Post : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D sd : Finset 𝔸} {p : Part 𝔸 W Fml}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D) (hc : ValidRuns M sem Mid Sp D c p)
    (hk : ∀ D' z r, D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R Z) → (z, r) ∈ Mid D' →
      ValidRuns M sem Post Sp D' (d z) r) :
    ValidRuns M sem Post Sp D (Tree.bind c d) p :=
  ValidRuns.proof_bind hW hM hE hI hsem hd hsd hc hk

end Pool

end SSA
