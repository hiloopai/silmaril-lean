module

public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeR.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolSeq.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRunSafety.Thread.PoolLeRSeq

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLeRSeq.lean
   Revision 1df3cb17934d33043540b19d20eeca6dc938c1b3. See docs/ssa/ssa-v2/krishnaswami-run-safety.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Y] in
/-- The pool of a state that a run comes to fits. -/
theorem fits_reach {E : Env 𝔸 W Fml Y} {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}
    (hr : (sys M sem E).Reach u u') (hF : Fits sem u.2.1 (E.part u.2.2)) :
    Fits sem u'.2.1 (E.part u'.2.2) :=
  proof_fits_reach hr hF

section Resume

variable {E : Env 𝔸 W Fml Y} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {F : E.Q → Prop}
  {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}

omit [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
theorem dead_resume_iff :
    (sys M sem (E.resume M sem d F)).Dead v ↔
      ((W3r M sem E d).apart fun v => F v.2.2.2.2).Dead v :=
  proof_dead_resume_iff

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] in
/-- The forward relation gives the relation back, with the names of the second reading. -/
theorem FRelOf.brel {I : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q → Prop}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (h : FRelOf sem E I d u v) :
    BRel sem E d v (v.1, u.2.1, u.2.2) :=
  FRelOf.proof_brel h

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] in
/-- The relation back, where no result waits, is the forward relation, with the names of the second
reading. -/
theorem BRel.frel {I : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q → Prop}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (hB : BRel sem E d v u) (ho : v.2.1.out.dom = ∅)
    (hI : I (v.1, u.2.1, u.2.2)) : FRelOf sem E I d (v.1, u.2.1, u.2.2) v :=
  BRel.proof_frel hB ho hI

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] in
/-- The first reading knows the names of the second. -/
theorem BRel.names {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (hB : BRel sem E d v u) :
    u.1 ⊆ v.1 :=
  BRel.proof_names hB

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] in
/-- The threads of the two pools of the second reading are threads of the first. -/
theorem BRel.pool_sub {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (hB : BRel sem E d v u) :
    v.2.1.pool.dom ⊆ u.2.1.pool.dom ∧ v.2.2.1.pool.dom ⊆ u.2.1.pool.dom :=
  BRel.proof_pool_sub hB

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] in
/-- A thread of the first reading is a thread or a result of the first pool of the second, or a
thread of the pool beside `E`. -/
theorem BRel.pool_cases {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (hB : BRel sem E d v u) {a : 𝔸}
    (ha : a ∈ u.2.1.pool.dom) :
    a ∈ v.2.1.pool.dom ∪ v.2.1.out.dom ∨ a ∈ v.2.2.1.pool.dom :=
  BRel.proof_pool_cases hB ha

omit [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
/-- **A result that waits is taken.**  The first pool has a result in its outbox: the environment that
goes on takes it. -/
theorem brel_take {D₁ : Finset 𝔸} {σ₁ : Cfg 𝔸 S W Fml Z} {σ₂ : Cfg 𝔸 S W Fml Y}
    {g₁ : Part 𝔸 W Fml} {q : E.Q} {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}
    (hB : BRel sem E d (D₁, σ₁, (σ₂, g₁, q)) u) (hfit : Fits sem σ₁ g₁) {s : 𝔸} {y : Z}
    {r : Part 𝔸 W Fml} (ho : σ₁.out.val s = some (y, r)) :
    ∃ v', (W3r M sem E d).b (D₁, σ₁, (σ₂, g₁, q)) v' :=
  proof_brel_take hB hfit ho

omit [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
/-- In a dead state no result waits. -/
theorem brel_dead_out {D₁ : Finset 𝔸} {σ₁ : Cfg 𝔸 S W Fml Z} {σ₂ : Cfg 𝔸 S W Fml Y}
    {g₁ : Part 𝔸 W Fml} {q : E.Q} {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}
    (hB : BRel sem E d (D₁, σ₁, (σ₂, g₁, q)) u) (hfit : Fits sem σ₁ g₁)
    (hd : (W3r M sem E d).joined.Dead (D₁, σ₁, (σ₂, g₁, q))) : σ₁.out.dom = ∅ :=
  proof_brel_dead_out hB hfit hd

end Resume

/-! ## The fifth clause, for two pools in the order beside every environment that goes on -/

section Core

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}
  {D : Finset 𝔸} {σ₁ σ₁' : Cfg 𝔸 S W Fml Z} {x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q}
  {u u₂ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}

/-- **Where the pool that goes on after `σ₁` is stuck, the pool that goes on after `σ₁'` is.**  The pool
`σ₁'` shows what `σ₁` shows beside the environment that goes on, and is stuck where `σ₁` is.  No run of
either pool that goes on comes to a fault. -/
theorem seq_stuck (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hle : PoolLe M sem (E.resume M sem d fun _ => False) D σ₁ σ₁' x)
    (hst : ∀ x', StuckAt M sem (E.resume M sem d fun _ => False) D σ₁ x x' →
      StuckAt M sem (E.resume M sem d fun _ => False) D σ₁' x x')
    (hR : FRelOf sem E (Sound M sem E) d u (D, σ₁, x)) (hB : BRel sem E d (D, σ₁', x) u₂)
    (hfit : Fits sem σ₁' x.2.1)
    (hK₁ : Known (E.resume M sem d fun _ => False) D σ₁' x)
    (hK₂ : Known E u₂.1 u₂.2.1 u₂.2.2) (hG₂ : Sound M sem E u₂) {q' : E.Q}
    (h : StuckAt M sem E u.1 u.2.1 u.2.2 q') : StuckAt M sem E u₂.1 u₂.2.1 u₂.2.2 q' :=
  proof_seq_stuck hW hM hE hsem hle hst hR hB hfit hK₁ hK₂ hG₂ h

end Core

/-! ## Sequencing on the left -/

section Left

variable {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R Z}
  {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}

/-- **Sequencing on the left, the fifth clause, with the invariant.**  If `c'` shows what `c` shows at
`p` and is stuck where `c` is, the pool of the one thread `c' ; d` is stuck where the pool of `c ; d` is,
beside an environment with which no run of either pool comes to a fault. -/
theorem ShowsLe.bind_left_stuck (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {sd : Finset 𝔸} (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D) (h : ShowsLe M sem D c c' p)
    (hst : ShowsStuckS M sem (fun _ => ∅) D c c' p) (hc' : Supports (↑D : Set 𝔸) c')
    (hsup : Supports (↑D : Set 𝔸) (Tree.bind c d)) (hsup' : Supports (↑D : Set 𝔸) (Tree.bind c' d))
    {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {D₁ : Finset 𝔸} {q : E.Q} {t : 𝔸}
    {T : Tbl 𝔸 W Fml} {o : Option Fml} (hD : D ⊆ D₁) (hK : Start E D₁ T t p o q)
    (hF : Fits sem (Cfg.one T t (Tree.bind c d) p o) (E.part q))
    (hG : Sound M sem E (D₁, Cfg.one T t (Tree.bind c d) p o, q))
    (hG' : Sound M sem E (D₁, Cfg.one T t (Tree.bind c' d) p o, q)) {q' : E.Q}
    (hs : StuckAt M sem E D₁ (Cfg.one T t (Tree.bind c d) p o) q q') :
    StuckAt M sem E D₁ (Cfg.one T t (Tree.bind c' d) p o) q q' :=
  ShowsLe.proof_bind_left_stuck hW hM hE hI hsem hd hsd h hst hc' hsup hsup' hD hK hF hG hG' hs

/-- **Sequencing on the left, on runs: `c ; d ≤ c' ; d`** (refinement.md 4.13, R1).  If `c ≤ c'` on runs at
`p`, for a thread that does not stop, the names known support `d`, and `c ; d` and `c' ; d` are valid on runs
with `p`, for `Sp` at `stop`, then `c ; d ≤ c' ; d` on runs at `p`. -/
theorem LeRet.bind_left (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {sd : Finset 𝔸}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D) (h : LeRet M sem D c c' p)
    (hv : ValidRuns M sem (fun _ => Set.univ) Sp D (Tree.bind c d) p)
    (hv' : ValidRuns M sem (fun _ => Set.univ) Sp D (Tree.bind c' d) p) :
    LeR M sem Sp D (Tree.bind c d) (Tree.bind c' d) p :=
  LeRet.proof_bind_left hW hM hE hI hsem hd hsd h hv hv'

/-- **Sequencing on the left, on runs, for `≃`.** -/
theorem EquivRet.bind_left (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {sd : Finset 𝔸}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D) (h : EquivRet M sem D c c' p)
    (hv : ValidRuns M sem (fun _ => Set.univ) Sp D (Tree.bind c d) p)
    (hv' : ValidRuns M sem (fun _ => Set.univ) Sp D (Tree.bind c' d) p) :
    EquivR M sem Sp D (Tree.bind c d) (Tree.bind c' d) p :=
  ⟨LeRet.bind_left hW hM hE hI hsem hd hsd h.1 hv hv',
    LeRet.bind_left hW hM hE hI hsem hd hsd h.2 hv' hv⟩

end Left

end Pool

end SSA
