module

public import Silmaril.SSA.Krishnaswami.Thread.PoolResume.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolRename.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PoolSeq

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolSeq.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Sequencing on the left (theorems.md (P4), `c ≤ c'` gives `c ; d ≤ c' ; d`)

The pool of `c ; d` beside `E` is the pool of `c` beside the environment `E.resume M sem d F`, which takes the
result `z` of `c` and goes on with the thread `d z` (`resume_split`).  The order gives the run of the pool
of `c'` beside that environment, and that run is a run of the pool of `c' ; d` beside `E` (`resume_merge`).
The proof is that of (P3) in `PoolReplace`, with the pool beside `E` in the place of the other threads.

* `reach_resume_iff`, `div_resume_iff`, `inf_resume_iff`: the runs of a pool beside `E.resume M sem d F` in
  the terms of `W3r M sem E d`.
* `FRel.q_eq`, `BRel.q_eq`, `FRel.end_inv`: the state of `E` and the pool at the end are the same in the two
  readings.
* `seq_reach`, `seq_ends`, `seq_infs`, `seq_div`: the finite runs, the infinite runs and the divergences, for
  two pools in the order beside every environment that goes on.
* `seq_start`: the pool of one thread `c ; d` and the pool of `c`, at the start.
* `Le.bind_left`: **(P4), sequencing on the left.**  The tree `d` may stop its thread, and the names known
  support `d`: the environment that goes on with `d` has names.  `Equiv.bind_left`: the same for `≃`.
* `Le.bind_left_of_safeD`: the same, where the safety of `c ; d` and of `c' ; d` is from the rule of
  sequencing.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- A pool with no result that waits has all its results returned. -/
theorem Unret.eq_of_empty {σ τ : Cfg 𝔸 S W Fml Z} (h : Unret ∅ σ τ) : τ = σ :=
  Unret.proof_eq_of_empty h

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- A pool followed by `d` is one pool. -/
theorem PRel.cont_func {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {σ₁ : Cfg 𝔸 S W Fml Z}
    {ρ ρ' : Cfg 𝔸 S W Fml Y} (h : PRel (Cont d) NoRes σ₁ ρ) (h' : PRel (Cont d) NoRes σ₁ ρ') :
    ρ' = ρ :=
  PRel.proof_cont_func h h'

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

/-! ## The runs beside the environment that goes on -/

section Resume

variable {E : Env 𝔸 W Fml Y} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {F : E.Q → Prop}
  {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}

omit [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
theorem reach_resume_iff :
    (sys M sem (E.resume M sem d F)).Reach v v' ↔ (W3r M sem E d).joined.Reach v v' :=
  proof_reach_resume_iff

omit [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
theorem div_resume_iff :
    (sys M sem (E.resume M sem d F)).Div v ↔
      ((W3r M sem E d).apart fun v => F v.2.2.2.2).Div v :=
  proof_div_resume_iff

omit [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
theorem inf_resume_iff :
    (sys M sem (E.resume M sem d F)).Inf v ↔
      ((W3r M sem E d).apart fun v => F v.2.2.2.2).Inf v :=
  proof_inf_resume_iff

omit [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
/-- A step of either pool, and a result that goes on, keep the state of `E`. -/
theorem w3r_keep (F : E.Q → Prop)
    (s s' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q))
    (hs : F s.2.2.2.2) (h : (W3r M sem E d).a s s' ∨ (W3r M sem E d).b s s') :
    F s'.2.2.2.2 :=
  proof_w3r_keep F s s' hs h

omit [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
/-- A move of `E` beside the two pools is a move of `E`. -/
theorem w3r_move {acc : Bool}
    {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}
    (h : (W3r M sem E d).m s acc s') : ∃ B N l, E.move s.2.2.2.2 B N l acc s'.2.2.2.2 :=
  proof_w3r_move h

omit [Nominal 𝔸 Z] in
/-- The state of `E` is the same in the two readings. -/
theorem FRel.q_eq {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (h : FRel M sem E d u v) :
    v.2.2.2.2 = u.2.2 :=
  FRel.proof_q_eq h

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] in
/-- The state of `E` is the same in the two readings. -/
theorem BRel.q_eq {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (h : BRel sem E d v u) :
    u.2.2 = v.2.2.2.2 :=
  BRel.proof_q_eq h

omit [Nominal 𝔸 Z] in
/-- A pool that goes on, with no thread: the pool beside the environment that goes on has no thread
and no result, and it is the reading of that pool only. -/
theorem FRel.end_inv {D' D₁ : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {q' : E.Q}
    {σ₁ : Cfg 𝔸 S W Fml Z} {x' : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q}
    (h : FRel M sem E d (D', σ', q') (D₁, σ₁, x')) (he : σ'.pool.dom = ∅) :
    σ₁.pool.dom = ∅ ∧
      ∀ (D₂ : Finset 𝔸) (u₂ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q),
        BRel sem E d (D₂, σ₁, x') u₂ → u₂.2 = (σ', q') :=
  FRel.proof_end_inv h he

end Resume

/-! ## Two pools in the order, beside every environment that goes on -/

section Core

variable {E : Env 𝔸 W Fml Y} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {D : Finset 𝔸}
  {σ₁ σ₁' : Cfg 𝔸 S W Fml Z} {x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q}
  {u u₂ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}

omit [Nominal 𝔸 Z] in
/-- A run of the pool that goes on after `σ₁`, to a state of `E`, is one of the pool that goes on
after `σ₁'`. -/
theorem seq_reach (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hle : PoolLe M sem (E.resume M sem d fun _ => False) D σ₁ σ₁' x)
    (hR : FRel M sem E d u (D, σ₁, x)) (hB : BRel sem E d (D, σ₁', x) u₂)
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (hr : (sys M sem E).Reach u u') :
    ∃ u₂', (sys M sem E).Reach u₂ u₂' ∧ u₂'.2.2 = u'.2.2 :=
  proof_seq_reach hW hM hle hR hB hr

omit [Nominal 𝔸 Z] in
/-- A run of the pool that goes on after `σ₁`, which ends with no thread, is one of the pool that
goes on after `σ₁'`. -/
theorem seq_ends (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hle : PoolLe M sem (E.resume M sem d fun _ => False) D σ₁ σ₁' x)
    (hR : FRel M sem E d u (D, σ₁, x)) (hB : BRel sem E d (D, σ₁', x) u₂)
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {q' : E.Q}
    (hr : (sys M sem E).Reach u (D', σ', q')) (he : σ'.pool.dom = ∅) :
    ∃ D'', (sys M sem E).Reach u₂ (D'', σ', q') :=
  proof_seq_ends hW hM hle hR hB hr he

omit [Nominal 𝔸 Z] in
/-- An infinite run of the pool that goes on after `σ₁` is one of the pool that goes on after
`σ₁'`. -/
theorem seq_infs (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hle : PoolLe M sem (E.resume M sem d fun _ => False) D σ₁ σ₁' x)
    (hR : FRel M sem E d u (D, σ₁, x)) (hB : BRel sem E d (D, σ₁', x) u₂)
    (hi : (sys M sem E).Inf u) : (sys M sem E).Inf u₂ :=
  proof_seq_infs hW hM hle hR hB hi

omit [Nominal 𝔸 Z] in
/-- A divergence of the pool that goes on after `σ₁`, after a run to a state of `E` in `F`, is one of the
pool that goes on after `σ₁'`: when no move of `E` is marked, and `E` has no move from a state in `F`. -/
theorem seq_div (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (F : E.Q → Prop)
    (hle : PoolLe M sem (E.resume M sem d F) D σ₁ σ₁' x)
    (hR : FRel M sem E d u (D, σ₁, x)) (hB : BRel sem E d (D, σ₁', x) u₂)
    (hmk : ∀ q B N l q', ¬ E.move q B N l true q')
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (hr : (sys M sem E).Reach u u') (hFu : F u'.2.2)
    (hd : (sys M sem E).Div u') :
    ∃ u₂', (sys M sem E).Reach u₂ u₂' ∧ F u₂'.2.2 ∧ (sys M sem E).Div u₂' :=
  proof_seq_div hW hM F hle hR hB hmk hstuck hr hFu hd

end Core

/-! ## (P4), sequencing on the left -/

section Left

variable {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R Z}
  {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}

omit [Nominal 𝔸 Z] in
/-- **The start.**  The pool of the one thread `c ; d` beside `E` is the pool of `c` beside the environment that
goes on, with no thread yet; and so for every `c'`. -/
theorem seq_start {E : Env 𝔸 W Fml Y} {q : E.Q} {t : 𝔸} {T : Tbl 𝔸 W Fml} {o : Option Fml}
    (htD : t ∈ D)
    (hF : Fits sem (Cfg.one T t (Tree.bind c d) p o) (E.part q)) :
    ∃ g₁ : Part 𝔸 W Fml,
      BigJoin (((((Cfg.one T t (Tree.bind c d) p o).dropThr t).dropTok t).withTbl Tbl.nil).part (E.part q))
        ((((Cfg.one T t (Tree.bind c d) p o).dropThr t).dropTok t).withTbl Tbl.nil).slots g₁ ∧
      Fits sem (Cfg.one T t c p o) g₁ ∧
      (Good M sem D (Cfg.one T t (Tree.bind c d) p o) (E.part q) →
        FRel M sem E d (D, Cfg.one T t (Tree.bind c d) p o, q)
          (D, Cfg.one T t c p o, ((((Cfg.one T t (Tree.bind c d) p o).dropThr t).dropTok t).withTbl Tbl.nil,
            g₁, q))) ∧
      ∀ c' : Tree (thrSigF 𝔸 Fml S).R Z,
        BRel sem E d (D, Cfg.one T t c' p o,
          ((((Cfg.one T t (Tree.bind c d) p o).dropThr t).dropTok t).withTbl Tbl.nil, g₁, q))
          (D, Cfg.one T t (Tree.bind c' d) p o, q) :=
  proof_seq_start htD hF

/-- **(P4), sequencing on the left: `c ; d ≤ c' ; d`.**  If `c ≤ c'` at `p`, the names known support `d`, and
`c ; d` and `c' ; d` are safe with `p`, for `Sp` at `stop`, then `c ; d ≤ c' ; d` at `p`, for a thread that may stop
with a part of `Sp`. -/
theorem Le.bind_left (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {sd : Finset 𝔸}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D) (h : Le M sem D c c' p)
    (hs : M.SafeD sem (fun _ => Set.univ) Sp D (Tree.bind c d) p)
    (hs' : M.SafeD sem (fun _ => Set.univ) Sp D (Tree.bind c' d) p) :
    LeS M sem Sp D (Tree.bind c d) (Tree.bind c' d) p :=
  Le.proof_bind_left hW hM hE hI hsem hd hsd h hs hs'

/-- **(P4), sequencing on the left, for `≃`.** -/
theorem Equiv.bind_left (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {sd : Finset 𝔸}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D) (h : Equiv M sem D c c' p)
    (hs : M.SafeD sem (fun _ => Set.univ) Sp D (Tree.bind c d) p)
    (hs' : M.SafeD sem (fun _ => Set.univ) Sp D (Tree.bind c' d) p) :
    EquivS M sem Sp D (Tree.bind c d) (Tree.bind c' d) p :=
  ⟨Le.bind_left hW hM hE hI hsem hd hsd h.1 hs hs', Le.bind_left hW hM hE hI hsem hd hsd h.2 hs' hs⟩

/-- **(P4), sequencing on the left, with the rule of sequencing.**  Let `c ≤ c'` at `p`, let `c` and `c'` be safe
for `Q`, and let `d z` be safe at each part that they can exit with at the result `z`, for `Sp` at `stop`.
Then `c ; d ≤ c' ; d` at `p`, for a thread that may stop with a part of `Sp`. -/
theorem Le.bind_left_of_safeD (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {Q : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)} {sd : Finset 𝔸}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D) (h : Le M sem D c c' p)
    (hc : M.SafeD sem Q Sp D c p) (hc' : M.SafeD sem Q Sp D c' p)
    (hk : ∀ D' z p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret z : Tree (thrSigF 𝔸 Fml S).R Z) →
      (z, p') ∈ Q D' → M.SafeD sem (fun _ => Set.univ) Sp D' (d z) p') :
    LeS M sem Sp D (Tree.bind c d) (Tree.bind c' d) p :=
  Le.bind_left hW hM hE hI hsem hd hsd h (Machine.SafeD.bind hd hsd hc hk)
    (Machine.SafeD.bind hd hsd hc' hk)

end Left

end Pool

end SSA
