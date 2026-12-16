module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLoopCong4.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Thread.PoolLoopCong4

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLoopCong4.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' C X Y Z : Type u}

/-- Another tree for the one thread. -/
theorem Cfg.setThr_oneD16 (T : Tbl 𝔸 W Fml) (t : 𝔸) (c c' : Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 W Fml) (o : Option Fml) :
    (Cfg.one T t c p o).setThr t c' p = Cfg.one T t c' p o :=
  Cfg.proof_setThr_oneD16 T t c c' p o

/-- The ids of the pool of one thread. -/
theorem Cfg.one_idsD16 {D : Finset 𝔸} (T : Tbl 𝔸 W Fml) {t : 𝔸} (ht : t ∈ D)
    (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) (o : Option Fml) :
    (Cfg.one T t c p o).pool.dom ∪ (Cfg.one T t c p o).out.dom ⊆ D :=
  Cfg.proof_one_idsD16 T ht c p o

/-- The pool of one thread has no result. -/
theorem Cfg.one_outD16 (T : Tbl 𝔸 W Fml) (t : 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 W Fml) (o : Option Fml) : (Cfg.one T t c p o).out.dom = ∅ :=
  Cfg.proof_one_outD16 T t c p o

/-- Two pools of one thread, with trees in a relation. -/
theorem prel_singleD16 {Rt : Tree (thrSigF 𝔸 Fml S).R X → Tree (thrSigF 𝔸 Fml S).R Z → Prop}
    {Rx : X → Z → Prop} (T : Tbl 𝔸 W Fml) (t : 𝔸) (p : Part 𝔸 W Fml) (o : Option Fml)
    {w : Tree (thrSigF 𝔸 Fml S).R X} {w' : Tree (thrSigF 𝔸 Fml S).R Z} (h : Rt w w') :
    PRel Rt Rx (Cfg.one T t w p o) (Cfg.one T t w' p o) :=
  proof_prel_singleD16 T t p o h

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- Its ids are ids of the pool. -/
theorem Cfg.sans_idsD16 (σ : Cfg 𝔸 S W Fml X) (t : 𝔸) :
    (σ.sansD16 t).pool.dom ∪ (σ.sansD16 t).out.dom ⊆ σ.pool.dom ∪ σ.out.dom :=
  Cfg.proof_sans_idsD16 σ t

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 A']
  [Nominal 𝔸 C] [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z] {M : Machine 𝔸 S W}

omit [Infinite 𝔸] in
/-- A support of a value supports the tree that returns it. -/
theorem supports_ret_selfD16 {s : Set 𝔸} {x : X} (h : Supports s x) :
    Supports s (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) :=
  proof_supports_ret_selfD16 h

/-- The pool of one thread that is safe for the results in `Q`, and does not stop, is good for a
thread that only returns, in `Q`. -/
theorem goodQ_oneD16 {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {D : Finset 𝔸} {T : Tbl 𝔸 W Fml}
    {t : 𝔸} {w : Tree (thrSigF 𝔸 Fml S).R X} {p g : Part 𝔸 W Fml} {o : Option Fml}
    (hF : Fits sem (Cfg.one T t w p o) g) (hs : M.SafeDRev sem Q (fun _ => ∅) D w p) :
    GoodQRev M sem (only t Q) D (Cfg.one T t w p o) g :=
  proof_goodQ_oneD16 hF hs

/-- The pool of one thread that is safe for the results in `Q` is good for a thread that only
returns, in `Q`, and has no result. -/
theorem kept_oneD16 {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {D : Finset 𝔸} {T : Tbl 𝔸 W Fml}
    {t : 𝔸} {w : Tree (thrSigF 𝔸 Fml S).R X} {p g : Part 𝔸 W Fml} {o : Option Fml}
    (hF : Fits sem (Cfg.one T t w p o) g) (hs : M.SafeDRev sem Q (fun _ => ∅) D w p) :
    KeptRev M sem t Q D (Cfg.one T t w p o) g :=
  proof_kept_oneD16 hF hs

/-- A support of a pool has its ids. -/
theorem Cfg.ids_of_supportsD16 {s : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}
    (h : Supports (↑s : Set 𝔸) σ) : σ.pool.dom ∪ σ.out.dom ⊆ s :=
  Cfg.proof_ids_of_supportsD16 h

/-! ## The two readings -/

section Readings

variable {E : Env 𝔸 W Fml Y} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
/-- The names known beside `E` are known in the reading. -/
theorem BRel.subD16 {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (h : BRel sem E d v u) : u.1 ⊆ v.1 :=
  BRel.proof_subD16 h

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- What a pool shows beside an environment, another shows, if it is above it. -/
theorem PoolLe.xleD16 {E : Env 𝔸 W Fml X} {D : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X} {q : E.Q}
    (h : PoolLe M sem E D σ σ' q) :
    Sys.XLe (sys M sem E) (sys M sem E) (D, σ, q) (D, σ', q) :=
  PoolLe.proof_xleD16 h

end Readings

/-! ## A thread of a pool, apart -/

section Split

variable {E : Env 𝔸 W Fml Y} {σ : Cfg 𝔸 S W Fml Y} {t : 𝔸}
  {c₀ : Tree (thrSigF 𝔸 Fml S).R Y} {p g₁ : Part 𝔸 W Fml} {q : E.Q}
  {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
/-- The part of the environment that has the other threads beside it. -/
theorem split_sideD16 (ht : σ.pool.val t = some (c₀, p)) (hfit : Fits sem σ (E.part q)) :
    ∃ g₁ : Part 𝔸 W Fml, BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁ := by
  obtain ⟨g₁, hside, -, -⟩ := replace_start ht hfit
  exact ⟨g₁, hside⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
/-- The pool of the one thread fits beside it, whatever its tree. -/
theorem split_fitsD16 (ht : σ.pool.val t = some (c₀, p)) (hfit : Fits sem σ (E.part q))
    (hside : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁)
    (w : Tree (thrSigF 𝔸 Fml S).R Z) :
    Fits sem (Cfg.one σ.toTbl t w p (σ.tok.val t)) g₁ :=
  proof_split_fitsD16 ht hfit hside w

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
/-- **A thread of a pool, apart: the reading back.**  The pool of the one thread `t` at `w`, beside the
environment that goes on with `d` and has the other threads beside it, is the pool with `w ; d` for
`t`. -/
theorem split_brelD16 (ht : σ.pool.val t = some (c₀, p)) (hfit : Fits sem σ (E.part q))
    (hside : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁) {D D₁ : Finset 𝔸}
    (hD : D ⊆ D₁) (hids : σ.pool.dom ∪ σ.out.dom ⊆ D₁) (w : Tree (thrSigF 𝔸 Fml S).R Z) :
    BRel sem E d (D₁, Cfg.one σ.toTbl t w p (σ.tok.val t), (σ.sansD16 t, g₁, q))
      (D, σ.setThr t (Tree.bind w d) p, q) :=
  proof_split_brelD16 ht hfit hside hD hids w

omit [Nominal 𝔸 Z] in
/-- **A thread of a pool, apart: the reading forth.** -/
theorem split_frelD16 (ht : σ.pool.val t = some (c₀, p)) (hfit : Fits sem σ (E.part q))
    (hside : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁) {D : Finset 𝔸}
    (hids : σ.pool.dom ∪ σ.out.dom ⊆ D) (w : Tree (thrSigF 𝔸 Fml S).R Z)
    (hG : GoodRev M sem D (σ.setThr t (Tree.bind w d) p) (E.part q)) :
    FRelRev M sem E d (D, σ.setThr t (Tree.bind w d) p, q)
      (D, Cfg.one σ.toTbl t w p (σ.tok.val t), (σ.sansD16 t, g₁, q)) :=
  proof_split_frelD16 ht hfit hside hids w hG

end Split

section Hyp

variable {JL : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {JR : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {K₀ : Set (A × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')}
  {lam : A → C} {rho : A' → C}

/-- The hypotheses, with more names. -/
theorem LoopHypD16.mono {sd' : Finset 𝔸} (H : LoopHypD16 M sem JL JR K₀ sd c c' lam rho)
    (h : sd ⊆ sd') : LoopHypD16 M sem JL JR K₀ sd' c c' lam rho :=
  LoopHypD16.proof_mono H h

/-- The permutations that fix the names of the loops keep what the environment may go on with. -/
theorem LoopHypD16.goes_smul (H : LoopHypD16 M sem JL JR K₀ sd c c' lam rho) (π : FinPerm 𝔸)
    (hπ : ∀ a ∈ sd, π a = a) (z : Y ⊕ C) (r : Part 𝔸 W Fml)
    (u : Tree (thrSigF 𝔸 Fml S).R Y) (h : GoesD16 K₀ c lam z r u) :
    GoesD16 K₀ c lam (π • z) (π • r) (π • u) :=
  LoopHypD16.proof_goes_smul H π hπ z r u h

/-- A tree that the environment may go on with has the names of the result, of its part, and of the
loops. -/
theorem LoopHypD16.goes_supports (H : LoopHypD16 M sem JL JR K₀ sd c c' lam rho) (z : Y ⊕ C)
    (r : Part 𝔸 W Fml) (u : Tree (thrSigF 𝔸 Fml S).R Y) (h : GoesD16 K₀ c lam z r u)
    (s : Finset 𝔸) (hs : sd ⊆ s) (hz : supp z ⊆ s) (hr : supp r ⊆ s) :
    Supports (↑s : Set 𝔸) u :=
  LoopHypD16.proof_goes_supports H z r u h s hs hz hr

end Hyp

/-! ## The prefix -/

/-- **A finite run of a pool that goes on with the loop of `c`, from a first pool whose thread `t` is
at a result on the right, is a run of the first pool with enough rounds of `c` for `t`, beside the
gate**, from any flag: to a first pool that, with the state of the environment that goes on, is the pool
at the end. -/
theorem loop_prefixD16 (hW : NomSepAlg.W1 𝔸 W) {E : Env 𝔸 W Fml Y}
    {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {Q : Finset 𝔸 → Set ((Y ⊕ A) × Part 𝔸 W Fml)} {D : Finset 𝔸}
    {σ₁ : Cfg 𝔸 S W Fml (Y ⊕ A)} {x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q} {a : A}
    {r : Part 𝔸 W Fml} {σc : Cfg 𝔸 S W Fml Y} {qc : E.Q} {t : 𝔸}
    (hthr : σ₁.pool.val t = some (Tree.ret (Sum.inr a), r))
    (hgood : GoodQRev M sem (only t Q) D σ₁ x.2.1) (hout : σ₁.out.dom = ∅)
    (hleft : FRelRev M sem E (Tree.go c) (D, σc, qc) (D, σ₁, x))
    (hsafe : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.dagger c a) r)
    (F : E.Q → Prop) (b : Bool)
    {u₁ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (hr : (sys M sem E).Reach (D, σc, qc) u₁) :
    ∃ n : ℕ, ∀ m, n ≤ m → ∃ (D₁ : Finset 𝔸) (τ₁ : Cfg 𝔸 S W Fml (Y ⊕ A))
        (x₁ : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) (b₁ : Bool),
      (sys M sem (E.loop M sem c F)).Reach (D, σ₁.setThr t (Tree.rounds c m a) r, (x, b))
        (D₁, τ₁, (x₁, b₁)) ∧
      FRelRev M sem E (Tree.go c) u₁ (D₁, τ₁, x₁) :=
  proof_loop_prefixD16 hW hthr hgood hout hleft hsafe F b hr

section BdryD16

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {JL : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {JR : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {K₀ : Set (A × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')}
  {lam : A → C} {rho : A' → C} {t : 𝔸} {D_R D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q}
  {a : A} {b : A'} {p g₁ : Part 𝔸 W Fml}

namespace BdryD16

omit [Nominal 𝔸 C] in
theorem tid (hB : BdryD16 M sem E JL JR sd c' lam rho t D_R D σ q a b p) : t ∈ D :=
  proof_tid hB

omit [Nominal 𝔸 C] in
theorem part (hB : BdryD16 M sem E JL JR sd c' lam rho t D_R D σ q a b p) : supp p ⊆ D :=
  proof_part hB

omit [Nominal 𝔸 C] in
theorem ids (hB : BdryD16 M sem E JL JR sd c' lam rho t D_R D σ q a b p) :
    σ.pool.dom ∪ σ.out.dom ⊆ D :=
  proof_ids hB

/-- The loop of `c` is safe. -/
theorem safeL (H : LoopHypD16 M sem JL JR K₀ sd c c' lam rho)
    (hB : BdryD16 M sem E JL JR sd c' lam rho t D_R D σ q a b p) :
    M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.dagger c a) p :=
  proof_safeL H hB

/-- The pool of the first loop is good. -/
theorem goodL (H : LoopHypD16 M sem JL JR K₀ sd c c' lam rho)
    (hB : BdryD16 M sem E JL JR sd c' lam rho t D_R D σ q a b p) :
    GoodRev M sem D (σ.setThr t (Tree.dagger c a) p) (E.part q) :=
  proof_goodL H hB

omit [Nominal 𝔸 C] in
/-- The names of the pool of the one thread. -/
theorem sup_one (hB : BdryD16 M sem E JL JR sd c' lam rho t D_R D σ q a b p)
    {w : Tree (thrSigF 𝔸 Fml S).R Z} (hw : Supports (↑D : Set 𝔸) w) :
    Supports (↑D : Set 𝔸) (Cfg.one σ.toTbl t w p (σ.tok.val t)) :=
  proof_sup_one hB hw

omit [Nominal 𝔸 C] in
/-- The names of the state of the environment that goes on. -/
theorem sup_state (hB : BdryD16 M sem E JL JR sd c' lam rho t D_R D σ q a b p)
    (hside : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁) :
    Supports (↑D : Set 𝔸) ((σ.sansD16 t, g₁, q) : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) :=
  proof_sup_state hB hside

/-- **The pool of the first loop, with `t` apart, at a result on the right.** -/
theorem frelL (H : LoopHypD16 M sem JL JR K₀ sd c c' lam rho)
    (hB : BdryD16 M sem E JL JR sd c' lam rho t D_R D σ q a b p)
    (hside : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁) :
    FRelRev M sem E (Tree.go c) (D, σ.setThr t (Tree.dagger c a) p, q)
      (D, Cfg.one σ.toTbl t (Tree.ret (Sum.inr a)) p (σ.tok.val t), (σ.sansD16 t, g₁, q)) :=
  proof_frelL H hB hside

omit [Nominal 𝔸 C] in
/-- **The pool, with `t` apart, at rounds of `c'`.** -/
theorem brelR (hB : BdryD16 M sem E JL JR sd c' lam rho t D_R D σ q a b p)
    (hside : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁) (m : ℕ) :
    BRel sem E (Tree.go c') (D, Cfg.one σ.toTbl t (Tree.rounds c' m b) p (σ.tok.val t),
      (σ.sansD16 t, g₁, q)) (D_R, σ, q) := by
  have h := split_brelD16 (d := Tree.go c') hB.thr hB.good.fits hside hB.sub hB.ids
    (Tree.rounds c' m b)
  rwa [Tree.rounds_go, Cfg.setThr_self hB.thr] at h

/-- **A finite run of the pool of the first loop is a run of the one thread with enough rounds of
`c`, beside the gate**, from any flag: to a first pool that, with the state of the environment that
goes on, is the pool at the end. -/
theorem «prefix» (H : LoopHypD16 M sem JL JR K₀ sd c c' lam rho)
    (hB : BdryD16 M sem E JL JR sd c' lam rho t D_R D σ q a b p)
    (hside : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁) (F : E.Q → Prop)
    (fl : Bool) {u₁ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}
    (hr : (sys M sem E).Reach (D, σ.setThr t (Tree.dagger c a) p, q) u₁) :
    ∃ n : ℕ, ∀ m, n ≤ m → ∃ (D₁ : Finset 𝔸) (τ₁ : Cfg 𝔸 S W Fml (Y ⊕ A))
        (x₁ : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) (b₁ : Bool),
      (sys M sem (E.loop M sem c F)).Reach
        (D, Cfg.one σ.toTbl t (Tree.rounds c m a) p (σ.tok.val t), ((σ.sansD16 t, g₁, q), fl))
        (D₁, τ₁, (x₁, b₁)) ∧
      FRelRev M sem E (Tree.go c) u₁ (D₁, τ₁, x₁) :=
  proof_prefix H hB hside F fl hr

/-- The one thread with rounds of `c'` is good for a thread that only returns, in the invariant, and
has no result. -/
theorem keptR (H : LoopHypD16 M sem JL JR K₀ sd c c' lam rho)
    (hB : BdryD16 M sem E JL JR sd c' lam rho t D_R D σ q a b p)
    (hside : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁) (m : ℕ) :
    KeptRev M sem t (fun D => sumPost Set.univ (JR D)) D
      (Cfg.one σ.toTbl t (Tree.rounds c' m b) p (σ.tok.val t)) g₁ :=
  proof_keptR H hB hside m

/-- The names of the one thread, beside the rounds of `c'`, are known. -/
theorem knownR (H : LoopHypD16 M sem JL JR K₀ sd c c' lam rho)
    (hB : BdryD16 M sem E JL JR sd c' lam rho t D_R D σ q a b p) {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q))
    (hside : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁)
    {w : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} (hw : Supports (↑D : Set 𝔸) w) (fl : Bool) :
    Known (E.loop M sem c' F) D (Cfg.one σ.toTbl t w p (σ.tok.val t))
      ((σ.sansD16 t, g₁, q), fl) :=
  proof_knownR H hB hF hside hw fl

/-- **What the one thread with `m` rounds of `c` shows beside the gate, the one thread with `m` rounds
of `c'` shows beside the environment that chooses.**  The rounds of `c`, seen at the common type, are
below those of `c'`; a pool seen at the common type does what it does, beside the environment that
chooses the state to go on with. -/
theorem transfer (H : LoopHypD16 M sem JL JR K₀ sd c c' lam rho)
    (hB : BdryD16 M sem E JL JR sd c' lam rho t D_R D σ q a b p) {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q))
    (hside : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁) (m : ℕ) (fl : Bool) :
    Sys.XLe
      (sys M sem (E.loop M sem c F) :
        Sys (Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
          ((Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) × Bool)))
      (sys M sem (E.loopRD16 M sem K₀ c lam rho F) :
        Sys (Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') ×
          ((Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) × Bool)))
      (D, Cfg.one σ.toTbl t (Tree.rounds c m a) p (σ.tok.val t), ((σ.sansD16 t, g₁, q), fl))
      (D, Cfg.one σ.toTbl t (Tree.rounds c' m b) p (σ.tok.val t), ((σ.sansD16 t, g₁, q), fl)) :=
  proof_transfer H hB hF hside m fl

/-- **Where the environment that chooses takes a result on the right of the rounds of `c'`**, after a
run beside the environment that goes on with the loop of `c'`: the result is of `t`, and the pool `v'`
of the loop of `c'` that the run is a reading of is again a pool whose thread is about to start a
round, with the state that the environment chose.  With the loop of `c` at that state for `t`, it is
the pool that the first pool after the move is a reading of, and from there the environment that
chooses is the one that goes on with the loop of `c'`. -/
theorem take (H : LoopHypD16 M sem JL JR K₀ sd c c' lam rho)
    (hB : BdryD16 M sem E JL JR sd c' lam rho t D_R D σ q a b p) {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q))
    (hside : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁) (m : ℕ) {fl : Bool}
    {acc : Bool}
    {w₁ w₂ : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A') ×
      ((Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) × Bool)}
    (hV : (sys M sem (E.loop M sem c' F)).Reach
      (D, Cfg.one σ.toTbl t (Tree.rounds c' m b) p (σ.tok.val t), ((σ.sansD16 t, g₁, q), fl)) w₁)
    (hmv : (sys M sem (E.loopRD16 M sem K₀ c lam rho F)).move w₁ acc w₂)
    (hTk : Take E (fun z : Y ⊕ A' => GoesD16 K₀ c lam (Sum.map id rho z))
      (fun x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q => F x.2.2) w₁ acc w₂)
    {v' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}
    (hBw : BRel sem E (Tree.go c') (w₁.1, w₁.2.1, w₁.2.2.1) v')
    (hrv : (sys M sem E).Reach (D_R, σ, q) v') :
    ∃ (a₂ : A) (b' : A') (r' : Part 𝔸 W Fml),
      w₁.2.1.out.val t = some (Sum.inr b', r') ∧ (w₁.2.2.2 = true ∨ F w₁.2.2.1.2.2) ∧
      v'.2.2 = w₁.2.2.1.2.2 ∧
      BdryD16 M sem E JL JR sd c' lam rho t v'.1 w₂.1 v'.2.1 v'.2.2 a₂ b' r' ∧
      BRel sem E (Tree.go c') (w₂.1, w₂.2.1, w₂.2.2.1)
        (w₂.1, v'.2.1.setThr t (Tree.dagger c a₂) r', v'.2.2) ∧
      KeptRev M sem t (fun _ => ∅) w₂.1 w₂.2.1 w₂.2.2.1.2.1 :=
  proof_take H hB hF hside m hV hmv hTk hBw hrv

/-- **The pool of the one thread of the loop of `c'` is a pool whose thread is about to start a
round.** -/
theorem start (H : LoopHypD16 M sem JL JR K₀ sd c c' lam rho) {T : Tbl 𝔸 W Fml} {o : Option Fml}
    (hsd : sd ⊆ D) (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hb : Supports (↑D : Set 𝔸) (Tree.ret b : Tree (thrSigF 𝔸 Fml S).R A'))
    (heq : lam a = rho b) (hmL : (a, p) ∈ JL D) (hmR : (b, p) ∈ JR D)
    (hK : Start E D T t p o q)
    (hF : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q)) :
    BdryD16 M sem E JL JR sd c' lam rho t D D (Cfg.one T t (Tree.dagger c' b) p o) q a b p :=
  proof_start H hsd ha hb heq hmL hmR hK hF

end BdryD16

end BdryD16

end Pool

end SSA
