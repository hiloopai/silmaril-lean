module

public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolLoopCong4.Defs
import Silmaril.Proofs.SSA.KrishnaswamiGuarded.Thread.PoolLoopCong4

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLoopCong4.lean
   Revision 899e2461a94d6d3108c5cbcc73d59fafacb5d69e. See docs/ssa/ssa-v2/krishnaswami-guarded.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' C X Y Z : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 A']
  [Nominal 𝔸 C] [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z] {M : Machine 𝔸 S W}

/-! ## A thread of a pool, apart -/

section Split

variable {E : Env 𝔸 W Fml Y} {σ : Cfg 𝔸 S W Fml Y} {t : 𝔸}
  {c₀ : Tree (thrSigF 𝔸 Fml S).R Y} {p g₁ : Part 𝔸 W Fml} {q : E.Q}
  {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] in
/-- **A thread of a pool, apart: the reading forth**, for a pool with an invariant `I`. -/
theorem split_frel_of {I : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q → Prop}
    (ht : σ.pool.val t = some (c₀, p)) (hfit : Fits sem σ (E.part q))
    (hside : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁) {D : Finset 𝔸}
    (hids : σ.pool.dom ∪ σ.out.dom ⊆ D) (w : Tree (thrSigF 𝔸 Fml S).R Z)
    (hG : I (D, σ.setThr t (Tree.bind w d) p, q)) :
    FRelOf sem E I d (D, σ.setThr t (Tree.bind w d) p, q)
      (D, Cfg.one σ.toTbl t w p (σ.tok.val t), (σ.sansD16 t, g₁, q)) :=
  proof_split_frel_of ht hfit hside hids w hG

omit [Nominal 𝔸 Z] in
/-- **A thread of a pool, apart: the reading forth**, for a good pool. -/
theorem split_frel_via_sound (ht : σ.pool.val t = some (c₀, p)) (hfit : Fits sem σ (E.part q))
    (hside : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁) {D : Finset 𝔸}
    (hids : σ.pool.dom ∪ σ.out.dom ⊆ D) (w : Tree (thrSigF 𝔸 Fml S).R Z)
    (hG : GoodRev M sem D (σ.setThr t (Tree.bind w d) p) (E.part q)) :
    FRelGood M sem E d (D, σ.setThr t (Tree.bind w d) p, q)
      (D, Cfg.one σ.toTbl t w p (σ.tok.val t), (σ.sansD16 t, g₁, q)) :=
  split_frel_of (I := fun u => GoodRev M sem u.1 u.2.1 (E.part u.2.2)) ht hfit hside hids w hG

end Split

section Hyp

variable {JL : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {JR : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {K₀ : Set (A × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')}
  {lam : A → C} {rho : A' → C}

/-- The hypotheses, with more names. -/
theorem LoopHypFin.mono {sd' : Finset 𝔸} (H : LoopHypFin M sem JL JR K₀ sd c c' lam rho)
    (h : sd ⊆ sd') : LoopHypFin M sem JL JR K₀ sd' c c' lam rho :=
  LoopHypFin.proof_mono H h

/-- The permutations that fix the names of the loops keep what the environment may go on with. -/
theorem LoopHypFin.goes_smul (H : LoopHypFin M sem JL JR K₀ sd c c' lam rho) (π : FinPerm 𝔸)
    (hπ : ∀ a ∈ sd, π a = a) (z : Y ⊕ C) (r : Part 𝔸 W Fml)
    (u : Tree (thrSigF 𝔸 Fml S).R Y) (h : GoesD16 K₀ c lam z r u) :
    GoesD16 K₀ c lam (π • z) (π • r) (π • u) :=
  LoopHypFin.proof_goes_smul H π hπ z r u h

/-- A tree that the environment may go on with has the names of the result, of its part, and of the
loops. -/
theorem LoopHypFin.goes_supports (H : LoopHypFin M sem JL JR K₀ sd c c' lam rho) (z : Y ⊕ C)
    (r : Part 𝔸 W Fml) (u : Tree (thrSigF 𝔸 Fml S).R Y) (h : GoesD16 K₀ c lam z r u)
    (s : Finset 𝔸) (hs : sd ⊆ s) (hz : supp z ⊆ s) (hr : supp r ⊆ s) :
    Supports (↑s : Set 𝔸) u :=
  LoopHypFin.proof_goes_supports H z r u h s hs hz hr

/-- **The rounds of `c`, seen at the common type, are safe**: from the safety of the body, not from the
order (`hle`). -/
theorem LoopHypFin.safe_rounds_lam (H : LoopHypFin M sem JL JR K₀ sd c c' lam rho) (n : ℕ)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ JL D) :
    M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.bind (Tree.rounds c n a) (Tree.rmap lam)) p :=
  LoopHypFin.proof_safe_rounds_lam H n hsd ha hm

/-- **The rounds of `c'`, seen at the common type, are safe**: from the safety of the body. -/
theorem LoopHypFin.safe_rounds_rho (H : LoopHypFin M sem JL JR K₀ sd c c' lam rho) (n : ℕ)
    {D : Finset 𝔸} {b : A'} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (hb : Supports (↑D : Set 𝔸) (Tree.ret b : Tree (thrSigF 𝔸 Fml S).R A')) (hm : (b, p) ∈ JR D) :
    M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D
      (Tree.bind (Tree.rounds c' n b) (Tree.rmap rho)) p :=
  LoopHypFin.proof_safe_rounds_rho H n hsd hb hm

end Hyp

/-! ## The prefix -/

/-- **A finite run of a pool that goes on with the loop of `c`, from a first pool whose thread `t` is
at a result on the right, is a run of the first pool with enough rounds of `c` for `t`, beside the
gate**, from any flag: to a first pool that, with the state of the environment that goes on, is the pool
at the end. -/
theorem loop_prefix_via_sound (hW : NomSepAlg.W1 𝔸 W) {E : Env 𝔸 W Fml Y}
    {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {Q : Finset 𝔸 → Set ((Y ⊕ A) × Part 𝔸 W Fml)} {D : Finset 𝔸}
    {σ₁ : Cfg 𝔸 S W Fml (Y ⊕ A)} {x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q} {a : A}
    {r : Part 𝔸 W Fml} {σc : Cfg 𝔸 S W Fml Y} {qc : E.Q} {t : 𝔸}
    (hthr : σ₁.pool.val t = some (Tree.ret (Sum.inr a), r))
    (hgood : GoodQRev M sem (only t Q) D σ₁ x.2.1) (hout : σ₁.out.dom = ∅)
    (hleft : FRelOf sem E (Sound M sem E) (Tree.go c) (D, σc, qc) (D, σ₁, x))
    (hsafe : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.dagger c a) r)
    (F : E.Q → Prop) (b : Bool)
    {u₁ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (hr : (sys M sem E).Reach (D, σc, qc) u₁) :
    ∃ n : ℕ, ∀ m, n ≤ m → ∃ (D₁ : Finset 𝔸) (τ₁ : Cfg 𝔸 S W Fml (Y ⊕ A))
        (x₁ : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) (b₁ : Bool),
      (sys M sem (E.loop M sem c F)).Reach (D, σ₁.setThr t (Tree.rounds c m a) r, (x, b))
        (D₁, τ₁, (x₁, b₁)) ∧
      FRelOf sem E (Sound M sem E) (Tree.go c) u₁ (D₁, τ₁, x₁) :=
  proof_loop_prefix_via_sound hW hthr hgood hout hleft hsafe F b hr

section BdrySound

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {JL : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {JR : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)}
  {K₀ : Set (A × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')}
  {lam : A → C} {rho : A' → C} {t : 𝔸} {D_R D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q}
  {a : A} {b : A'} {p g₁ : Part 𝔸 W Fml}

namespace BdrySound

omit [Nominal 𝔸 C] in
theorem tid (hB : BdrySound M sem E JL JR sd c' lam rho t D_R D σ q a b p) : t ∈ D :=
  proof_tid hB

omit [Nominal 𝔸 C] in
theorem part (hB : BdrySound M sem E JL JR sd c' lam rho t D_R D σ q a b p) : supp p ⊆ D :=
  proof_part hB

omit [Nominal 𝔸 C] in
theorem ids (hB : BdrySound M sem E JL JR sd c' lam rho t D_R D σ q a b p) :
    σ.pool.dom ∪ σ.out.dom ⊆ D :=
  proof_ids hB

/-- The loop of `c` is safe. -/
theorem safeL (H : LoopHypFin M sem JL JR K₀ sd c c' lam rho)
    (hB : BdrySound M sem E JL JR sd c' lam rho t D_R D σ q a b p) :
    M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.dagger c a) p :=
  proof_safeL H hB

omit [Nominal 𝔸 C] in
/-- The pool fits. -/
theorem fits (hB : BdrySound M sem E JL JR sd c' lam rho t D_R D σ q a b p) :
    Fits sem σ (E.part q) :=
  proof_fits hB

/-- **The pool of the first loop has the invariant.**  It is not a state that a pool reaches: its
other threads are those of the pool of the loop of `c'`.  The invariant comes back along the finite
half of the order (`ShowsFinS.sound_back_safe`): a thread of the others that faults beside the loop
of `c` is in a state of the environment that the loop of `c'` comes to as well. -/
theorem soundL (H : LoopHypFin M sem JL JR K₀ sd c c' lam rho)
    (hB : BdrySound M sem E JL JR sd c' lam rho t D_R D σ q a b p) :
    Sound M sem E (D, σ.setThr t (Tree.dagger c a) p, q) :=
  proof_soundL H hB

omit [Nominal 𝔸 C] in
/-- The names of the pool of the one thread. -/
theorem sup_one (hB : BdrySound M sem E JL JR sd c' lam rho t D_R D σ q a b p)
    {w : Tree (thrSigF 𝔸 Fml S).R Z} (hw : Supports (↑D : Set 𝔸) w) :
    Supports (↑D : Set 𝔸) (Cfg.one σ.toTbl t w p (σ.tok.val t)) :=
  proof_sup_one hB hw

omit [Nominal 𝔸 C] in
/-- The names of the state of the environment that goes on. -/
theorem sup_state (hB : BdrySound M sem E JL JR sd c' lam rho t D_R D σ q a b p)
    (hside : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁) :
    Supports (↑D : Set 𝔸) ((σ.sansD16 t, g₁, q) : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) :=
  proof_sup_state hB hside

/-- **The pool of the first loop, with `t` apart, at a result on the right.** -/
theorem frelL (H : LoopHypFin M sem JL JR K₀ sd c c' lam rho)
    (hB : BdrySound M sem E JL JR sd c' lam rho t D_R D σ q a b p)
    (hside : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁) :
    FRelOf sem E (Sound M sem E) (Tree.go c) (D, σ.setThr t (Tree.dagger c a) p, q)
      (D, Cfg.one σ.toTbl t (Tree.ret (Sum.inr a)) p (σ.tok.val t), (σ.sansD16 t, g₁, q)) :=
  proof_frelL H hB hside

omit [Nominal 𝔸 C] in
/-- **The pool, with `t` apart, at rounds of `c'`.** -/
theorem brelR (hB : BdrySound M sem E JL JR sd c' lam rho t D_R D σ q a b p)
    (hside : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁) (m : ℕ) :
    BRel sem E (Tree.go c') (D, Cfg.one σ.toTbl t (Tree.rounds c' m b) p (σ.tok.val t),
      (σ.sansD16 t, g₁, q)) (D_R, σ, q) := by
  have h := split_brelD16 (d := Tree.go c') hB.thr hB.fits hside hB.sub hB.ids
    (Tree.rounds c' m b)
  rwa [Tree.rounds_go, Cfg.setThr_self hB.thr] at h

/-- **A finite run of the pool of the first loop is a run of the one thread with enough rounds of
`c`, beside the gate**, from any flag: to a first pool that, with the state of the environment that
goes on, is the pool at the end. -/
theorem «prefix» (H : LoopHypFin M sem JL JR K₀ sd c c' lam rho)
    (hB : BdrySound M sem E JL JR sd c' lam rho t D_R D σ q a b p)
    (hside : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁) (F : E.Q → Prop)
    (fl : Bool) {u₁ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}
    (hr : (sys M sem E).Reach (D, σ.setThr t (Tree.dagger c a) p, q) u₁) :
    ∃ n : ℕ, ∀ m, n ≤ m → ∃ (D₁ : Finset 𝔸) (τ₁ : Cfg 𝔸 S W Fml (Y ⊕ A))
        (x₁ : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) (b₁ : Bool),
      (sys M sem (E.loop M sem c F)).Reach
        (D, Cfg.one σ.toTbl t (Tree.rounds c m a) p (σ.tok.val t), ((σ.sansD16 t, g₁, q), fl))
        (D₁, τ₁, (x₁, b₁)) ∧
      FRelOf sem E (Sound M sem E) (Tree.go c) u₁ (D₁, τ₁, x₁) :=
  proof_prefix H hB hside F fl hr

/-- The one thread with rounds of `c'` is good for a thread that only returns, in the invariant, and
has no result. -/
theorem keptR (H : LoopHypFin M sem JL JR K₀ sd c c' lam rho)
    (hB : BdrySound M sem E JL JR sd c' lam rho t D_R D σ q a b p)
    (hside : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁) (m : ℕ) :
    KeptRev M sem t (fun D => sumPost Set.univ (JR D)) D
      (Cfg.one σ.toTbl t (Tree.rounds c' m b) p (σ.tok.val t)) g₁ :=
  proof_keptR H hB hside m

/-- The names of the one thread, beside the rounds of `c'`, are known. -/
theorem knownR (H : LoopHypFin M sem JL JR K₀ sd c c' lam rho)
    (hB : BdrySound M sem E JL JR sd c' lam rho t D_R D σ q a b p) {F : E.Q → Prop}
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
theorem transfer (H : LoopHypFin M sem JL JR K₀ sd c c' lam rho)
    (hB : BdrySound M sem E JL JR sd c' lam rho t D_R D σ q a b p) {F : E.Q → Prop}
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
theorem take (H : LoopHypFin M sem JL JR K₀ sd c c' lam rho)
    (hB : BdrySound M sem E JL JR sd c' lam rho t D_R D σ q a b p) {F : E.Q → Prop}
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
      BdrySound M sem E JL JR sd c' lam rho t v'.1 w₂.1 v'.2.1 v'.2.2 a₂ b' r' ∧
      BRel sem E (Tree.go c') (w₂.1, w₂.2.1, w₂.2.2.1)
        (w₂.1, v'.2.1.setThr t (Tree.dagger c a₂) r', v'.2.2) ∧
      KeptRev M sem t (fun _ => ∅) w₂.1 w₂.2.1 w₂.2.2.1.2.1 :=
  proof_take H hB hF hside m hV hmv hTk hBw hrv

/-- **The pool of the one thread of the loop of `c'` is a pool whose thread is about to start a
round.** -/
theorem start (H : LoopHypFin M sem JL JR K₀ sd c c' lam rho) {T : Tbl 𝔸 W Fml} {o : Option Fml}
    (hsd : sd ⊆ D) (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hb : Supports (↑D : Set 𝔸) (Tree.ret b : Tree (thrSigF 𝔸 Fml S).R A'))
    (heq : lam a = rho b) (hmL : (a, p) ∈ JL D) (hmR : (b, p) ∈ JR D)
    (hK : Start E D T t p o q)
    (hF : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q)) :
    BdrySound M sem E JL JR sd c' lam rho t D D (Cfg.one T t (Tree.dagger c' b) p o) q a b p :=
  proof_start H hsd ha hb heq hmL hmR hK hF

end BdrySound

end BdrySound

end Pool

end SSA
