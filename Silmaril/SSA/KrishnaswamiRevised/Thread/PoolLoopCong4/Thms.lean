module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLoopCong4.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.PoolLoopCong4

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLoopCong4.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A X Y Z : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 X]
  [Nominal 𝔸 Y] [Nominal 𝔸 Z] {M : Machine 𝔸 S W}

/-- The loop that returns on the left is safe for the results on the left, if the loop is safe. -/
theorem safeD_dagger_liftRev {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {D : Finset 𝔸} {a : A}
    {r : Part 𝔸 W Fml}
    (h : M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.dagger c a) r) :
    M.SafeDRev sem leftPost (fun _ => ∅) D (Tree.dagger (Tree.lift c) a) r :=
  proof_safeD_dagger_liftRev h

/-! ## The two readings -/

section Readings

variable {E : Env 𝔸 W Fml Y} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}

omit [Nominal 𝔸 Z] in
/-- The ids of the first pool are known. -/
theorem FRelRev.ids {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {D₁ : Finset 𝔸}
    {σ₁ : Cfg 𝔸 S W Fml Z} {x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q}
    (h : FRelRev M sem E d u (D₁, σ₁, x)) : σ₁.pool.dom ∪ σ₁.out.dom ⊆ D₁ :=
  FRelRev.proof_ids h

omit [Nominal 𝔸 Z] in
/-- A thread of the first pool is, followed by `d`, a thread of the pool that goes on, which is
good. -/
theorem FRelRev.thr_good {D D₁ : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q} {σ₁ : Cfg 𝔸 S W Fml Z}
    {x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q} {t : 𝔸} {w₀ : Tree (thrSigF 𝔸 Fml S).R Z}
    {r : Part 𝔸 W Fml} (h : FRelRev M sem E d (D, σ, q) (D₁, σ₁, x))
    (ht : σ₁.pool.val t = some (w₀, r)) :
    σ.pool.val t = some (Tree.bind w₀ d, r) ∧ GoodRev M sem D σ (E.part q) :=
  FRelRev.proof_thr_good h ht

end Readings

/-- The hypotheses, with more names. -/
theorem LoopHypRev.mono {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {sd sd' : Finset 𝔸}
    {c c' : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} (H : LoopHypRev M sem J sd c c')
    (h : sd ⊆ sd') : LoopHypRev M sem J sd' c c' :=
  LoopHypRev.proof_mono H h

section Bdry

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c c' : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {t : 𝔸}
  {u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {D : Finset 𝔸} {σ₁ : Cfg 𝔸 S W Fml (Y ⊕ A)}
  {x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q} {a : A} {r : Part 𝔸 W Fml}
  {σc : Cfg 𝔸 S W Fml Y} {qc : E.Q} {ρ' : Cfg 𝔸 S W Fml Y}

namespace BdryAtRev

theorem mem (hB : BdryAtRev M sem E J sd c c' t u' D σ₁ x a r σc qc ρ') : (a, r) ∈ J D :=
  proof_mem hB

theorem sup (hB : BdryAtRev M sem E J sd c c' t u' D σ₁ x a r σc qc ρ') :
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) :=
  proof_sup hB

theorem id (hB : BdryAtRev M sem E J sd c c' t u' D σ₁ x a r σc qc ρ') : t ∈ D :=
  proof_id hB

theorem part (hB : BdryAtRev M sem E J sd c c' t u' D σ₁ x a r σc qc ρ') : supp r ⊆ D :=
  proof_part hB

/-- The loop of `c` is safe. -/
theorem safe_dagger (H : LoopHypRev M sem J sd c c')
    (hB : BdryAtRev M sem E J sd c c' t u' D σ₁ x a r σc qc ρ') :
    M.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.dagger c a) r :=
  proof_safe_dagger H hB

/-- The rounds of `c` are safe. -/
theorem safe_rounds (H : LoopHypRev M sem J sd c c')
    (hB : BdryAtRev M sem E J sd c c' t u' D σ₁ x a r σc qc ρ') (m : ℕ) :
    M.SafeDRev sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (Tree.rounds c m a) r :=
  proof_safe_rounds H hB m

/-- The rounds of `c'` are safe. -/
theorem safe_rounds' (H : LoopHypRev M sem J sd c c')
    (hB : BdryAtRev M sem E J sd c c' t u' D σ₁ x a r σc qc ρ') (m : ℕ) :
    M.SafeDRev sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (Tree.rounds c' m a) r :=
  proof_safe_rounds' H hB m

/-- The first pool with rounds of `c'` for `t` is good for `t` that only returns, in the
invariant, and has no result. -/
theorem kept' (H : LoopHypRev M sem J sd c c')
    (hB : BdryAtRev M sem E J sd c c' t u' D σ₁ x a r σc qc ρ') (m : ℕ) :
    KeptRev M sem t (fun D => sumPost Set.univ (J D)) D (σ₁.setThr t (Tree.rounds c' m a) r)
      x.2.1 :=
  proof_kept' H hB m

/-- The environment beside the rounds has names. -/
theorem named_loop (H : LoopHypRev M sem J sd c c')
    (hB : BdryAtRev M sem E J sd c c' t u' D σ₁ x a r σc qc ρ') {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q)) :
    (E.loop M sem c F).Named D :=
  proof_named_loop H hB hF

/-- The names of the first pool with another tree for `t`, beside the rounds, are known. -/
theorem known_loop (H : LoopHypRev M sem J sd c c')
    (hB : BdryAtRev M sem E J sd c c' t u' D σ₁ x a r σc qc ρ') {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q))
    {w : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} (hw : Supports (↑D : Set 𝔸) w) (b : Bool) :
    Known (E.loop M sem c F) D (σ₁.setThr t w r) (x, b) :=
  proof_known_loop H hB hF hw b

/-- **The rounds of `c` are below the rounds of `c'`, in the first pool, beside the gate.** -/
theorem poolLe (H : LoopHypRev M sem J sd c c')
    (hB : BdryAtRev M sem E J sd c c' t u' D σ₁ x a r σc qc ρ') {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q)) (m : ℕ) (b : Bool) :
    PoolLe M sem (E.loop M sem c F) D (σ₁.setThr t (Tree.rounds c m a) r)
      (σ₁.setThr t (Tree.rounds c' m a) r) (x, b) :=
  proof_poolLe H hB hF m b

/-- The first pool with rounds of `c'` for `t` is the pool of `u'`. -/
theorem right_brel (hB : BdryAtRev M sem E J sd c c' t u' D σ₁ x a r σc qc ρ') (m : ℕ) :
    BRel sem E (Tree.go c') (D, σ₁.setThr t (Tree.rounds c' m a) r, x) u' :=
  BRel.of_cont
    (hB.right.cont_setThr hB.thr ((Tree.rounds_go c' m a).trans (Tree.go_inr c' a).symm))
    hB.join (by rw [Cfg.ids_setThr hB.thr]; exact hB.left.ids)

/-- **A finite run of the pool of the loop of `c` is a run of the first pool with enough rounds of
`c` for `t`, beside the gate**, from any flag: to a first pool that, with the state of the environment
that goes on, is the pool at the end. -/
theorem «prefix» (H : LoopHypRev M sem J sd c c')
    (hB : BdryAtRev M sem E J sd c c' t u' D σ₁ x a r σc qc ρ') (F : E.Q → Prop) (b : Bool)
    {u₁ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (hr : (sys M sem E).Reach (D, σc, qc) u₁) :
    ∃ n : ℕ, ∀ m, n ≤ m → ∃ (D₁ : Finset 𝔸) (τ₁ : Cfg 𝔸 S W Fml (Y ⊕ A))
        (x₁ : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) (b₁ : Bool),
      (sys M sem (E.loop M sem c F)).Reach (D, σ₁.setThr t (Tree.rounds c m a) r, (x, b))
        (D₁, τ₁, (x₁, b₁)) ∧
      FRelRev M sem E (Tree.go c) u₁ (D₁, τ₁, x₁) :=
  proof_prefix H hB F b hr

/-- **Where the first pool with rounds of `c'` for `t` has a result on the right in its outbox, it
is again a pool whose thread is about to start a round.**  The result is of `t`; the pool of the loop
of `c` has run to a pool `σc₀`, which the state of the run with the result is a reading of; and every
pool that this state is a reading of, with the loop of `c'`, is one beside which `t` is about to start
a round. -/
theorem next (H : LoopHypRev M sem J sd c c')
    (hB : BdryAtRev M sem E J sd c c' t u' D σ₁ x a r σc qc ρ') {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q)) (m : ℕ) {b₀ bw : Bool}
    {Dw : Finset 𝔸} {σw : Cfg 𝔸 S W Fml (Y ⊕ A)} {xw : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q}
    (hU : (sys M sem (E.loop M sem c F)).Reach (D, σ₁.setThr t (Tree.rounds c' m a) r, (x, b₀))
      (Dw, σw, (xw, bw)))
    {s : 𝔸} {a' : A} {r' : Part 𝔸 W Fml} (ho : σw.out.val s = some (Sum.inr a', r')) :
    s = t ∧ ∃ (Dc : Finset 𝔸) (σc₀ : Cfg 𝔸 S W Fml Y) (qc₀ : E.Q), D ⊆ Dc ∧ Dc ⊆ Dw ∧
      Known E Dc σc₀ qc₀ ∧ BRel sem E (Tree.go c) (Dw, σw, xw) (Dc, σc₀, qc₀) ∧
      ∀ u'₀, BRel sem E (Tree.go c') (Dw, σw, xw) u'₀ →
        ∃ ρ'₀, BdryAtRev M sem E J sd c c' t u'₀ Dw
          ((σw.dropOut t).setThr t (Tree.ret (Sum.inr a')) r') xw a' r' σc₀ qc₀ ρ'₀ :=
  proof_next H hB hF m hU ho

/-- **The pool of the one thread of the loop is a pool whose thread is about to start a
round.** -/
theorem start (H : LoopHypRev M sem J sd c c') {q : E.Q} {T : Tbl 𝔸 W Fml} {p : Part 𝔸 W Fml}
    {o : Option Fml}
    (hsd : sd ⊆ D) (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hm : (a, p) ∈ J D) (hK : Start E D T t p o q)
    (hF : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q)) :
    ∃ (σ₁ : Cfg 𝔸 S W Fml (Y ⊕ A)) (x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)
      (ρ' : Cfg 𝔸 S W Fml Y),
      BdryAtRev M sem E J sd c c' t (D, Cfg.one T t (Tree.dagger c' a) p o, q) D σ₁ x a p
        (Cfg.one T t (Tree.dagger c a) p o) q ρ' :=
  proof_start H hsd ha hm hK hF

end BdryAtRev

end Bdry

end Pool

end SSA
