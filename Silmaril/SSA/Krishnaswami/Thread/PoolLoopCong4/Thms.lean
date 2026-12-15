module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong4.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PoolLoopCong4

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLoopCong4.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

namespace Tree

variable {Act : Type u} {R : Act → Type u} {X Y : Type u}

/-- If the loop is not `⊥`, its rounds, past those that do nothing, are not a result on the
right. -/
theorem rounds_ne_ret_inr {c : X → Tree R (Y ⊕ X)} {x : X} (h : dagger c x ≠ ⊥) :
    ∃ ℓ : ℕ, ∀ m, ℓ ≤ m → ∀ x', rounds c m x ≠ ret (Sum.inr x') :=
  proof_rounds_ne_ret_inr h

end Tree

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A X Y Z : Type u}

/-! ## Pools -/

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- Another tree for a thread: the same ids. -/
theorem Cfg.ids_setThr {σ : Cfg 𝔸 S W Fml X} {t : 𝔸}
    {e : Tree (thrSigF 𝔸 Fml S).R X × Part 𝔸 W Fml} (ht : σ.pool.val t = some e)
    (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) :
    (σ.setThr t c p).pool.dom ∪ (σ.setThr t c p).out.dom = σ.pool.dom ∪ σ.out.dom :=
  Cfg.proof_ids_setThr ht c p

/-- The pool of one thread without it does not depend on its tree. -/
theorem Cfg.one_dropThr (T : Tbl 𝔸 W Fml) (t : 𝔸) (c c' : Tree (thrSigF 𝔸 Fml S).R X)
    (p : Part 𝔸 W Fml) (o : Option Fml) :
    (Cfg.one T t c p o : Cfg 𝔸 S W Fml X).dropThr t = (Cfg.one T t c' p o).dropThr t :=
  Cfg.proof_one_dropThr T t c c' p o

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- A pool that goes on, with another tree for a thread, which goes on to the same tree. -/
theorem PRel.cont_setThr {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {σ₁ : Cfg 𝔸 S W Fml Z}
    {ρ : Cfg 𝔸 S W Fml Y} (h : PRel (Cont d) NoRes σ₁ ρ) {t : 𝔸}
    {w w' : Tree (thrSigF 𝔸 Fml S).R Z} {r : Part 𝔸 W Fml} (ht : σ₁.pool.val t = some (w, r))
    (hw : Tree.bind w' d = Tree.bind w d) : PRel (Cont d) NoRes (σ₁.setThr t w' r) ρ :=
  PRel.proof_cont_setThr h ht hw

/-- A move that takes a result: it is in the outbox. -/
theorem Move.cont_out {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {s : 𝔸} {x : X}
    {p : Part 𝔸 W Fml} {o : Option Fml} (h : Move sem σ g (.cont s x p o) σ' g') :
    σ.out.val s = some (x, p) :=
  Move.proof_cont_out h

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
/-- The postcondition of a round, for an invariant that more names known keep. -/
theorem sumPost_mono {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)}
    (hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂) (D₁ D₂ : Finset 𝔸) (hD : D₁ ⊆ D₂) :
    sumPost (Set.univ : Set (Y × Part 𝔸 W Fml)) (J D₁) ⊆ sumPost Set.univ (J D₂) :=
  proof_sumPost_mono hJ D₁ D₂ hD

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 X]
  [Nominal 𝔸 Y] [Nominal 𝔸 Z] {M : Machine 𝔸 S W}

/-- The loop that returns on the left is safe for the results on the left, if the loop is safe. -/
theorem safeD_dagger_lift {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {D : Finset 𝔸} {a : A}
    {r : Part 𝔸 W Fml}
    (h : M.SafeD sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.dagger c a) r) :
    M.SafeD sem leftPost (fun _ => ∅) D (Tree.dagger (Tree.lift c) a) r :=
  proof_safeD_dagger_lift h

/-! ## The two readings -/

section Readings

variable {E : Env 𝔸 W Fml Y} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
/-- The pool beside `E`, in the reading with the names of the first pool known. -/
theorem JRel.grow {D D₁ : Finset 𝔸} {σ ρ : Cfg 𝔸 S W Fml Y} {q : E.Q}
    {x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q} (h : JRel sem E (D, σ, q) (D₁, ρ, x)) :
    D ⊆ D₁ ∧ JRel sem E (D₁, σ, q) (D₁, ρ, x) :=
  JRel.proof_grow h

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
/-- The reading of a first pool with results, for the pool before its threads returned. -/
theorem BRel.unret {D₁ : Finset 𝔸} {σ₁ τ : Cfg 𝔸 S W Fml Z}
    {x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q} {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q}
    (h : BRel sem E d (D₁, σ₁, x) u) (hU : Unret σ₁.out.dom σ₁ τ) :
    ∃ ρ, PRel (Cont d) NoRes τ ρ ∧ JRel sem E u (D₁, ρ, x) ∧ τ.pool.dom ∪ τ.out.dom ⊆ D₁ :=
  BRel.proof_unret h hU

omit [Nominal 𝔸 Z] in
/-- The ids of the first pool are known. -/
theorem FRel.ids {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {D₁ : Finset 𝔸}
    {σ₁ : Cfg 𝔸 S W Fml Z} {x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q}
    (h : FRel M sem E d u (D₁, σ₁, x)) : σ₁.pool.dom ∪ σ₁.out.dom ⊆ D₁ :=
  FRel.proof_ids h

omit [Nominal 𝔸 Z] in
/-- A thread of the first pool is, followed by `d`, a thread of the pool that goes on, which is
good. -/
theorem FRel.thr_good {D D₁ : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q} {σ₁ : Cfg 𝔸 S W Fml Z}
    {x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q} {t : 𝔸} {w₀ : Tree (thrSigF 𝔸 Fml S).R Z}
    {r : Part 𝔸 W Fml} (h : FRel M sem E d (D, σ, q) (D₁, σ₁, x))
    (ht : σ₁.pool.val t = some (w₀, r)) :
    σ.pool.val t = some (Tree.bind w₀ d, r) ∧ Good M sem D σ (E.part q) :=
  FRel.proof_thr_good h ht

end Readings

/-! ## More names known -/

/-- A state of a run beside an environment with names, and the state with more names known. -/
theorem moreRel_one {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {D D' : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml X} {q : E.Q} (hK : Known E D σ q) (hD : D ⊆ D') :
    MoreRel E D D' (D, σ, q) (D', σ, q) :=
  proof_moreRel_one hK hD

section Gate

variable {E : Env 𝔸 W Fml Y}

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 A] [Nominal 𝔸 Y] in
/-- Beside a gate, the names of a state are those of the state of the environment. -/
theorem Env.gate_supports {E₀ : Env 𝔸 W Fml (Y ⊕ A)} [MulAction (FinPerm 𝔸) E₀.Q]
    {ok : E₀.Q → Prop} {s : Set 𝔸} {x : E₀.Q} (h : Supports s x) (b : Bool) :
    Supports (X := (E₀.gate ok).Q) s (x, b) :=
  fun π hπ => Prod.ext (h π hπ) rfl

omit [Nominal 𝔸 A] [Nominal 𝔸 Y] in
/-- **Two environments that go on in the same way at the results on the left agree beside the
gate**, until a result on the right is in the outbox and the gate lets it through. -/
theorem gate_agree {d d' : Y ⊕ A → Tree (thrSigF 𝔸 Fml S).R Y}
    (hdd : ∀ y, d (Sum.inl y) = d' (Sum.inl y)) (F : E.Q → Prop)
    (ok : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q → Prop) :
    Sys.Agree
      (sys M sem ((E.resume M sem d F).gate ok) :
        Sys (Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
          ((Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) × Bool)))
      (sys M sem ((E.resume M sem d' F).gate ok)) (Taken ok) :=
  proof_gate_agree hdd F ok

omit [Nominal 𝔸 A] [Nominal 𝔸 Y] in
/-- A move of the environment beside both pools is a move beside the gate. -/
theorem gate_m {d : Y ⊕ A → Tree (thrSigF 𝔸 Fml S).R Y} {F : E.Q → Prop}
    {ok : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q → Prop}
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}
    {acc : Bool} (b : Bool) (h : (W3r M sem E d).m v acc v') :
    (sys M sem ((E.resume M sem d F).gate ok)).move (v.1, v.2.1, (v.2.2, b)) acc
      (v'.1, v'.2.1, (v'.2.2, b || acc)) :=
  proof_gate_m b h

end Gate

/-- The hypotheses, with more names. -/
theorem LoopHyp.mono {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {sd sd' : Finset 𝔸}
    {c c' : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} (H : LoopHyp M sem J sd c c')
    (h : sd ⊆ sd') : LoopHyp M sem J sd' c c' :=
  LoopHyp.proof_mono H h

section Bdry

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c c' : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {t : 𝔸}
  {u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {D : Finset 𝔸} {σ₁ : Cfg 𝔸 S W Fml (Y ⊕ A)}
  {x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q} {a : A} {r : Part 𝔸 W Fml}
  {σc : Cfg 𝔸 S W Fml Y} {qc : E.Q} {ρ' : Cfg 𝔸 S W Fml Y}

namespace BdryAt

theorem mem (hB : BdryAt M sem E J sd c c' t u' D σ₁ x a r σc qc ρ') : (a, r) ∈ J D :=
  proof_mem hB

theorem sup (hB : BdryAt M sem E J sd c c' t u' D σ₁ x a r σc qc ρ') :
    Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) :=
  proof_sup hB

theorem id (hB : BdryAt M sem E J sd c c' t u' D σ₁ x a r σc qc ρ') : t ∈ D :=
  proof_id hB

theorem part (hB : BdryAt M sem E J sd c c' t u' D σ₁ x a r σc qc ρ') : supp r ⊆ D :=
  proof_part hB

/-- The loop of `c` is safe. -/
theorem safe_dagger (H : LoopHyp M sem J sd c c')
    (hB : BdryAt M sem E J sd c c' t u' D σ₁ x a r σc qc ρ') :
    M.SafeD sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.dagger c a) r :=
  proof_safe_dagger H hB

/-- The rounds of `c` are safe. -/
theorem safe_rounds (H : LoopHyp M sem J sd c c')
    (hB : BdryAt M sem E J sd c c' t u' D σ₁ x a r σc qc ρ') (m : ℕ) :
    M.SafeD sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (Tree.rounds c m a) r :=
  proof_safe_rounds H hB m

/-- The rounds of `c'` are safe. -/
theorem safe_rounds' (H : LoopHyp M sem J sd c c')
    (hB : BdryAt M sem E J sd c c' t u' D σ₁ x a r σc qc ρ') (m : ℕ) :
    M.SafeD sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (Tree.rounds c' m a) r :=
  proof_safe_rounds' H hB m

/-- The first pool with rounds of `c'` for `t` is good for `t` that only returns, in the
invariant, and has no result. -/
theorem kept' (H : LoopHyp M sem J sd c c')
    (hB : BdryAt M sem E J sd c c' t u' D σ₁ x a r σc qc ρ') (m : ℕ) :
    Kept M sem t (fun D => sumPost Set.univ (J D)) D (σ₁.setThr t (Tree.rounds c' m a) r)
      x.2.1 :=
  proof_kept' H hB m

/-- The environment beside the rounds has names. -/
theorem named_loop (H : LoopHyp M sem J sd c c')
    (hB : BdryAt M sem E J sd c c' t u' D σ₁ x a r σc qc ρ') {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q)) :
    (E.loop M sem c F).Named D :=
  proof_named_loop H hB hF

/-- The names of the first pool with another tree for `t`, beside the rounds, are known. -/
theorem known_loop (H : LoopHyp M sem J sd c c')
    (hB : BdryAt M sem E J sd c c' t u' D σ₁ x a r σc qc ρ') {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q))
    {w : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} (hw : Supports (↑D : Set 𝔸) w) (b : Bool) :
    Known (E.loop M sem c F) D (σ₁.setThr t w r) (x, b) :=
  proof_known_loop H hB hF hw b

/-- **The rounds of `c` are below the rounds of `c'`, in the first pool, beside the gate.** -/
theorem poolLe (H : LoopHyp M sem J sd c c')
    (hB : BdryAt M sem E J sd c c' t u' D σ₁ x a r σc qc ρ') {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q)) (m : ℕ) (b : Bool) :
    PoolLe M sem (E.loop M sem c F) D (σ₁.setThr t (Tree.rounds c m a) r)
      (σ₁.setThr t (Tree.rounds c' m a) r) (x, b) :=
  proof_poolLe H hB hF m b

/-- The first pool with rounds of `c'` for `t` is the pool of `u'`. -/
theorem right_brel (hB : BdryAt M sem E J sd c c' t u' D σ₁ x a r σc qc ρ') (m : ℕ) :
    BRel sem E (Tree.go c') (D, σ₁.setThr t (Tree.rounds c' m a) r, x) u' :=
  BRel.of_cont
    (hB.right.cont_setThr hB.thr ((Tree.rounds_go c' m a).trans (Tree.go_inr c' a).symm))
    hB.join (by rw [Cfg.ids_setThr hB.thr]; exact hB.left.ids)

/-- **A finite run of the pool of the loop of `c` is a run of the first pool with enough rounds of
`c` for `t`, beside the gate**, from any flag: to a first pool that, with the state of the environment
that goes on, is the pool at the end. -/
theorem «prefix» (H : LoopHyp M sem J sd c c')
    (hB : BdryAt M sem E J sd c c' t u' D σ₁ x a r σc qc ρ') (F : E.Q → Prop) (b : Bool)
    {u₁ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (hr : (sys M sem E).Reach (D, σc, qc) u₁) :
    ∃ n : ℕ, ∀ m, n ≤ m → ∃ (D₁ : Finset 𝔸) (τ₁ : Cfg 𝔸 S W Fml (Y ⊕ A))
        (x₁ : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) (b₁ : Bool),
      (sys M sem (E.loop M sem c F)).Reach (D, σ₁.setThr t (Tree.rounds c m a) r, (x, b))
        (D₁, τ₁, (x₁, b₁)) ∧
      FRel M sem E (Tree.go c) u₁ (D₁, τ₁, x₁) :=
  proof_prefix H hB F b hr

/-- **Where the first pool with rounds of `c'` for `t` has a result on the right in its outbox, it
is again a pool whose thread is about to start a round.**  The result is of `t`; the pool of the loop
of `c` has run to a pool `σc₀`, which the state of the run with the result is a reading of; and every
pool that this state is a reading of, with the loop of `c'`, is one beside which `t` is about to start
a round. -/
theorem next (H : LoopHyp M sem J sd c c')
    (hB : BdryAt M sem E J sd c c' t u' D σ₁ x a r σc qc ρ') {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q)) (m : ℕ) {b₀ bw : Bool}
    {Dw : Finset 𝔸} {σw : Cfg 𝔸 S W Fml (Y ⊕ A)} {xw : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q}
    (hU : (sys M sem (E.loop M sem c F)).Reach (D, σ₁.setThr t (Tree.rounds c' m a) r, (x, b₀))
      (Dw, σw, (xw, bw)))
    {s : 𝔸} {a' : A} {r' : Part 𝔸 W Fml} (ho : σw.out.val s = some (Sum.inr a', r')) :
    s = t ∧ ∃ (Dc : Finset 𝔸) (σc₀ : Cfg 𝔸 S W Fml Y) (qc₀ : E.Q), D ⊆ Dc ∧ Dc ⊆ Dw ∧
      Known E Dc σc₀ qc₀ ∧ BRel sem E (Tree.go c) (Dw, σw, xw) (Dc, σc₀, qc₀) ∧
      ∀ u'₀, BRel sem E (Tree.go c') (Dw, σw, xw) u'₀ →
        ∃ ρ'₀, BdryAt M sem E J sd c c' t u'₀ Dw
          ((σw.dropOut t).setThr t (Tree.ret (Sum.inr a')) r') xw a' r' σc₀ qc₀ ρ'₀ :=
  proof_next H hB hF m hU ho

/-- **The pool of the one thread of the loop is a pool whose thread is about to start a
round.** -/
theorem start (H : LoopHyp M sem J sd c c') {q : E.Q} {T : Tbl 𝔸 W Fml} {p : Part 𝔸 W Fml}
    {o : Option Fml}
    (hsd : sd ⊆ D) (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A))
    (hm : (a, p) ∈ J D) (hK : Start E D T t p o q)
    (hF : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q)) :
    ∃ (σ₁ : Cfg 𝔸 S W Fml (Y ⊕ A)) (x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)
      (ρ' : Cfg 𝔸 S W Fml Y),
      BdryAt M sem E J sd c c' t (D, Cfg.one T t (Tree.dagger c' a) p o, q) D σ₁ x a p
        (Cfg.one T t (Tree.dagger c a) p o) q ρ' :=
  proof_start H hsd ha hm hK hF

end BdryAt

end Bdry

end Pool

end SSA
