module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong6.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PoolLoopCong6

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLoopCong6.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

namespace Sys

variable {St St' : Type*}

/-- **A run with a step that the other system makes.**  Let `Inv` be kept by the moves, and by the
steps that make the measure less.  A run from a state in `Inv` is a run of the other system with a
step, or it ends in `Inv`. -/
theorem WSim.reach_step {U : Sys St} {V : Sys St'} {R : St → St' → Prop} {μ : St → Nat}
    (hS : WSim U V R μ) (Inv : St → Prop)
    (hstep : ∀ u u', Inv u → U.step u u' → μ u' < μ u → Inv u')
    (hmove : ∀ u b u', Inv u → U.move u b u' → Inv u')
    {u w : St} {v : St'} (hr : U.Reach u w) (hR : R u v) (hI : Inv u) :
    (∃ v₁ v₂ v', V.Reach v v₁ ∧ V.step v₁ v₂ ∧ V.Reach v₂ v' ∧ R w v') ∨
      ∃ v', V.Reach v v' ∧ R w v' ∧ Inv w :=
  WSim.proof_reach_step hS Inv hstep hmove hr hR hI

end Sys

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A X Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 X] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

/-! ## A thread with no result on the right -/

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- A step of a thread leaves the other threads, but the one that it makes. -/
theorem Step.pool_val_other {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s t : 𝔸}
    {B N : Finset 𝔸} (h : Step M sem σ g s B N σ') (hts : t ≠ s) (htB : t ∉ B) :
    σ'.pool.val t = σ.pool.val t :=
  Step.proof_pool_val_other h hts htB

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- After a step that is not a return, the thread is gone, or the pool has the threads that it
had. -/
theorem Step.grow_or_gone {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸}
    {B N : Finset 𝔸} (h : Step M sem σ g s B N σ')
    (hnr : ∀ x p, σ.pool.val s ≠ some (Tree.ret x, p)) :
    s ∉ σ'.pool.dom ∨ σ.pool.dom ⊆ σ'.pool.dom :=
  Step.proof_grow_or_gone h hnr

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 A] [Nominal 𝔸 Y] in
/-- A step that makes the measure less keeps that `t` has no result on the right: it is a return, or
it ends its thread. -/
theorem NoRight.estep {Q : Type u} {part : Q → Part 𝔸 W Fml} {t : 𝔸}
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × Q} (h : NoRight t v)
    (hs : EStep M sem part v v') (hμ : rmeas v' < rmeas v) : NoRight t v' :=
  NoRight.proof_estep h hs hμ

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 Y] in
/-- A move of the environment keeps that `t` has no result on the right. -/
theorem NoRight.emove {Q : Type u} {part : Q → Part 𝔸 W Fml}
    {mv : Q → Finset 𝔸 → Finset 𝔸 → MvLbl 𝔸 W Fml (Y ⊕ A) → Q → Prop} {t : 𝔸}
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × Q} (h : NoRight t v)
    (hm : EMove sem part mv v v') : NoRight t v' :=
  NoRight.proof_emove h hm

section Stuck

variable {E : Env 𝔸 W Fml Y} {F : E.Q → Prop}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Y] in
/-- From a state in `F`, with no move, a run is steps, and stays in `F`. -/
theorem sreach_of_stuck (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (h : (sys M sem E).Reach u u') (hF : F u.2.2) :
    (sys M sem E).SReach u u' ∧ F u'.2.2 :=
  proof_sreach_of_stuck hstuck h hF

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Y] in
/-- From a state in `F`, it steps for ever, or has a thread at `⊥`. -/
theorem DivF.div (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (h : DivF M sem E F u) (hF : F u.2.2) :
    (sys M sem E).Div u :=
  DivF.proof_div hstuck h hF

/-- With more names known. -/
theorem DivF.more [MulAction (FinPerm 𝔸) E.Q] (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {sd : Finset 𝔸} (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q))
    {D D' : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q} (hK : Known E D σ q) (hsd : sd ⊆ D)
    (hD : D ⊆ D') (h : DivF M sem E F (D, σ, q)) : DivF M sem E F (D', σ, q) :=
  DivF.proof_more hW hE hsem hF hK hsd hD h

variable {d : Y ⊕ A → Tree (thrSigF 𝔸 Fml S).R Y}

omit [Nominal 𝔸 A] [Nominal 𝔸 Y] in
/-- Beside the environment that goes on, a step and a move from a state of `E` in `F` come to one. -/
theorem resume_keep (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}
    (hF : F v.2.2.2.2) (h : (sys M sem (E.resume M sem d F)).tr v v') : F v'.2.2.2.2 :=
  proof_resume_keep hstuck hF h

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 A] [Nominal 𝔸 Y] in
/-- The runs beside `E₀`, from a state in `ok` which the steps and the moves keep, are runs beside
`E₀.gate ok`, from any flag. -/
theorem gate_of_ok {E₀ : Env 𝔸 W Fml (Y ⊕ A)} (ok : E₀.Q → Prop)
    (hok : ∀ u u', ok u.2.2 → (sys M sem E₀).tr u u' → ok u'.2.2) :
    Sys.Sim (sys M sem E₀) (sys M sem (E₀.gate ok))
      (fun u v => ok u.2.2 ∧ ∃ b, v = (u.1, u.2.1, (u.2.2, b))) :=
  proof_gate_of_ok ok hok

omit [Nominal 𝔸 A] [Nominal 𝔸 Y] in
/-- **Beside the gate, the flag is set only in `F`**, when `E` has no marked move, and no move from
a state in `F`: the marked moves are the steps of the threads that go on, from `F`. -/
theorem loop_flag (hmk : ∀ q B N l q', ¬ E.move q B N l true q')
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    {ok : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q → Prop}
    {u w : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) ×
      ((Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) × Bool)}
    (h : (sys M sem ((E.resume M sem d F).gate ok)).Reach u w)
    (hu : u.2.2.2 = true → F u.2.2.1.2.2) : w.2.2.2 = true → F w.2.2.1.2.2 :=
  proof_loop_flag hmk hstuck h hu

omit [Nominal 𝔸 A] [Nominal 𝔸 Y] in
/-- The pool that goes on does the same. -/
theorem FutJ.divF (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} (h : FutJ M sem E d F v) (hB : BRel sem E d v u) :
    DivF M sem E F u :=
  FutJ.proof_divF hW hM h hB

section GateFut

variable {ok : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q → Prop}
  {g e : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × ((Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) × Bool)}

omit [Nominal 𝔸 A] [Nominal 𝔸 Y] in
theorem futJ_of_reach (hr : (sys M sem ((E.resume M sem d F).gate ok)).Reach g e)
    (h : FutJ M sem E d F (e.1, e.2.1, e.2.2.1)) : FutJ M sem E d F (g.1, g.2.1, g.2.2.1) :=
  proof_futJ_of_reach hr h

omit [Nominal 𝔸 A] [Nominal 𝔸 Y] in
theorem futJ_of_div (hd : (sys M sem ((E.resume M sem d F).gate ok)).Div e)
    (hF : F e.2.2.1.2.2) : FutJ M sem E d F (e.1, e.2.1, e.2.2.1) :=
  proof_futJ_of_div hd hF

omit [Nominal 𝔸 A] [Nominal 𝔸 Y] in
theorem futJ_of_bot (hb : e.2.2.1.1.AtBot) (hF : F e.2.2.1.2.2) :
    FutJ M sem E d F (e.1, e.2.1, e.2.2.1) :=
  proof_futJ_of_bot hb hF

omit [Nominal 𝔸 A] [Nominal 𝔸 Y] in
theorem futJ_of_inf (hmk : ∀ q B N l q', ¬ E.move q B N l true q')
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    (hi : (sys M sem ((E.resume M sem d F).gate ok)).Inf g) :
    FutJ M sem E d F (g.1, g.2.1, g.2.2.1) :=
  proof_futJ_of_inf hmk hstuck hi

end GateFut

end Stuck

/-! ## A stage, for the divergences -/

section Stage

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c c' : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {t : 𝔸}
  {u' : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {D : Finset 𝔸} {σ₁ : Cfg 𝔸 S W Fml (Y ⊕ A)}
  {x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q} {a : A} {r : Part 𝔸 W Fml}
  {σc : Cfg 𝔸 S W Fml Y} {qc : E.Q} {ρ' : Cfg 𝔸 S W Fml Y}

/-- The thread of the pool of the loop of `c'`. -/
theorem BdryAt.thr' (hB : BdryAt M sem E J sd c c' t u' D σ₁ x a r σc qc ρ') :
    u'.2.1.pool.val t = some (Tree.dagger c' a, r) :=
  BdryAt.proof_thr' hB

/-- **A stage, for the divergences.**  `E` has no marked move, and no move from a state in `F`.  Where
the thread is about to start a round and the pool of the loop of `c` comes to a state in `F` and then
diverges, the pool of the loop of `c'` does, or it has a run to a state in `F` where the thread is
about to start a round again, and from which the pool of the loop of `c` diverges.  That run has a
step, if the rounds of `c'`, from `ℓ` of them on, are not a result on the right. -/
theorem bdry_div_stage (H : LoopHyp M sem J sd c c') {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q))
    (hmk : ∀ q B N l q', ¬ E.move q B N l true q')
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    (hB : BdryAt M sem E J sd c c' t u' D σ₁ x a r σc qc ρ')
    (hd : DivF M sem E F (D, σc, qc)) (ℓ : ℕ) :
    DivF M sem E F u' ∨
      ∃ (s₃ : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q) (D₂ : Finset 𝔸)
        (σ₁₂ : Cfg 𝔸 S W Fml (Y ⊕ A)) (x₂ : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q) (a₂ : A)
        (r₂ : Part 𝔸 W Fml) (σc₂ : Cfg 𝔸 S W Fml Y) (qc₂ : E.Q) (ρ'₂ : Cfg 𝔸 S W Fml Y),
        (sys M sem E).Reach u' s₃ ∧ F s₃.2.2 ∧
          BdryAt M sem E J sd c c' t s₃ D₂ σ₁₂ x₂ a₂ r₂ σc₂ qc₂ ρ'₂ ∧
          DivF M sem E F (D₂, σc₂, qc₂) ∧
          ((∀ m, ℓ ≤ m → ∀ a', Tree.rounds c' m a ≠ Tree.ret (Sum.inr a')) →
            ∃ v₁ v₂, (sys M sem E).Reach u' v₁ ∧ (sys M sem E).step v₁ v₂ ∧
              (sys M sem E).Reach v₂ s₃) :=
  proof_bdry_div_stage H hF hmk hstuck hB hd ℓ

/-- **The divergences, beside an environment with no marked move and a set `F` of states with no
move.**  Where the thread is about to start a round and the pool of the loop of `c` comes to a state in
`F` and then diverges, so does the pool of the loop of `c'`. -/
theorem divF_dagger (H : LoopHyp M sem J sd c c') {F : E.Q → Prop}
    (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ sd, π a = a) → ∀ q, F q → F (π • q))
    (hmk : ∀ q B N l q', ¬ E.move q B N l true q')
    (hstuck : ∀ q, F q → ∀ B N l acc q', ¬ E.move q B N l acc q')
    (hB : BdryAt M sem E J sd c c' t u' D σ₁ x a r σc qc ρ')
    (hd : DivF M sem E F (D, σc, qc)) : DivF M sem E F u' :=
  proof_divF_dagger H hF hmk hstuck hB hd

/-- **(P4), loops, the divergences.**  With the hypotheses of the congruence, if the pool of the one
thread `c† a`, at a part of the invariant, diverges at a state of an environment with names, so does the
pool of `c'† a`. -/
theorem divAt_dagger (H : LoopHyp M sem J sd c c') {p : Part 𝔸 W Fml} {q : E.Q}
    {T : Tbl 𝔸 W Fml} {o : Option Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D)
    (hK : Start E D T t p o q) (hF : Fits sem (Cfg.one T t (Tree.dagger c a) p o) (E.part q))
    (q' : E.Q) (hd : DivAt M sem E D (Cfg.one T t (Tree.dagger c a) p o) q q') :
    DivAt M sem E D (Cfg.one T t (Tree.dagger c' a) p o) q q' :=
  proof_divAt_dagger H hsd ha hm hK hF q' hd

end Stage

/-! ## The congruence -/

section Congruence

variable {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c c' : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}

/-- **(P4), loops.**  Let the bodies `c` and `c'` be safe from each part of the invariant `J`, for `J`
again where they do not exit, and let `c a ≤ c' a` at each part of `J`.  Then `c† a ≤ c'† a` at each part
of `J`. -/
theorem Le.dagger (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂)
    (hcs : FunSupports (↑sd : Set 𝔸) c) (hcs' : FunSupports (↑sd : Set 𝔸) c')
    (hc : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      M.SafeD sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c a) p)
    (hc' : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      M.SafeD sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c' a) p)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      Le M sem D (c a) (c' a) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    Le M sem D (Tree.dagger c a) (Tree.dagger c' a) p :=
  Le.proof_dagger hW hM hE hI hsem hJ hcs hcs' hc hc' hle hsd ha hm

/-- **(P4), loops, for `≃`.** -/
theorem Equiv.dagger (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hJ : ∀ D₁ D₂, D₁ ⊆ D₂ → J D₁ ⊆ J D₂)
    (hcs : FunSupports (↑sd : Set 𝔸) c) (hcs' : FunSupports (↑sd : Set 𝔸) c')
    (hc : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      M.SafeD sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c a) p)
    (hc' : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      M.SafeD sem (fun D => sumPost Set.univ (J D)) (fun _ => ∅) D (c' a) p)
    (hle : ∀ D a p, sd ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A) → (a, p) ∈ J D →
      Equiv M sem D (c a) (c' a) p)
    {D : Finset 𝔸} {a : A} {p : Part 𝔸 W Fml} (hsd : sd ⊆ D)
    (ha : Supports (↑D : Set 𝔸) (Tree.ret a : Tree (thrSigF 𝔸 Fml S).R A)) (hm : (a, p) ∈ J D) :
    Equiv M sem D (Tree.dagger c a) (Tree.dagger c' a) p :=
  Equiv.proof_dagger hW hM hE hI hsem hJ hcs hcs' hc hc' hle hsd ha hm

end Congruence

end Pool

end SSA
