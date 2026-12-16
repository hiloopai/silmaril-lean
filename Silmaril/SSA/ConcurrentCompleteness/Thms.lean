module

public import Silmaril.SSA.ConcurrentCompleteness.Holed.Thms
public import Silmaril.SSA.Krishnaswami.Conc.Ctx.Thms
import Silmaril.Proofs.SSA.ConcurrentCompleteness.Regions
import Silmaril.Proofs.SSA.ConcurrentCompleteness.Ends
import Silmaril.Proofs.SSA.ConcurrentCompleteness.Comparison
import Silmaril.Proofs.SSA.ConcurrentCompleteness.Syntax

/-!
# Closed scheduler equality does not recover Krishnaswami's open-pool equality

New results on *ssa-v2*, concurrent notes §6.4. See [the guide](README.md).
-/

public section

namespace SSA.ConcurrentCompleteness

open Nom SepAlg Ref Pool
open scoped ProdAlg

universe u

/-! ## Recursive tree contexts and syntactic contexts -/

/-- Erasure commutes with substitution, even in untyped, infinitely recursive trees. -/
theorem forget_plug {𝔸 Fml X A : Type u} {S H : ActSig.{u}}
    {r r' : Fill 𝔸 S Fml H} (h : ∀ j γ, Tree.forget (r j γ) = Tree.forget (r' j γ))
    (Φ : A → PoolTraces.Head 𝔸 Fml S H X A) (a : A) :
    Tree.forget (PoolTraces.plug Φ r a) = Tree.forget (PoolTraces.plug Φ r' a) :=
  Proofs.forget_plug h Φ a

section

variable {𝔸 Fml W : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 Fml] {S H : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ j, Nominal 𝔸 (H.Arg j)] [∀ j, Nominal 𝔸 (H.Ret j)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {ty : HoleTy 𝔸 W Fml H}
  {s : Finset 𝔸} {r r' : Fill 𝔸 S Fml H}

/-- Adequacy (P6) for certified recursive contexts, including recursion inside a child. -/
theorem treeCtxEq_of_equiv [Nonempty Fml] (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a)
    (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hr : Fill.Has M sem ty s r) (hr' : Fill.Has M sem ty s r')
    (he : Fill.Equiv M sem ty s r r') : TreeCtxEq M sem ty s r r' :=
  Proofs.treeCtxEq_of_equiv hW hM hE hI hsem hr hr' he

/-- Pointwise identical erased trees yield the same closed outcomes. -/
theorem treeCtxEq_of_forget (hr : Fill.Has M sem ty s r) (hr' : Fill.Has M sem ty s r')
    (h : ∀ j γ, Tree.forget (r j γ) = Tree.forget (r' j γ)) : TreeCtxEq M sem ty s r r' :=
  ⟨hr, hr', fun _ _ _ _ Φ _ _ _ _ a _ _ _ _ _ _ _ _ _ => by rw [forget_plug h Φ a]⟩

end

section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ₀ Γ : Ctx S} {l₀ l : S.LTy}
  {r r' : CTm T Γ₀ l₀ .reg}

/-- Erasure through any region context of the calculus, without a typing or effect restriction. -/
theorem forget_context (h : ∀ γ, Tree.forget (r.den γ) = Tree.forget (r'.den γ))
    (C : CCtx T Γ₀ l₀ Γ l .reg) (γ : I.env Γ) :
    Tree.forget ((C.plug r).den γ) = Tree.forget ((C.plug r').den γ) :=
  Proofs.forget_context h C γ

/-- For valid regions the open observer on the singleton hole type compares exactly
the environments and parts of the original region judgement. -/
theorem fill_equiv_iff_poolEqAt {L : LTyR T.parts Γ₀ l₀} {P : CAssn T Γ₀}
    (hr : CValidReg L r P) (hr' : CValidReg L r' P) :
    Fill.Equiv I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') ↔ PoolEqAt r r' P :=
  Proofs.fill_equiv_iff_poolEqAt hr hr'

end

/-! ## A stationary open test -/

/-- The scheduler receives exactly the same allocation for any two invariants. -/
theorem forget_allocate {𝔸 Fml : Type u} {S : ActSig.{u}} (R R' : Fml) :
    Tree.forget (allocate (𝔸 := 𝔸) (S := S) R) = Tree.forget (allocate R') :=
  Proofs.forget_allocate R R'

section

variable {𝔸 W Fml : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 Fml] {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {R R' : Fml}
  {t : 𝔸} {D : Finset 𝔸}

/-- A fresh allocation followed by return leaves the formula in a free table entry. -/
theorem allocation_ends (hP : Precise sem R) (hr : emp ∈ sem R) (ℓ : 𝔸) (hℓ : ℓ ∉ D) :
    ∃ σ : Cfg 𝔸 S W Fml 𝔸,
      Ends M sem (Pool.Env.still 𝔸 emp) D (Cfg.closed t (allocate R) emp) .unit σ .unit ∧
      σ.lk.val ℓ = some (R, .free emp) :=
  Proofs.allocation_ends hP hr ℓ hℓ

/-- The corresponding closed scheduler has a fresh exit with the initial empty heap. -/
theorem allocation_exits [∀ k, Nominal 𝔸 (S.Arg k)] (hE : M.Equivariant) (hI : M.NoInvent)
    (hs : SafeRet M sem D (allocate R) emp) (hP : Precise sem R) (hr : emp ∈ sem R)
    (ht : t ∈ D) (ℓ : 𝔸) (hℓ : ℓ ∉ D) :
    M.withSched.ExitsTo (run (St.init (Tree.forget (allocate R)))) emp
      (Res.mk (supp (𝔸 := 𝔸) (ℓ, (emp : W)) \ D) (ℓ, emp)) :=
  Proofs.allocation_exits hE hI hs hP hr ht ℓ hℓ

/-- Every way to reach such a table in the stationary test used that very formula. -/
theorem end_formula {σ : Cfg 𝔸 S W Fml 𝔸} {ℓ : 𝔸}
    (he : Ends M sem (Pool.Env.still 𝔸 emp) D (Cfg.closed t (allocate R) emp) .unit σ .unit)
    (hl : σ.lk.val ℓ = some (R', .free emp)) : R = R' :=
  Proofs.end_formula he hl

/-- Even one direction of the open order recovers an allocation’s formula. -/
theorem formula_of_showsLe (hp : Precise sem R) (hr : emp ∈ sem R)
    (h : ShowsLe M sem D (allocate R) (allocate R') emp) : R = R' :=
  Proofs.formula_of_showsLe hp hr h

end

/-! ## Strictness in the standard model -/

variable (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸]

/-- The empty initial pool part with the main thread’s observation token satisfies the precondition. -/
theorem pre_inhabited :
    ((emp, Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (Std.Fml 𝔸)) ∈ (pre 𝔸).sat PUnit.unit :=
  ⟨rfl, rfl⟩

/-- The closed region allocates once and returns the lock. -/
theorem den_region (n : ℕ) (γ : (Std.model 𝔸).env []) :
    (region 𝔸 n).den γ = allocate (𝔸 := 𝔸) (S := (Std.model 𝔸).sig) (⟨.emp, n⟩ : Std.Fml 𝔸) :=
  Proofs.den_region 𝔸 n γ

/-- Both sides are derivable at the same contract and effect in either mode, with no laws. -/
theorem typed {n m k : ℕ} (hk : k = n ∨ k = m) (μ : Mode) :
    CDerOn (Std.specs 𝔸) (Std.eff 𝔸) (fun _ _ _ _ => False) CRule.NoEqEffect
      (.reg μ (label 𝔸 n m) (region 𝔸 k) (pre 𝔸) (Fx.both Fx.nbOnly Fx.one)) :=
  Proofs.typed 𝔸 hk μ

/-- Both regions satisfy the semantic premise of P6. -/
theorem valid {n m k : ℕ} (hk : k = n ∨ k = m) :
    CValidReg (label 𝔸 n m) (region 𝔸 k) (pre 𝔸) :=
  Proofs.valid 𝔸 hk

/-- The scheduler has an actual exit with a bound fresh name and an empty heap. -/
theorem region_returns (n : ℕ) (ℓ : 𝔸) :
    ∃ O, (Std.model 𝔸).Mt.withSched.out
      (run (St.init (Tree.forget ((region 𝔸 n).den PUnit.unit)))) emp = some O ∧
      some (Res.mk {ℓ} (ℓ, (emp : Heap 𝔸))) ∈ O :=
  Proofs.region_returns 𝔸 n ℓ

/-- Open-pool equivalence recovers the exact level. -/
theorem poolEqAt_iff (n m : ℕ) :
    PoolEqAt (region 𝔸 n) (region 𝔸 m) (pre 𝔸) ↔ n = m :=
  Proofs.poolEqAt_iff 𝔸 n m

/-- Every level gives the same tree after erasure. -/
theorem forget_region (n m : ℕ) (γ : (Std.model 𝔸).env []) :
    Tree.forget ((region 𝔸 n).den γ) = Tree.forget ((region 𝔸 m).den γ) := by
  rw [den_region, den_region]
  exact forget_allocate _ _

/-- All safe recursive programs with holes agree on the closed scheduler outcomes. -/
theorem treeCtxEq (n m : ℕ) :
    TreeCtxEq (Std.model 𝔸).Mt (Std.thr 𝔸).sem (regTy (label 𝔸 n m) (pre 𝔸)) ∅
      (regFill (region 𝔸 n)) (regFill (region 𝔸 m)) :=
  treeCtxEq_of_forget (valid 𝔸 (.inl rfl)).has (valid 𝔸 (.inr rfl)).has
    (fun _ γo => forget_region 𝔸 n m γo.1)

/-- The same conclusion in every syntactic region context and every initial heap. -/
theorem out_context (n m : ℕ) {Γ : Ctx Std.sig} {l : Std.sig.LTy}
    (C : CCtx (Std.thr 𝔸) [] (.arr (.base Std.SBase.lck)) Γ l .reg)
    (γ : (Std.model 𝔸).env Γ) (w : Heap 𝔸) :
    (Std.model 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug (region 𝔸 n)).den γ)))) w =
      (Std.model 𝔸).Mt.withSched.out (run (St.init (Tree.forget ((C.plug (region 𝔸 m)).den γ)))) w := by
  rw [forget_context (forget_region 𝔸 n m) C γ]

/-- Negative answer to the converse of P6 for recursive tree contexts. -/
theorem tree_counterexample :
    CValidReg (label 𝔸 0 1) (region 𝔸 0) (pre 𝔸) ∧
    CValidReg (label 𝔸 0 1) (region 𝔸 1) (pre 𝔸) ∧
    TreeCtxEq (Std.model 𝔸).Mt (Std.thr 𝔸).sem (regTy (label 𝔸 0 1) (pre 𝔸)) ∅
      (regFill (region 𝔸 0)) (regFill (region 𝔸 1)) ∧
    ¬ PoolEqAt (region 𝔸 0) (region 𝔸 1) (pre 𝔸) :=
  ⟨valid 𝔸 (.inl rfl), valid 𝔸 (.inr rfl), treeCtxEq 𝔸 0 1,
    fun h => Nat.zero_ne_one ((poolEqAt_iff 𝔸 0 1).mp h)⟩

/-- Counterexample to the converse of `SSA.Ref.PoolEqAt.ctxEq` using the original
inductive tests, in the standard model with both validity premises. -/
theorem counterexample :
    CValidReg (label 𝔸 0 1) (region 𝔸 0) (pre 𝔸) ∧
    CValidReg (label 𝔸 0 1) (region 𝔸 1) (pre 𝔸) ∧
    Fill.CtxEq (Std.model 𝔸).Mt (Std.thr 𝔸).sem (regTy (label 𝔸 0 1) (pre 𝔸)) ∅
      (regFill (region 𝔸 0)) (regFill (region 𝔸 1)) ∧
    ¬ PoolEqAt (region 𝔸 0) (region 𝔸 1) (pre 𝔸) :=
  ⟨valid 𝔸 (.inl rfl), valid 𝔸 (.inr rfl), ctxEq 𝔸 0 1, (tree_counterexample 𝔸).2.2.2⟩

/-- Even restricted to closed standard-model regions, the reverse of P6 is false. -/
theorem not_complete :
    ¬ (∀ (l : Std.sig.LTy) (L : LTyR (Std.thr 𝔸).parts [] l) (P : CAssn (Std.thr 𝔸) [])
      (r r' : CTm (Std.thr 𝔸) [] l .reg), CValidReg L r P → CValidReg L r' P →
      Fill.CtxEq (Std.model 𝔸).Mt (Std.thr 𝔸).sem (regTy L P) ∅ (regFill r) (regFill r') →
      PoolEqAt r r' P) := by
  obtain ⟨hr, hr', he, hn⟩ := counterexample 𝔸
  exact fun h => hn (h _ _ _ _ _ hr hr' he)

end SSA.ConcurrentCompleteness
