module

public import Silmaril.SSA.BasePreservation.Parallel.Defs
public import Silmaril.SSA.BaseStructure.Read.Thms
public import Silmaril.SSA.BasePreservation.Invariant.Thms
import Silmaril.Proofs.SSA.BasePreservation.Parallel.Separation

/-!
# S7 inside base parallel composition

New results for Neel Krishnaswami's *ssa-v2*. See `NOTICES/KrishnaswamiSSA`
and `docs/projects/compilers/ssa-v2/comparisons/base-par-beta.md`.
-/

public section

namespace SSA.BasePreservation.Parallel
open Ref Nom SSA.Std BaseStructure Escape Conservativity.Sequential

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l k : sig.LTy} {p : sig.CTy}
  {A B : sig.Ty} {P : Assn (model N) Γ} {ε : Fx} {μ : Mode}

/-! ## A necessary test for every derivation -/

theorem cut_subst (z : Test) (r : RTm (model N) Γ l p) (σ : Subst Γ Δ) :
    cut z (r.subst σ) = (cut z r).subst σ :=
  Proofs.cut_subst z r σ

theorem cut_ssubst (z : Test) (r : RTm (model N) Γ l p) (u : RTm (model N) Γ k (.lab l)) :
    cut z (r.ssubst u) = (cut z r).ssubst (cut z u) :=
  Proofs.cut_ssubst z r u

/-- Both sides of any equation may be tested. The original axiom field is empty. -/
theorem Test.check (z : Test) {j : Site.J N} (d : Proven j) : Proven (z.judgment j) :=
  Proofs.test_der z d

theorem Test.valid (z : Test) {j : Site.J N} (d : Proven j) : (z.judgment j).Valid :=
  Proofs.valid (z.check d)

/-! ## Typing in either direction -/

variable {x x' : RTm (model N) Γ (.arr A) .reg} {y y' : RTm (model N) Γ (.arr B) .reg}
  {r r' : RTm (model N) (B :: A :: Γ) l .reg} {L : LTyR (model N) Γ l}

/-- This conclusion applies even when the derivation uses equality to change effects. -/
theorem head_grade (d : Proven (.reg μ L (.par x y r) P ε)) (hp : ∃ γ w, w ∈ P.sat γ) :
    μ = .part ∧ ε = Fx.none :=
  Proofs.head_grade d hp

/-- In each of the three positions, either leave arbitrary code alone or use
any λ_lab equation between embedded programs. No restriction on the proof. -/
theorem rewrite_iff (u : Change x x') (v : Change y y') (w : Change r r') :
    Proven (.reg μ L (.par x y r) P ε) ↔ Proven (.reg μ L (.par x' y' r') P ε) :=
  Proofs.rewrite_iff u v w

variable {X : LTyR (model N) Γ (.arr .unit)} {t : RTm (model N) Γ (.arr .unit) .reg}

/-- Recover a typing of the thread even if its sibling owned part of the input. -/
theorem project (left : Bool) (d : Proven (.reg μ X (beside left t) P ε)) :
    Proven (.reg μ X t P ε) :=
  Proofs.project left d

theorem beside_iff (left : Bool) (ht : t.Thr) :
    Proven (.reg .part X (beside left t) P Fx.none) ↔ Proven (.reg .part X t P Fx.none) :=
  ⟨project left, Proofs.inject left ht⟩

/-! ## Equational congruence fails even for pure threads -/

theorem jump_equation (a b : Bool) : LEqv (jump (Γ := Γ) a) (jump b) :=
  Proofs.jump_equation a b

theorem jump_base (a b : Bool) :
    Proven (.eqReg (exit N) (embed (model N) (jump a)) (embed (model N) (jump b)) .emp) :=
  Proofs.jump_base a b

theorem pair_tree (a b : Bool) (γ : (model N).env []) :
    (pair N a b).den γ = Tree.ret () :=
  Proofs.pair_tree a b γ

theorem pair_type (a b : Bool) :
    Proven (.reg .part (exit N) (pair N a b) .emp Fx.none) :=
  Proofs.pair_type a b

theorem pair_valid (a b c d : Bool) :
    (Judg.eqReg (𝓔 := HeapTypicality.effects N) (exit N) (pair N a b) (pair N c d) .emp).Valid :=
  Proofs.pair_valid a b c d

/-- Four spellings of the very same computation give four distinct equation classes. -/
theorem pair_iff (a b c d : Bool) :
    Proven (.eqReg (exit N) (pair N a b) (pair N c d) .emp) ↔ a = c ∧ b = d :=
  Proofs.pair_iff a b c d

/-! ## Ghost counterexamples in either thread -/

/-- Reverse stoup β can lose all typings at a fixed exit. -/
theorem expansion (left : Bool) (γ : (model N).env (Invariant.loc :: Γ)) :
    let u := Invariant.receiver N (Γ := Γ)
    let v := Invariant.dispose N
    let L := Invariant.emptyExit N
    let P := Invariant.cell N
    Proven (.reg .part L (beside left (u.ssubst v)) P Fx.none) ∧
      ∀ m ε, ¬ Proven (.reg m L (beside left (.slet v u)) P ε) :=
  Proofs.expansion left γ

/-- The opposite direction fails on a different program, even with a permissive exit. -/
theorem contraction (N : Type) [DecidableEq N] [Infinite N] (left : Bool) :
    let v : Tm sig .pure [Addr] Addr := .var .z
    let r := Read.readObserve (𝔸 := N) v
    let t := RTm.lam (A := .unit) (Read.readJump (𝔸 := N) v.wk)
    let L := LTyR.arr (I := model N) .unit .top Fx.one
    let P := pt (𝔸 := N) v (numT 0)
    Proven (.reg .part L (beside left (.slet t r)) P Fx.none) ∧
      ∀ m ε, ¬ Proven (.reg m L (beside left (r.ssubst t)) P ε) :=
  Proofs.contraction N left

end SSA.BasePreservation.Parallel
