module

public import Silmaril.SSA.Krishnaswami.Par.ChRace.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Par.ChRace

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/ChRace.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {U U' Z Z' Y : Type u} [Nominal 𝔸 U] [Nominal 𝔸 U']

/-- Choices keep a finite support. -/
theorem Sched.Reach.finSupp {𝒮 : M.Sched} {t t' : Tree S.R U} (h : 𝒮.Reach t t')
    (ht : Tree.FinSupp 𝔸 t) : Tree.FinSupp 𝔸 t' :=
  Sched.Reach.proof_finSupp h ht

theorem _root_.SSA.Tree.FinSupp.sub {a : S.Act} {κ : S.R a → Tree S.R U}
    (h : Tree.FinSupp 𝔸 (Tree.node a κ)) (b : S.R a) : Tree.FinSupp 𝔸 (κ b) :=
  _root_.SSA.Tree.FinSupp.proof_sub h b

theorem _root_.SSA.Tree.FinSupp.fs_val {t : Tree S.R U} (h : Tree.FinSupp 𝔸 t) : (Tree.fs 𝔸 t).1 = t :=
  _root_.SSA.Tree.FinSupp.proof_fs_val h

namespace Sched

variable {𝒮 : M.Sched}

/-! ## The trees of a race -/

theorem raceL_node (a : S.Act) (κ : S.R a → Tree S.R U) (d : Tree S.R Z) :
    𝒮.raceL (Tree.node a κ) d = Tree.node a fun b => 𝒮.race (κ b) d :=
  proof_raceL_node a κ d

theorem raceR_node (t : Tree S.R U) (a : S.Act) (κ : S.R a → Tree S.R Z) :
    𝒮.raceR t (Tree.node a κ) = Tree.node a fun b => 𝒮.race t (κ b) :=
  proof_raceR_node t a κ

theorem raceL_bot (d : Tree S.R Z) : 𝒮.raceL (⊥ : Tree S.R U) d = ⊥ :=
  proof_raceL_bot d

theorem raceR_bot (t : Tree S.R U) : 𝒮.raceR t (⊥ : Tree S.R Z) = ⊥ :=
  proof_raceR_bot t

/-- `t ; k` has not ended if `t` has not. -/
theorem _root_.SSA.Tree.bind_ne_ret {R : S.Act → Type u} {X Y : Type u} {t : Tree R X}
    (h : ∀ x, t ≠ Tree.ret x) (k : X → Tree R Y) (y : Y) : t.bind k ≠ Tree.ret y :=
  _root_.SSA.Tree.proof_bind_ne_ret h k y

/-- A race has ended exactly if its main tree has. -/
theorem race_ne_ret (t : Tree S.R U) {d : Tree S.R Z} (hd : ∀ z, d ≠ Tree.ret z)
    (p : Z × FsTree 𝔸 S U) : 𝒮.race t d ≠ Tree.ret p :=
  proof_race_ne_ret t hd p

theorem race_eq_ret {t : Tree S.R U} {d : Tree S.R Z} {p : Z × FsTree 𝔸 S U}
    (h : 𝒮.race t d = Tree.ret p) : d = Tree.ret p.1 ∧ p = (p.1, Tree.fs 𝔸 t) :=
  proof_race_eq_ret h

theorem raceL_ne_ret {t : Tree S.R U} (ht : ∀ u, t ≠ Tree.ret u) (d : Tree S.R Z)
    (p : Z × FsTree 𝔸 S U) : 𝒮.raceL t d ≠ Tree.ret p := by
  intro e
  obtain ⟨u, -, rfl, -⟩ := Tree.side_eq_ret e
  exact ht u rfl

theorem raceR_ne_ret (t : Tree S.R U) {d : Tree S.R Z} (hd : ∀ z, d ≠ Tree.ret z)
    (p : Z × FsTree 𝔸 S U) : 𝒮.raceR t d ≠ Tree.ret p := by
  intro e
  obtain ⟨z, -, rfl, -⟩ := Tree.side_eq_ret e
  exact hd z rfl

/-- One choice from a tree of a race. -/
theorem ChStep.of_race {t : Tree S.R U} {d : Tree S.R Z} {T T' : Tree S.R (Z × FsTree 𝔸 S U)}
    (hf : 𝒮.RForm t d T) (hs : 𝒮.ChStep T T') :
    (∀ z, d ≠ Tree.ret z) ∧ ∃ t' d', 𝒮.Reach t t' ∧ 𝒮.Reach d d' ∧ 𝒮.RForm t' d' T' :=
  ChStep.proof_of_race hf hs

/-- The trees that choices lead to from a tree of a race. -/
theorem Reach.of_rform {t : Tree S.R U} {d : Tree S.R Z} {T T' : Tree S.R (Z × FsTree 𝔸 S U)}
    (hr : 𝒮.Reach T T') (hf : 𝒮.RForm t d T) :
    ∃ t' d', 𝒮.Reach t t' ∧ 𝒮.Reach d d' ∧ 𝒮.RForm t' d' T' :=
  Reach.proof_of_rform hr hf

/-- The trees that choices lead to from `race(t, d)`. -/
theorem Reach.of_race {t : Tree S.R U} {d : Tree S.R Z} {T' : Tree S.R (Z × FsTree 𝔸 S U)}
    (hr : 𝒮.Reach (𝒮.race t d) T') :
    ∃ t' d', 𝒮.Reach t t' ∧ 𝒮.Reach d d' ∧ 𝒮.RForm t' d' T' :=
  Reach.proof_of_race hr

theorem ChStep.race_left {t t' : Tree S.R U} (hs : 𝒮.ChStep t t') {d : Tree S.R Z}
    (hd : ∀ z, d ≠ Tree.ret z) : 𝒮.Reach (𝒮.race t d) (𝒮.race t' d) :=
  ChStep.proof_race_left hs hd

theorem ChStep.race_right (t : Tree S.R U) {d d' : Tree S.R Z} (hs : 𝒮.ChStep d d') :
    𝒮.Reach (𝒮.race t d) (𝒮.race t d') :=
  ChStep.proof_race_right t hs

theorem Reach.race_right (t : Tree S.R U) {d d' : Tree S.R Z} (h : 𝒮.Reach d d') :
    𝒮.Reach (𝒮.race t d) (𝒮.race t d') :=
  Reach.proof_race_right t h

/-- Choices of the thread, and then of the main tree, are choices of the race. -/
theorem Reach.race {t t' : Tree S.R U} {d d' : Tree S.R Z} (h₁ : 𝒮.Reach t t')
    (h₂ : 𝒮.Reach d d') (hd : ∀ z, d ≠ Tree.ret z) :
    𝒮.Reach (𝒮.race t d) (𝒮.race t' d') :=
  Reach.proof_race h₁ h₂ hd

theorem reach_raceL {t : Tree S.R U} {d : Tree S.R Z} (ht : ∀ u, t ≠ Tree.ret u)
    (hd : ∀ z, d ≠ Tree.ret z) : 𝒮.Reach (𝒮.race t d) (𝒮.raceL t d) :=
  proof_reach_raceL ht hd

theorem reach_raceR {t : Tree S.R U} {d : Tree S.R Z} (ht : ∀ u, t ≠ Tree.ret u)
    (hd : ∀ z, d ≠ Tree.ret z) : 𝒮.Reach (𝒮.race t d) (𝒮.raceR t d) :=
  proof_reach_raceR ht hd

/-- Choices lead from `race(t, d)` to each tree of its form. -/
theorem RForm.reach {t : Tree S.R U} {d : Tree S.R Z} {T : Tree S.R (Z × FsTree 𝔸 S U)}
    (hf : 𝒮.RForm t d T) : 𝒮.Reach (𝒮.race t d) T :=
  RForm.proof_reach hf

/-! ## The heads of a race -/

/-- The main tree ends. -/
theorem head_race_end {t t' : Tree S.R U} {d : Tree S.R Z} {z : Z} (h₁ : 𝒮.Reach t t')
    (h₂ : 𝒮.Reach d (Tree.ret z)) (hd : ∀ z, d ≠ Tree.ret z) :
    𝒮.Head (𝒮.race t d) (Tree.ret (z, Tree.fs 𝔸 t')) :=
  proof_head_race_end h₁ h₂ hd

/-- An action of a head of the thread. -/
theorem head_race_left {t : Tree S.R U} {d d' : Tree S.R Z} {a : S.Act}
    {κ : S.R a → Tree S.R U} (h₁ : 𝒮.Head t (Tree.node a κ)) (h₂ : 𝒮.Reach d d')
    (hd' : ∀ z, d' ≠ Tree.ret z) :
    𝒮.Head (𝒮.race t d) (Tree.node a fun b => 𝒮.race (κ b) d') :=
  proof_head_race_left h₁ h₂ hd'

/-- An action of a head of the main tree. -/
theorem head_race_right {t t' : Tree S.R U} {d : Tree S.R Z} {a : S.Act}
    {κ : S.R a → Tree S.R Z} (h₁ : 𝒮.Reach t t') (h₂ : 𝒮.Head d (Tree.node a κ)) :
    𝒮.Head (𝒮.race t d) (Tree.node a fun b => 𝒮.race t' (κ b)) :=
  proof_head_race_right h₁ h₂

theorem head_race_bot_left {t : Tree S.R U} (h₁ : 𝒮.Reach t ⊥) {d : Tree S.R Z}
    (hd : ∀ z, d ≠ Tree.ret z) : 𝒮.Head (𝒮.race t d) ⊥ :=
  proof_head_race_bot_left h₁ hd

theorem head_race_bot_right (t : Tree S.R U) {d : Tree S.R Z} (h₂ : 𝒮.Reach d ⊥) :
    𝒮.Head (𝒮.race t d) ⊥ :=
  proof_head_race_bot_right t h₂

/-- The heads of `race(t, d)`. -/
theorem Head.of_race {t : Tree S.R U} {d : Tree S.R Z} {h : Tree S.R (Z × FsTree 𝔸 S U)}
    (hh : 𝒮.Head (𝒮.race t d) h) :
    (∃ z, d = Tree.ret z ∧ h = Tree.ret (z, Tree.fs 𝔸 t)) ∨
      ((∀ z, d ≠ Tree.ret z) ∧
        ((∃ z t', 𝒮.Reach t t' ∧ 𝒮.Reach d (Tree.ret z) ∧ h = Tree.ret (z, Tree.fs 𝔸 t')) ∨
        (∃ (a : S.Act) (κ : S.R a → Tree S.R U) (d' : Tree S.R Z), 𝒮.Head t (Tree.node a κ) ∧
          𝒮.Reach d d' ∧ (∀ z, d' ≠ Tree.ret z) ∧ h = Tree.node a fun b => 𝒮.race (κ b) d') ∨
        (∃ (a : S.Act) (κ : S.R a → Tree S.R Z) (t' : Tree S.R U), 𝒮.Reach t t' ∧
          𝒮.Head d (Tree.node a κ) ∧ h = Tree.node a fun b => 𝒮.race t' (κ b)) ∨
        (h = ⊥ ∧ (𝒮.Reach t ⊥ ∨ 𝒮.Reach d ⊥)))) :=
  Head.proof_of_race hh

/-! ## `race` is monotone -/

/-- `race` is monotone.  The thread that it returns is compared by the simulation. -/
theorem Le.race {σ : U → U' → Prop} {ρ : Z → Z' → Prop} {t : Tree S.R U} {t' : Tree S.R U'}
    {d : Tree S.R Z} {d' : Tree S.R Z'} (ht : Tree.FinSupp 𝔸 t) (ht' : Tree.FinSupp 𝔸 t')
    (h₁ : 𝒮.Le σ t t') (h₂ : 𝒮.Le ρ d d') :
    𝒮.Le (fun p p' => ρ p.1 p'.1 ∧ 𝒮.Le σ p.2.1 p'.2.1) (𝒮.race t d) (𝒮.race t' d') :=
  Le.proof_race ht ht' h₁ h₂

/-! ## `race` and `;` -/

/-- A race with `d ; f` is a race with `d`, and then a race of what is left of the thread
with `f`. -/
theorem race_bind {t : Tree S.R U} (ht : Tree.FinSupp 𝔸 t) (d : Tree S.R Z)
    (f : Z → Tree S.R Y) :
    𝒮.race t (d.bind f) = (𝒮.race t d).bind fun r => 𝒮.race r.2.1 (f r.1) :=
  proof_race_bind ht d f

end Sched

end Machine

end SSA
