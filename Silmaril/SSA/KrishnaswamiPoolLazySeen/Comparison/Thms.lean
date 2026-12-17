module

public import Silmaril.SSA.KrishnaswamiPoolLazySeen.Comparison.Defs
public import Silmaril.SSA.KrishnaswamiPoolLazySeen.Thread.PoolLazy.Thms
import Silmaril.Proofs.SSA.KrishnaswamiPoolLazySeen.Comparison

/- Independent Silmaril comparison of Neel Krishnaswami's lazy observer
   at dc3d3179 and 93091d3d. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V93091d3d.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml Y Z Q : Type u} [Nominal 𝔸 Fml]
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [MulAction (FinPerm 𝔸) Q] {M : Machine 𝔸 S W}

/-- Adding the history strengthens exactly the finite-support premise. -/
theorem LzSt.supports_forget_iff (x : LzSt 𝔸 S W Fml Y Q) (s : Finset 𝔸) :
    Supports (↑s : Set 𝔸) x ↔ Supports (↑s : Set 𝔸) x.forget ∧ x.seen ⊆ s :=
  LzSt.proof_supports_forget_iff x s

/-- A fresh support exists precisely when it exists after erasure and the target is unseen. -/
theorem LzSt.fresh_iff (x : LzSt 𝔸 S W Fml Y Q) (a : 𝔸) :
    (∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) x ∧ a ∉ s) ↔
      (∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) x.forget ∧ a ∉ s) ∧ a ∉ x.seen :=
  LzSt.proof_fresh_iff x a

/-- Every chain of bindings projects, including intermediate swaps. -/
theorem LzBd.forget {x y : LzSt 𝔸 S W Fml Y Q} {l : MvLbl 𝔸 W Fml Z}
    (h : LzBd x l y) : SSA.SC.Pool.LzBd x.forget l y.forget :=
  LzBd.proof_forget h

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G B N : Finset 𝔸}
  {hid : E.Q → Finset 𝔸} {F : E.Q → Prop} {l : MvLbl 𝔸 W Fml Z} {acc : Bool}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {x y : LzSt 𝔸 S W Fml Y E.Q}

/-- The historical resumption rule sees the extra names through its fixed set. -/
theorem LzThr.forget (h : LzThr M sem E G Rs x B N l y) :
    SSA.SC.Pool.LzThr M sem E (G ∪ x.seen) Rs x.forget B N l y.forget :=
  LzThr.proof_forget h

/-- Lift a historical thread move from the enlarged fixed set. -/
theorem LzThr.record {a b : SSA.SC.Pool.LzSt 𝔸 S W Fml Y E.Q} {sn : Finset 𝔸}
    (h : SSA.SC.Pool.LzThr M sem E (G ∪ sn) Rs a B N l b) :
    LzThr M sem E G Rs (LzSt.record a sn) B N l (LzSt.record b (sn ∪ B ∪ l.names)) :=
  LzThr.proof_record h

/-- At every rest-layer move the update uses the made set and label, and the bindings stay put. -/
theorem Env.rest_history (h : (Env.rest M sem E G hid Rs F).move x B N l acc y) :
    y.seen = x.seen ∪ B ∪ l.names ∧ y.bound = x.bound :=
  Env.proof_rest_history h

/-- Exact one-move comparison when no names are hidden. The old fixed set includes the old history. -/
theorem Env.rest_iff (x y : LzSt 𝔸 S W Fml Y E.Q) :
    (Env.rest M sem E G (fun _ => ∅) Rs F).move x B N l acc y ↔
      (SSA.SC.Pool.Env.rest M sem E (G ∪ x.seen) Rs F).move x.forget B N l acc y.forget ∧
      y.seen = x.seen ∪ B ∪ l.names :=
  Env.proof_rest_iff x y

/-- This necessary condition applies to each target in both constructors of LzBd. -/
theorem LzSt.fresh_not_history {z : LzSt 𝔸 S W Fml Y Q} {u : 𝔸}
    (h : ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) z ∧ u ∉ s) : u ∉ z.history :=
  LzSt.proof_fresh_not_history h

omit [Infinite 𝔸] in
/-- The two names moved out of their original positions are saved in the head of the list. -/
theorem LzSt.history_bind (z : LzSt 𝔸 S W Fml Y Q) (w u : 𝔸) :
    z.history ⊆ (z.bind w u).history :=
  LzSt.proof_history_bind z w u

/-- Every intermediate binding preserves all previously remembered literal names. -/
theorem LzBd.history_mono {a b : LzSt 𝔸 S W Fml Y Q} (h : LzBd a l b) :
    a.history ⊆ b.history :=
  LzBd.proof_history_mono h

/-- A chain needs at least one fresh target at its first link. -/
theorem LzBd.exists_fresh {a b : LzSt 𝔸 S W Fml Y Q} (h : LzBd a l b) :
    ∃ u ∈ l.given, u ∉ a.history :=
  LzBd.proof_exists_fresh h

/-- Observer permissions remember all earlier names, new announcements and label names. -/
theorem Env.lazy_history {a b : (Env.lazy M sem E G hid Rs F).Q}
    (h : (Env.lazy M sem E G hid Rs F).move a B N l acc b) :
    lazyHistory a ⊆ lazyHistory b ∧ ↑(B ∪ l.names) ⊆ lazyHistory b :=
  Env.proof_lazy_history h

/-- In a finite run neither pool steps nor observer moves can lose remembered names. -/
theorem Env.reach_lazy_history {a b : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazy M sem E G hid Rs F).Q}
    (h : (sys M sem (Env.lazy M sem E G hid Rs F)).Reach a b) :
    lazyHistory a.2.2 ⊆ lazyHistory b.2.2 :=
  Env.proof_reach_lazy_history h

/-- A name made or mentioned at this permission cannot be a later binding target.
The intervening run may interleave pool steps with observer moves. At the later
label, `z` is the source of either `one` or `more`. -/
theorem Env.fresh_after_move {a b : (Env.lazy M sem E G hid Rs F).Q}
    {D D' : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml Z} {k : MvLbl 𝔸 W Fml Z}
    {z : LzSt 𝔸 S W Fml Y E.Q} {u : 𝔸}
    (hm : (Env.lazy M sem E G hid Rs F).move a B N l acc b)
    (hr : (sys M sem (Env.lazy M sem E G hid Rs F)).Reach (D, σ, b) (D', σ', .inl x))
    (hb : x = z ∨ LzBd x k z)
    (hf : ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) z ∧ u ∉ s) : u ∉ B ∪ l.names :=
  Env.proof_fresh_after_move hm hr hb hf

end SSA.V93091d3d.SC.Pool
