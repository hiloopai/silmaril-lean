module

import Silmaril.SSA.RestrictiveExits.Uniform.Thms
import Silmaril.SSA.RestrictiveExits.TemporaryClient

open SSA SSA.Ref SSA.Std SSA.SepAlg
open scoped ProdAlg
open Silmaril.SSA.RestrictiveExits
open Uniform.Stages

noncomputable section

private abbrev Γ : Ctx sig := .base .tid :: Temporary.ctx
private abbrev Q : FmlIn (thr ℕ) Γ := Temporary.formula.wk
private abbrev v : Tm sig .pure Γ (.base .tid) := .var .z

example (γ : (model ℕ).env Γ) : ∃ w, w ∈ ((handle v Q).star .emp).sat γ := by
  rw [SSA.Std.star_emp]
  exact ⟨(_, .none), rfl, rfl⟩

example (a : ℕ) : ∃ w ∈ (Q.assn.star .emp).sat ((((), 1), 0), a), w.1.1 = Temporary.pointer := by
  rw [SSA.Std.star_emp]
  exact Temporary.witness 0 1

example (b : Bool) :
    CDer (specs ℕ) (eff ℕ) (ax ℕ) (.eqReg b (.arr .unit (Q.assn.star .emp).wk .one)
      (.join v (short.emb (thr ℕ))) (.join v (padded.emb (thr ℕ))) ((handle v Q).star .emp)) :=
  joined v Q .emp .one

example (b : Bool) :
    Uniform.RegionS8 (specs ℕ) (eff ℕ) (ax ℕ) b ↔
    Uniform.LoopS8 (specs ℕ) (eff ℕ) (ax ℕ) b :=
  Uniform.heap_iff

example : ∃ w, w ∈ (Assn.emp : CAssn (thr ℕ) []).sat () := ⟨_, rfl⟩

open Uniform.Scheduler

example :
    LEqv one two ∧
    CDer (specs ℕ) (eff ℕ) (ax ℕ) (.reg .part .top (one.emb (thr ℕ)) .emp Fx.none) ∧
    CDer (specs ℕ) (eff ℕ) (ax ℕ) (.reg .part .top (two.emb (thr ℕ)) .emp Fx.none) :=
  ⟨dead_entry, both .emp⟩
