module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Heap.Thms

import Iris.ProgramLogic.Lifting

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Heap

open Silmaril.Semantics.Rust.RustBelt.CPS
open Silmaril.Semantics.Rust.RustBelt.Operational (Location Order)
open Iris Iris.BI Iris.ProgramLogic

variable {GF : BundledGFunctors} [LRustG GF]
local bi (IProp GF)

/-- Once there is a head step, context inversion reduces each primitive step to
a head step. Restore the mask and interpretation before running the next WP. -/
private theorem wp_heap_step {e : Expr} {E : CoPset} {P : IProp GF} {Φ : Value → IProp GF}
    (notValue : e.toValue = none)
    (det : ∀ {σ r₁ σ₁ r₂ σ₂ children}, HeadStep e σ r₁ σ₁ [] → HeadStep e σ r₂ σ₂ children →
      r₂ = r₁ ∧ σ₂ = σ₁ ∧ children = [])
    (step : ∀ σ, heapCtx σ ∗ P ={E}=∗
      ∃ r next, ⌜HeadStep e σ r next []⌝ ∗ heapCtx next ∗ ▷ WP r @ E {{ Φ }}) :
    P ⊢ WP e @ E {{ Φ }} := by
  iintro HP
  iapply wp_lift_step notValue
  iintro %σ %_ %_ %_ %_ Hσ
  imod step σ $$ [$Hσ $HP] with ⟨%r, %next, %head, Hσ, Hwp⟩
  have base : BaseStep.Reducible (e, σ) := ⟨[], r, next, [], rfl, head⟩
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    exact EctxLanguage.primStep_reducible_of_baseStep_reducible base
  inext
  iintro %_ %_ %_ %prim -
  obtain ⟨_, head'⟩ := EctxLanguage.baseStep_of_primStep_of_baseStep_reducible base prim
  obtain ⟨rfl, rfl, rfl⟩ := det head head'
  imod Hclose with -
  imodintro
  simp only [Iris.Algebra.BigOpL.bigOpL_nil]
  iframe

private theorem read_head_det {o : Order} {l : Location} {σ r₁ σ₁ r₂ σ₂ children}
    (first : HeadStep (.read o (.lit (.loc l))) σ r₁ σ₁ [])
    (second : HeadStep (.read o (.lit (.loc l))) σ r₂ σ₂ children) :
    r₂ = r₁ ∧ σ₂ = σ₁ ∧ children = [] := by
  cases first
  case control h => cases h
  all_goals
    cases second
    case control h => cases h
    simp_all

private theorem write_head_det {o : Order} {l : Location} {e : Expr} {σ r₁ σ₁ r₂ σ₂ children}
    (first : HeadStep (.write o (.lit (.loc l)) e) σ r₁ σ₁ [])
    (second : HeadStep (.write o (.lit (.loc l)) e) σ r₂ σ₂ children) :
    r₂ = r₁ ∧ σ₂ = σ₁ ∧ children = [] := by
  cases first
  case control h => cases h
  all_goals
    cases second
    case control h => cases h
    simp_all

theorem wp_read_sc (E : CoPset) (l : Location) (q : Qp) (v : Value) :
    ▷ mapsto (GF := GF) l q v ⊢
      WP (Expr.read .sc (.lit (.loc l))) @ E {{ w, ⌜w = v⌝ ∗ mapsto l q v }} := by
  apply wp_heap_step rfl read_head_det
  intro σ
  iintro ⟨Hσ, Hcell⟩
  imod Hcell with Hcell
  iunfold mapsto at Hcell
  ihave %h := heap_readers 0 $$ [$Hσ $Hcell]
  obtain ⟨rest, lookup⟩ := h
  imodintro
  iexists v.toExpr, σ
  have head : HeadStep (.read .sc (.lit (.loc l))) σ v.toExpr σ [] := .readSc lookup
  iframe %head Hσ
  inext
  iapply wp_value (E := E) (v := v) ⟨rfl⟩
  iunfold mapsto
  iframe Hcell
  ipureintro
  rfl

theorem wp_read_na2 (E : CoPset) (l : Location) (q : Qp) (v : Value) :
    ▷ mapstoState (GF := GF) l q (.rst 1) v ⊢
      WP (Expr.read .na2 (.lit (.loc l))) @ E {{ w, ⌜w = v⌝ ∗ mapsto l q v }} := by
  apply wp_heap_step rfl read_head_det
  intro σ
  iintro ⟨Hσ, Hcell⟩
  imod Hcell with Hcell
  have update := heap_reader_update (GF := GF) (heap := σ) (l := l) (q := q) (v := v) 1 0
  simp only [Nat.zero_add] at update
  imod update $$ [$Hσ $Hcell] with ⟨%rest, %lookup, Hσ, Hcell⟩
  have head : HeadStep (.read .na2 (.lit (.loc l))) σ v.toExpr
      (σ.set l ⟨.rst rest, v⟩) [] :=
    .readNa2 (by simpa only [Nat.add_comm] using lookup)
  imodintro
  iexists v.toExpr, σ.set l ⟨.rst rest, v⟩
  iframe %head Hσ
  inext
  iapply wp_value (E := E) (v := v) ⟨rfl⟩
  iunfold mapsto
  iframe Hcell
  ipureintro
  rfl

theorem wp_read_na (E : CoPset) (l : Location) (q : Qp) (v : Value) :
    ▷ mapsto (GF := GF) l q v ⊢
      WP (Expr.read .na1 (.lit (.loc l))) @ E {{ w, ⌜w = v⌝ ∗ mapsto l q v }} := by
  apply wp_heap_step rfl read_head_det
  intro σ
  iintro ⟨Hσ, Hcell⟩
  imod Hcell with Hcell
  iunfold mapsto at Hcell
  imod heap_reader_update 0 1 $$ [$Hσ $Hcell] with ⟨%rest, %lookup, Hσ, Hcell⟩
  have head : HeadStep (.read .na1 (.lit (.loc l))) σ (.read .na2 (.lit (.loc l)))
      (σ.set l ⟨.rst (1 + rest), v⟩) [] := by
    rw [Nat.add_comm 1 rest]
    exact .readNa1 (by simpa only [Nat.zero_add] using lookup)
  imodintro
  iexists Expr.read .na2 (.lit (.loc l)), σ.set l ⟨.rst (1 + rest), v⟩
  iframe %head Hσ
  inext
  iapply wp_read_na2 E l q v
  iapply later_intro $$ Hcell

theorem wp_write_sc (E : CoPset) (l : Location) {e : Expr} {v : Value} (old : Value)
    (value : e.toValue = some v) :
    ▷ mapsto (GF := GF) l 1 old ⊢
      WP (Expr.write .sc (.lit (.loc l)) e) @ E {{ w, ⌜w = .lit .poison⌝ ∗ mapsto l 1 v }} := by
  apply wp_heap_step rfl write_head_det
  intro σ
  iintro ⟨Hσ, Hcell⟩
  imod Hcell with Hcell
  iunfold mapsto at Hcell
  imod heap_full_update (.rst 0) (.rst 0) old v $$ [$Hσ $Hcell] with ⟨%lookup, Hσ, Hcell⟩
  have head : HeadStep (.write .sc (.lit (.loc l)) e) σ (.lit .poison)
      (σ.set l ⟨.rst 0, v⟩) [] := .writeSc value lookup
  imodintro
  iexists Expr.lit .poison, σ.set l ⟨.rst 0, v⟩
  iframe %head Hσ
  inext
  iapply wp_value (E := E) (e := Expr.lit .poison) (v := Value.lit .poison) ⟨rfl⟩
  iunfold mapsto
  iframe Hcell
  ipureintro
  rfl

theorem wp_write_na2 (E : CoPset) (l : Location) {e : Expr} {v : Value} (old : Value)
    (value : e.toValue = some v) :
    ▷ mapstoState (GF := GF) l 1 .wst old ⊢
      WP (Expr.write .na2 (.lit (.loc l)) e) @ E {{ w, ⌜w = .lit .poison⌝ ∗ mapsto l 1 v }} := by
  apply wp_heap_step rfl write_head_det
  intro σ
  iintro ⟨Hσ, Hcell⟩
  imod Hcell with Hcell
  imod heap_full_update .wst (.rst 0) old v $$ [$Hσ $Hcell] with ⟨%lookup, Hσ, Hcell⟩
  have head : HeadStep (.write .na2 (.lit (.loc l)) e) σ (.lit .poison)
      (σ.set l ⟨.rst 0, v⟩) [] := .writeNa2 value lookup
  imodintro
  iexists Expr.lit .poison, σ.set l ⟨.rst 0, v⟩
  iframe %head Hσ
  inext
  iapply wp_value (E := E) (e := Expr.lit .poison) (v := Value.lit .poison) ⟨rfl⟩
  iunfold mapsto
  iframe Hcell
  ipureintro
  rfl

theorem wp_write_na (E : CoPset) (l : Location) {e : Expr} {v : Value} (old : Value)
    (value : e.toValue = some v) :
    ▷ mapsto (GF := GF) l 1 old ⊢
      WP (Expr.write .na1 (.lit (.loc l)) e) @ E {{ w, ⌜w = .lit .poison⌝ ∗ mapsto l 1 v }} := by
  apply wp_heap_step rfl write_head_det
  intro σ
  iintro ⟨Hσ, Hcell⟩
  imod Hcell with Hcell
  iunfold mapsto at Hcell
  imod heap_full_update (.rst 0) .wst old old $$ [$Hσ $Hcell] with ⟨%lookup, Hσ, Hcell⟩
  have head : HeadStep (.write .na1 (.lit (.loc l)) e) σ (.write .na2 (.lit (.loc l)) e)
      (σ.set l ⟨.wst, old⟩) [] := .writeNa1 value lookup
  imodintro
  iexists Expr.write .na2 (.lit (.loc l)) e, σ.set l ⟨.wst, old⟩
  iframe %head Hσ
  inext
  iapply wp_write_na2 E l old value
  iapply later_intro $$ Hcell

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Heap
