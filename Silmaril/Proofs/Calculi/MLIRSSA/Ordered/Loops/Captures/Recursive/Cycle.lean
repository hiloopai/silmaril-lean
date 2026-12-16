module

public import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive.Composition
import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Loops.Captures.Iteration

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive.Proofs

open Silmaril.MLIR
open Silmaril.SSA.RVSDG.MLIR.Graph.Feedback (Code Operands)
open _root_.SSA (Tree)
open Captures.Proofs (Fits fits_replace test_eq transport)
open Traces (Behavior source round)

variable {O : Pure.OpSignature} (M : Model (Instr O)) {Γ S C P F : Ctx}
  (x : Arith.Env Γ) (z : Arith.Env C)

@[expose] def frame (v : Point M P) : Carry M (row (scope P C Γ)) :=
  (pack M (extend M x z v).1, v.2)

variable {t : Emit O (scope S C Γ) (.condition P)} {b : Emit O (scope P C Γ) (.yield S)}
  {test : Run M (scope S C Γ) (.condition P)} {body : Run M (scope P C Γ) (.yield S)}
  (ht : Correct M t test) (hb : Correct M b body)

local notation "D" => scope P C Γ
local notation "testAt" => test ∘ extend M x z
local notation "bodyAt" => body ∘ extend M x z
local notation "save" => frame M x z

include ht in
theorem testCode_eq {out g} {ρ : Layout g (scope S C Γ)} {τ : Layout g F} {e : Env M g}
    (endAt : ∀ {g}, Operands g (.control 2 :: row D) → Layout g F → Code (Instr O) g out)
    (h : Bool → Point M P → Behavior M out) (w : Arith.Env F)
    (ok : ∀ {g} (ws : Operands g (.control 2 :: row D)) (σ : Layout g F) (env : Env M g)
      (yes : Bool) (p : Point M P), ws.read .nil env = .cons ⟨if yes then 1 else 0⟩ (save p).1 →
      Fits M σ env w → source M (endAt ws σ) env p.2 = h yes p)
    (v : Point M S) (hv : Fits M ρ e (extend M x z v).1) (hw : Fits M τ e w) :
    source M (testCode t endAt ρ τ) e v.2 =
      chain M ((testAt) v) (fun ((yes, y), u) => h yes (y, u)) := by
  refine ht _ _ _ ?_ v.2 hv (Fits.append hv hw)
  rintro _ _ ⟨cond, xs⟩ _ _ _ y u hy hs
  exact ok _ _ _ _ (xs.eval y, u) (test_eq M hy cond (Fits.all (fits_replace M hs.front (hy.select xs))))
    hs.suffix

private def output (yes : Bool) (p : Point M P) : Result M (.control 2 :: row D) :=
  .inr (.cons ⟨if yes then 1 else 0⟩ (save p).1, p.2)

include ht hb

private theorem cycle_eq (v : Point M P) :
    source M (cycle t b) (input M (extend M x z v).1) v.2 =
      chain M (chain M ((bodyAt) v) (testAt)) (fun ((yes, y), s) => Tree.ret (output M x z yes (y, s))) := by
  rw [chain_assoc]
  refine hb _ _ _ ?_ v.2 (Fits.first M _) (Fits.first M _)
  rintro _ _ ⟨xs⟩ _ _ _ y u hy hs
  refine testCode_eq M x z ht _ (fun yes p => Tree.ret (output M x z yes p)) _ ?_ (xs.eval y, u)
    (fits_replace M hs (hy.select xs)) hs
  intro _ ws _ env yes p h _
  erw [source, h]; rfl

private theorem round_eq (v : Point M P) :
    round M (source M (cycle t b)) (save v) =
      Tree.bind (step M (testAt) (bodyAt) v) (fun r => Tree.ret (r.map (Sum.map id save) save)) := by
  erw [round, cycle_eq M x z ht hb v, bind_chain, step]
  conv_rhs => rw [Tree.bind_assoc]
  refine congrArg _ (funext fun r => ?_)
  rcases r with e | ⟨⟨yes, y⟩, u⟩
  · erw [Sum.elim_inl, Sum.elim_inl, Tree.ret_bind]; rfl
  · cases yes <;> erw [Sum.elim_inr, Sum.elim_inr, Tree.ret_bind, Tree.ret_bind] <;> rfl

theorem feedback (v : Point M P) :
    Tree.dagger (round M (source M (cycle t b))) (save v) =
      Tree.bind (Tree.dagger (step M (testAt) (bodyAt)) v) (fun r => Tree.ret (r.map id save)) :=
  transport _ _ _ _ (round_eq M x z ht hb) v

end Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive.Proofs
