module

public import Silmaril.Proofs.Calculi.SSABridge.SpawnCalls

public section

namespace Silmaril.Calculi.SSABridge.Spawn.Proofs

open SSA (Tree)
open SSA.Machine (Sched)
open Isotope (BoundCtx)
open Isotope.LetParIter
open Isotope.LetParIter.Institution (Expr)
open Isotope.Parallel (Derivation)
open Isotope.Semantics
open Parallel (Typed pack packTree carrier environment unpack tuple tupleTy)
open Parallel.Proofs (pack_pair pack_inl pack_inr pack_ret)

variable {N W : Type} [DecidableEq N] [Infinite N] [SSA.NomSepAlg N W]
  {S : SSA.Sig} (I : SSA.Ref.Model N S W) {Γ : SSA.Ctx S} {A : S.Ty}

attribute [local instance] SSA.Machine.instNominalPUnit

set_option backward.isDefEq.respectTransparency false

private def wrap {B : S.Ty} (t : Threads I (I.ty B)) : Threads I (Ty.denote I.base (typeCode B)) :=
  cast (congrArg (Threads I) (carrier I B)) t

section Transport

variable {X X' Y Y' : Type} {B : S.Ty}

private theorem cast_lift (h : X = X') (t : I.T X) :
    Sched.lift N (cast (congrArg I.T h) t) = cast (congrArg (Threads I) h) (Sched.lift N t) := by
  cases h
  rfl

private theorem cast_seq (h : X = X') (k : Y = Y') (t : Threads I X) (f : X → Threads I Y)
    (g : X' → Threads I Y') (hg : ∀ x, g (cast h x) = cast (congrArg (Threads I) k) (f x)) :
    I.sch.seqS (cast (congrArg (Threads I) h) t) g =
      cast (congrArg (Threads I) k) (I.sch.seqS t f) := by
  cases h
  cases k
  exact congrArg (I.sch.seqS t) (funext hg)

private theorem pack_seq (t : Threads I (I.ty A)) (f : I.ty A → Threads I (I.ty B))
    (g : Ty.denote I.base (typeCode A) → Threads I (Ty.denote I.base (typeCode B)))
    (hg : ∀ x, g (pack I x) = wrap I (f x)) :
    I.sch.seqS (wrap I t) g = wrap I (I.sch.seqS t f) :=
  cast_seq I (carrier I A) (carrier I B) t f g hg

private theorem cast_join (h : X = X') (k : Y = Y') (t : Threads I X) (u : Threads I Y) :
    I.sch.joinP (cast (congrArg (Threads I) h) t) (cast (congrArg (Threads I) k) u) =
      cast (congrArg (Threads I) (congrArg₂ Prod h k)) (I.sch.joinP t u) := by
  cases h
  cases k
  rfl

private theorem pack_join (t : Threads I (I.ty A)) (u : Threads I (I.ty B)) :
    I.sch.joinP (wrap I t) (wrap I u) = wrap I (B := .prod A B) (I.sch.joinP t u) :=
  cast_join I (carrier I A) (carrier I B) t u

private theorem cast_iter (h : X = X') (k : Y = Y') (f : X → Threads I (Y ⊕ X))
    (g : X' → Threads I (Y' ⊕ X')) (x : X) (p : I.Th)
    (hg : ∀ a, g (cast h a) = cast (congrArg (Threads I) (congrArg₂ Sum k h)) (f a)) :
    I.sch.iterS g (cast h x, p) = cast (congrArg (Threads I) k) (I.sch.iterS f (x, p)) := by
  cases h
  cases k
  exact congrArg (fun c => I.sch.iterS c (x, p)) (funext hg)

end Transport

variable {L : S.LTy}

private theorem eval_emit (t : SSA.Ref.STm I Γ L) (k : Nat) (h : depth I t ≤ k) (γ : I.env Γ) :
    eval I (model I k) (emit I t k h).typing (environment I γ) = wrap I (t.den γ) := by
  induction t generalizing k with
  | lift r =>
    rw [emit, region_den, Parallel.compile_region]
    exact cast_lift I (carrier I _) _
  | seq s t ih ik =>
    simp only [emit, Expr.let₁, eval_let, ih]
    exact pack_seq I _ _ _ (fun a => ik k _ (γ, a))
  | par r s t ih ik il =>
    simp only [emit, Expr.let₂, Expr.par, eval_join, ih, ik, pack_join]
    refine pack_seq I _ _ _ ?_
    rintro ⟨x, y⟩
    rw [pack_pair]
    exact il k _ ((γ, x), y)
  | case v s t ih ik =>
    simp only [emit, Expr.case, eval_case, value_den, Sched.seqS_lift_ret, SSA.Ref.STm.den]
    cases I.val v γ with
    | inl x => rw [pack_inl]; exact ih k _ (γ, x)
    | inr y => rw [pack_inr]; exact ik k _ (γ, y)
  | @iter Γ L A v s ih =>
    simp only [emit, Expr.iter, eval_iter, value_den, Sched.seqS_lift_ret]
    exact cast_iter I (carrier I A) (carrier I L.erase) _ _ _ _ (fun a => ih k _ (γ, a))
  | spawn e s ih ik =>
    cases k with
    | zero => exact (Nat.not_succ_le_zero _ (max_le_iff.mp h).1).elim
    | succ k =>
      simp only [emit, eval_let, start_den, ih, eval_lift]
      exact pack_seq I (A := .unit) _ _ _ (fun _ => ik (k + 1) _ γ)

theorem emit_den (t : SSA.Ref.STm I Γ L) (k : Nat) (h : depth I t ≤ k) (γ : I.env Γ) :
    run I (emit I t k h) γ = t.den γ := by
  simp [run, eval_emit, wrap]

end Silmaril.Calculi.SSABridge.Spawn.Proofs
