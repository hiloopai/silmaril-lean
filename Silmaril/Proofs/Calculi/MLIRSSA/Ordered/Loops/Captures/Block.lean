module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Syntax
public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Semantics
public import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Loops.Captures.Layout

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Captures.Proofs

open Silmaril.MLIR
open Silmaril.MLIR.Arith (Width)
open Silmaril.MLIR.SCF.IfWhile (LoopArm)
open Silmaril.SSA.RVSDG.MLIR.Graph.Feedback (Code Operands)
open _root_.SSA (Tree)
open Traces (Behavior source)

variable {O : Pure.OpSignature} (M : Model (Instr O)) {Γ F I J R : List Width}
  {T : List Width → Type} {X Y : Type} {g : Scope Empty} {out : Row Empty}

theorem bind_eval (k : End M T X) (fail : Error M → Computation M X) (c : Pure.Code O T Γ)
    (x : Arith.Env Γ) (s : M.State) (f : X → Computation M Y) :
    Tree.bind (eval M k fail c x s) f =
      eval M (fun t y u => Tree.bind (k t y u) f) (fun e => Tree.bind (fail e) f) c x s := by
  induction c generalizing s with
  | terminator => rfl
  | letOp op args rest ih =>
    erw [eval, Tree.bind_node, eval]
    refine congrArg _ (funext fun r => ?_)
    cases r with
    | inl => rfl
    | inr p => exact ih _ _

theorem eval_congr {k l : End M T X} {f h : Error M → Computation M X}
    (hk : ∀ {Γ} (t : T Γ) y u, k t y u = l t y u) (hf : ∀ e, f e = h e)
    (c : Pure.Code O T Γ) (x : Arith.Env Γ) (s : M.State) :
    eval M k f c x s = eval M l h c x s := by
  have eq : @k = @l := funext fun _ => funext fun t => funext fun y => funext fun u => hk t y u
  rw [eq, funext hf]

theorem block_eq (k : Finish O T F out) (a : End M T (Result M out)) (z : Arith.Env F)
    (hk : ∀ {Γ g} (t : T Γ) (ρ : Layout g Γ) (τ : Layout g F) e y u,
      Fits M ρ e y → Fits M τ e z → source M (k t ρ τ) e u = a t y u)
    (c : Pure.Code O T Γ) {ρ : Layout g Γ} {τ : Layout g F} {e : Env M g} {x : Arith.Env Γ}
    (s : M.State) (hx : Fits M ρ e x) (hz : Fits M τ e z) :
    source M (block k c ρ τ) e s = eval M a (fun r => Tree.ret (.inl r)) c x s := by
  induction c generalizing g s with
  | terminator t => exact hk t ρ τ e x s hx hz
  | letOp op args rest ih =>
    erw [block, source, hx.pick, eval]
    refine congrArg _ (funext fun r => ?_)
    rcases r with err | ⟨xs, u⟩
    · rfl
    · cases xs with
      | cons v vs =>
        cases vs
        exact ih u (hx.push (BitVec.ofFin v.down)) (hz.older _)

theorem yield_eq (c : Pure.Code O (SCF.Yield R) Γ) {ρ : Layout g Γ} {e : Env M g} {x : Arith.Env Γ}
    (s : M.State) (hx : Fits M ρ e x) :
    source M (yieldBlock c ρ) e s = evaluateYield M c x s := by
  refine block_eq M _ _ x ?_ c s hx hx
  rintro _ _ ⟨xs⟩ _ _ _ _ _ h _
  erw [source, h.pick]; rfl

theorem fits_replace {A B C : List Width} {p : Arith.Env A} {z : Arith.Env C} {x : Arith.Env I}
    {y : Arith.Env B} {e : Env M g} {ρ : Layout g (scope A C I)} {σ : Layout g B}
    (h : Fits M ρ e ((p.append z).append x)) (k : Fits M σ e y) :
    Fits M (replaceArgs A C I ρ σ) e ((y.append z).append x) :=
  Fits.append (k.append (Fits.suffix h.front)) h.suffix

theorem bit (v : BitVec 1) : v.toFin = if v.getLsbD 0 then 1 else 0 := by
  rcases v with ⟨i⟩
  revert i; decide

theorem test_eq {ρ : Layout g Γ} {e : Env M g} {x : Arith.Env Γ} (h : Fits M ρ e x)
    (t : Arith.Var Γ Pure.i1) {ws : Operands g out} {ys : Data M out} (hw : ws.read .nil e = ys) :
    (Silmaril.SSA.RVSDG.Wires.read (.cons (ρ t) ws) .nil e) =
      .cons ⟨if (x.get t).getLsbD 0 then 1 else 0⟩ ys := by
  have eq := h t
  erw [bit] at eq
  exact congrArg₂ Silmaril.SSA.RVSDG.Tuple.cons eq hw

theorem before_eq (l : LoopArm O I J) (x : Arith.Env I) (z : Arith.Env l.Captures)
    (k : ∀ {g}, Operands g (.control 2 :: row (payload l)) → Code (Instr O) g out)
    (f : Bool → Point M l.Payload → Behavior M out)
    (hk : ∀ {g} (ws : Operands g (.control 2 :: row (payload l))) (e : Env M g) (b : Bool) (p : Point M l.Payload),
      ws.read .nil e = .cons ⟨if b then 1 else 0⟩ (pack M ((p.1.append z).append x)) →
        source M (k ws) e p.2 = f b p)
    {ρ : Layout g (scope l.State l.Captures I)} {e : Env M g} (v : Point M l.State)
    (h : Fits M ρ e ((v.1.append z).append x)) :
    source M (before l k ρ) e v.2 = check M l x z f (fun err => Tree.ret (.inl err)) v := by
  refine block_eq M _ _ _ ?_ l.before v.2 h h
  rintro _ _ ⟨test, xs⟩ σ τ d y u hy hs
  exact hk _ d _ (xs.eval y, u) (test_eq M hy test (Fits.all (fits_replace M hs (hy.select xs))))

end Silmaril.MLIRSSA.Ordered.Loops.Captures.Proofs
