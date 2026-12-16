module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Traces.Defs
import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Loops.Traces.Switch

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Traces.Proofs

open Silmaril.SSA.RVSDG (Dialect)
open Silmaril.SSA.RVSDG.MLIR.Graph.Feedback (Code Operands)
open _root_.SSA (Tree IndexedFreyd)

variable {V : Type} {D : Dialect.{0,0} V PUnit} (M : Model D)
  {g : Scope V} {a b : Row V} {Γ : SSA.Ctx (sig D)}

private theorem continue_eq (v : Program D g a Γ)
    (k : Program D (g ++ [a]) b (packet a :: frame g :: Γ))
    (d : (free M).interp.ctx Γ) (env : Env M g) (s : M.State) :
    (free M).interp.interp (continueWith v k) (d, (env, s)) =
      Tree.bind ((free M).interp.interp v (d, (env, s))) (resume M fun r =>
        (free M).interp.interp k (((d, (env, s)), r), (env.snoc r.1, r.2))) := by
  erw [continueWith]
  repeat' erw [SSA.Interp.interp]
  repeat' first | erw [IndexedFreyd.pure_bind] | erw [IndexedFreyd.reidx_pure]
  rfl

private theorem body_eq (t : Program D [a] (.control 2 :: a) (packet a :: Γ))
    (d : (free M).interp.ctx Γ) (p : Carry M a) :
    (free M).interp.interp (loopBody t) (d, p) =
      Tree.bind ((free M).interp.interp t ((d, p), ((p.1, .unit), p.2)))
        (fun r => Tree.ret (turn M r)) := by
  erw [loopBody]
  repeat' erw [SSA.Interp.interp]
  erw [IndexedFreyd.pure_bind_pure, IndexedFreyd.pure_bind]
  rfl

/-- Freeze the ambient context by reindexing along a point. -/
theorem iter_eq {E X Y Z : Type} {R : E → Type} (f : Z × X → Tree R (Y ⊕ X)) (d : Z) (x : X) :
    (Tree.contMonad R).iter f (d, x) = Tree.dagger (fun p => f (d, p)) x := by
  rw [Tree.dagger_eq_iter]
  exact congrFun ((Tree.contMonad R).iter_reidx (fun _ : PUnit => d) f) (.unit, x)

private theorem iterate_eq (w : Operands g a)
    (t : Program D [a] (.control 2 :: a) (packet a :: frame g :: Γ))
    (d : (free M).interp.ctx Γ) (env : Env M g) (s : M.State) :
    (free M).interp.interp (iterate w t) (d, (env, s)) =
      Tree.dagger (fun p => (free M).interp.interp (loopBody t) ((d, (env, s)), p))
        (w.read .nil env, s) := by
  unfold iterate
  generalize loopBody t = u
  erw [SSA.Interp.interp, SSA.Interp.interp, SSA.Interp.interp,
    IndexedFreyd.pure_bind_pure, IndexedFreyd.pure_bind]
  exact iter_eq ((free M).interp.interp u) (d, (env, s)) (w.read .nil env, s)

theorem compile_tree (c : Code D g b)
    (d : (free M).interp.ctx Γ) (env : Env M g) (s : M.State) :
    (free M).interp.interp (compile c (Γ := Γ)) (d, (env, s)) = source M c env s := by
  induction c generalizing Γ s with
  | «yield» w =>
    erw [compile, source]
    repeat' erw [SSA.Interp.interp]
    erw [IndexedFreyd.pure_bind_pure, IndexedFreyd.pure_bind_pure]
    rfl
  | prim f w k ih =>
    erw [compile, continue_eq, source]
    repeat' erw [SSA.Interp.interp]
    erw [IndexedFreyd.pure_bind_pure, IndexedFreyd.pure_bind, Tree.bind_node]
    refine congrArg _ (funext fun r => (Tree.ret_bind r _).trans ?_)
    exact congrFun (congrArg (resume M) (funext fun p => ih _ _ _)) r
  | choose w arms k ha hk =>
    erw [compile, continue_eq, source]
    cases hw : w.read .nil env with
    | cons i x =>
      refine congrArg₂ Tree.bind ?_ (congrArg (resume M) (funext fun r => hk _ _ _))
      refine (select_eq (free M).interp _ _ _ _ i.down ((x, .unit), s) ?_).trans (ha i.down _ _ _)
      repeat' erw [SSA.Interp.interp]
      erw [IndexedFreyd.pure_bind_pure]
      change Tree.ret (Ordered.action (layout M) (.select w) (env, s)) = _
      erw [Ordered.action, hw]
      rfl
  | @feedback g a b w body k hb hk =>
    erw [compile, continue_eq, source, iterate_eq]
    refine congrArg₂ Tree.bind ?_ (congrArg (resume M) (funext fun r => hk _ _ _))
    have eq : (fun p => (free M).interp.interp (loopBody (Γ := frame g :: Γ) (compile body))
          ((d, (env, s)), p)) = round M (source M body) := by
      funext p
      erw [body_eq, hb]
      rfl
    erw [eq]
    rfl

end Silmaril.MLIRSSA.Ordered.Loops.Traces.Proofs
