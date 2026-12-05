module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Guard.Defs
import Silmaril.Compiler.Core.Verified.ConvInt.Thms
import Silmaril.Cerberus.Core.SeqReach.Defs

public section
namespace Silmaril.Proofs.Compiler.Core.GlobalBranch.Guard

open Silmaril.Cerberus Core Core.Dynamics
open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Guard
open Silmaril.Compile.Core.Verified.ConvInt
open Core.PureEval

theorem lookupKey {α : Type} {env : Map Sym α} {x y : Sym} (h : x.key = y.key) :
    env.lookup x = env.lookup y := by
  unfold Map.lookup
  rw [show MapKey.key x = MapKey.key y from h]

theorem call_eval {file : Program} {tags : Mem.Concrete.Tags} {env : Env}
    {ci binder : Sym} {e : PE} {n : Int}
    (runtime : isConvInt file ci = true) (shape : signedCall ci binder e = true)
    (found : env.lookup binder = some (.object (.integer n))) (fits : IsInt n) :
    Evals file tags env e (.object (.integer n)) := by
  unfold signedCall at shape
  split at shape
  · rename_i _ ann f _ tyAnn ann₂ z
    simp only [Bool.and_eq_true] at shape
    obtain ⟨hf, hz⟩ := shape
    have runtime' : isConvInt file f = true := by
      unfold isConvInt lookupFun at runtime ⊢
      rw [lookupKey (beq_iff_eq.mp hf), lookupKey (beq_iff_eq.mp hf)]
      exact runtime
    apply objectInt_eval runtime' fits
    exact .cons (.val (v := .ctype (intTy tyAnn))) (.cons (.sym ((lookupKey (beq_iff_eq.mp hz)).trans found)) .nil)
  · cases shape

theorem bit_eval {file : Program} {tags : Mem.Concrete.Tags} {env : Env} {e : PE} {n : Int}
    (shape : loadedBit n e = true) : Evals file tags env e (specified n) := by
  unfold loadedBit at shape
  split at shape
  · rename_i _ a b z
    have h := beq_iff_eq.mp shape
    subst z
    exact .ctor (.cons .val .nil) rfl
  · cases shape

theorem eqTail_eval {file : Program} {tags : Mem.Concrete.Tags} {env : Env}
    {ci l r : Sym} {p : PE} {x y : Int} (checked : isConvInt file ci = true)
    (hx : IsInt x) (hy : IsInt y) (shape : eqTail ci l r p = true)
    (lx : env.lookup l = some (.object (.integer x))) (ly : env.lookup r = some (.object (.integer y))) :
    Evals file tags env p (specified (if x == y then 1 else 0)) := by
  unfold eqTail at shape
  split at shape
  · rename_i _ outer test a₀ b₀ _ _
    simp only [Bool.and_eq_true] at shape
    obtain ⟨⟨⟨sa, sb⟩, sy⟩, sn⟩ := shape
    have a := call_eval (tags := tags) checked sa lx hx
    have b := call_eval (tags := tags) checked sb ly hy
    have cmp : Evals file tags env (.mk test () (.op .eq a₀ b₀)) (boolean (x == y)) :=
      .op (b := .eq) (.cons a (.cons b .nil)) rfl
    by_cases h : x == y
    · simp only [h, ite_true] at *
      exact .ifTrue cmp (bit_eval sy)
    · have ht : (x == y) = false := Bool.eq_false_of_not_eq_true h
      simp only [ht, Bool.false_eq_true, ite_false] at *
      exact .ifFalse cmp (bit_eval sn)
  · cases shape

theorem lookupFirst {env : Env} {x y : Sym} {v w : Val} :
    (extendEnv [(x, v), (y, w)] env).lookup x = some v :=
  lookup_one (a := x) (env := extendEnv [(y, w)] env) rfl

theorem lookupSecond {env : Env} {x y : Sym} {v w : Val} (ne : y.key ≠ x.key) :
    (extendEnv [(x, v), (y, w)] env).lookup y = some w := by
  change (extendEnv [(x, v)] (extendEnv [(y, w)] env)).lookup y = some w
  rw [lookup_one_other ne]
  exact lookup_one rfl

theorem eqCase_eval {file : Program} {tags : Mem.Concrete.Tags} {env : Env}
    {ci l r : Sym} {p : PE} {x y : Int} (checked : isConvInt file ci = true)
    (hx : IsInt x) (hy : IsInt y) (shape : eqCase ci l r p = true)
    (lx : env.lookup l = some (specified x)) (ly : env.lookup r = some (specified y)) :
    Evals file tags env p (specified (if x == y then 1 else 0)) := by
  unfold eqCase at shape
  split at shape
  · simp only [Bool.and_eq_true, bne_iff_ne] at shape
    obtain ⟨⟨⟨sl, sr⟩, ne⟩, tail⟩ := shape
    refine .case_ (.ctor (.cons (.sym ((lookupKey (beq_iff_eq.mp sl)).trans lx))
      (.cons (.sym ((lookupKey (beq_iff_eq.mp sr)).trans ly)) .nil)) rfl) rfl ?_
    exact eqTail_eval checked hx hy tail lookupFirst (lookupSecond (Ne.symm ne))
  · cases shape

theorem truthValue_eval {file : Program} {tags : Mem.Concrete.Tags} {env : Env}
    {binder : Sym} {p : PE} {n : Int} (shape : truthValue binder p = true)
    (found : env.lookup binder = some (.object (.integer n))) :
    Evals file tags env p (boolean (!(n == 1))) := by
  unfold truthValue at shape
  split at shape
  · rename_i _ outer na eq sa ref va yes no
    have get : env.lookup ref = some (.object (.integer n)) := (lookupKey (beq_iff_eq.mp shape)).trans found
    let rhs : PE := .mk va () (.val (.object (.integer 1)))
    let cmp : PE := .mk eq () (.op .eq (.mk sa () (.sym ref)) rhs)
    have eqEval : Evals file tags env cmp (boolean (n == 1)) :=
      .op (.cons (.sym get) (.cons .val .nil)) rfl
    by_cases h : n == 1
    · have neg : Evals file tags env (.mk na () (.not cmp)) .false :=
        .not (.cons (by simpa [h, boolean] using eqEval) .nil) rfl
      simp only [h, Bool.not_true, boolean, Bool.false_eq_true, ite_false]
      exact .ifFalse neg .val
    · have f := Bool.eq_false_of_not_eq_true h
      have neg : Evals file tags env (.mk na () (.not cmp)) .true :=
        .not (.cons (by simpa [f, boolean] using eqEval) .nil) rfl
      simp only [f, Bool.not_false, boolean, ite_true]
      exact .ifTrue neg .val
  · cases shape

/-- The continuation is evaluated on the tuple binders from this very arena,
not an environment with anonymous comparison operands. -/
theorem evalTail {ci : Sym} (s : PairStage ci) {file : Program} {tags : Mem.Concrete.Tags}
    (env : Env) (checked : Silmaril.Compile.Core.Verified.ConvInt.isConvInt file ci = true)
    {x y : Int} (hx : IsInt x) (hy : IsInt y) :
    Evals file tags (extendEnv [(s.lhs, specified x), (s.rhs, specified y)] env)
      s.tail (specified (if x == y then 1 else 0)) :=
  eqCase_eval checked hx hy s.tailOK lookupFirst (lookupSecond s.distinct)

/-- A specified equality-to-zero result reaches the checked specified arm of
`Ecase`, not the retained nondeterministic fallback. -/
theorem truthReaches (s : TruthStage) (file : Program) (labels : Labels) (env : Env)
    (m : Mem.Concrete.State) (k : List Frame) (n : Int) (found : env.lookup s.ref = some (specified n)) :
    SeqReach.Reaches file labels ⟨.effectExpr s.body env, k, m⟩
      ⟨.value (Dynamics.boolean (!(n == 1))), k, SeqReach.focusMemory s.pureAnn (SeqReach.focusMemory s.ann m)⟩ := by
  let localEnv := extendEnv [(s.binder, .object (.integer n))] env
  refine (SeqReach.effect_case_reaches s.ann (SeqReach.pure_symbol s.refAnn s.ref env _ found)
    (s.selects n) k m).trans ?_
  apply SeqReach.effect_pure_reaches s.pureAnn _ k _
  intro frames mem
  have eval := truthValue_eval (file := file) (tags := Core.PureEval.tagsOf file mem) s.tailOK
    (show localEnv.lookup s.binder = some (.object (.integer n)) from
      Silmaril.Compile.Core.Verified.ConvInt.lookup_one rfl)
  exact Core.PureEval.Eval.sound file _ eval labels frames mem rfl

end Silmaril.Proofs.Compiler.Core.GlobalBranch.Guard
