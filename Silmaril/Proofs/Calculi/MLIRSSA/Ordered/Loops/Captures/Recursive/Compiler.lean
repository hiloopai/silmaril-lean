module

public import Silmaril.Proofs.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive.Cycle

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive.Proofs

open Silmaril.MLIR
open _root_.SSA (Tree)
open Captures.Proofs (Fits)
open Traces (source resume round)

variable {O : Pure.OpSignature} (M : Model (Instr O)) {Γ S C P R : Ctx} {k : Kind}
  {t : Emit O (scope S C Γ) (.condition P)} {b : Emit O (scope P C Γ) (.yield S)}
  {test : Run M (scope S C Γ) (.condition P)} {body : Run M (scope P C Γ) (.yield S)}

private theorem repeat_eq (x : Arith.Env Γ) (z : Arith.Env C)
    (ht : Correct M t test) (hb : Correct M b body) (yes : Bool) (v : Point M P) :
    source M (repeatCode (cycle t b) (if yes then 1 else 0)) (input M (extend M x z v).1) v.2 =
      chain M (if yes then Tree.dagger (step M (test ∘ extend M x z) (body ∘ extend M x z)) v
        else Tree.ret (.inr v)) (fun p => Tree.ret (.inr (frame M x z p))) := by
  cases yes
  · erw [repeatCode, ite_eq_left rfl, source, Fits.all (Fits.first M _), chain_ok]; rfl
  · erw [repeatCode, ite_eq_right (by decide : (1 : Fin 2) ≠ 0), source, Fits.all (Fits.first M _),
      feedback M x z ht hb v, Tree.bind_assoc]
    refine congrArg _ (funext fun r => (Tree.ret_bind _ _).trans ?_)
    cases r with
    | inl _ => rfl
    | inr p =>
      change source M (.yield (Layout.all (Layout.last _ _))) _ _ = _
      erw [source, Fits.all (Fits.last M _ (extend M x z p).1)]; rfl

private theorem loop_eq {a : Emit O Γ (.enter S C)} {d : Emit O (scope P C Γ) k}
    {setup : Run M Γ (.enter S C)} {next : Run M (scope P C Γ) k}
    (ha : Correct M a setup) (ht : Correct M t test) (hb : Correct M b body) (hd : Correct M d next) :
    Correct M (loopCode a t b d) (loop M setup test body next) := by
  intro F out endAt w h ok g ρ τ e x s hx hw
  unfold loopCode
  erw [loop, chain_assoc]
  refine ha _ _ _ ?_ s hx (Fits.append hx hw)
  intro _ _ term _ _ _ y u hy hs
  let z := term.captures.eval y
  let v : Point M S := (term.init.eval y, u)
  change source M _ _ _ = chain M
    (chain M (iterate M (test ∘ extend M x z) (body ∘ extend M x z) v) (next ∘ extend M x z)) h
  erw [chain_assoc, iterate, chain_assoc]
  refine testCode_eq M x z ht _ (fun yes p => chain M
    (if yes then Tree.dagger (step M (test ∘ extend M x z) (body ∘ extend M x z)) p else Tree.ret (.inr p))
    (fun a => chain M (next (extend M x z a)) h)) w ?_ v
    (Fits.append (Fits.append (hy.select term.init) (hy.select term.captures)) hs.front) hs.suffix
  intro _ ws σ env yes p wire saved
  erw [source, wire]
  change Tree.bind (source M _ (input M (extend M x z p).1) p.2) _ = _
  erw [repeat_eq M x z ht hb yes p, bind_chain]
  refine chain_congr M _ fun val => ?_
  erw [Tree.ret_bind]
  exact hd endAt w h ok _ (Fits.last M env (extend M x z val).1) (saved.older _)

private theorem correct (c : Block O Γ k) : Correct M (emit c) (eval M c) := by
  induction c with
  | done t =>
    intro _ _ d _ h ok _ _ _ e x s hx hw
    erw [eval, finish, chain_ok]
    exact ok _ _ _ _ _ _ hx hw
  | letIf t yes no rest hy hn hr => exact switch_eq M t hy hn hr
  | letWhile a t b d ha ht hb hd => exact loop_eq M ha ht hb hd
  | letOp op xs next ih =>
    intro _ _ d z h ok _ _ _ e x s hx hw
    change source M (.prim (.call op) _ _) e s = _
    erw [source, hx.pick, eval, call, chain, Tree.bind_node]
    refine congrArg _ (funext fun r => ?_)
    rcases r with err | ⟨ys, u⟩
    · erw [Sum.elim_inl, Tree.ret_bind]; rfl
    · cases ys with
      | cons v vs =>
        cases vs
        exact ih d z h ok u (hx.push (BitVec.ofFin v.down)) (hw.older _)

theorem close_eq (c : Block O Γ (.yield R)) (x : Arith.Env Γ) (s : M.State) :
    source M (close c) (input M x) s = behavior M c x s :=
  isolate_eq M (correct M c) x s

end Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive.Proofs
