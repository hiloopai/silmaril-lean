module

public import Silmaril.Compiler.Core.Source.PureArena.Defs

public section
namespace Silmaril.Proofs.Compiler.Core.PureArena.Soundness

open Silmaril.Cerberus Core Dynamics
open Core.PureEval (Eval tagsOf argState)
open Interleave MemoryTrace
open Silmaril.Compile.Core.PureArena

private theorem plainPure (p : PE) (env : Env) : Interleave.Plain (.pureExpr p env) :=
  ⟨(fun _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
private theorem plainApply (op : Prim) (vs : List Val) : Interleave.Plain (.apply op vs) :=
  ⟨(fun _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
private theorem plainValue (v : Val) : Interleave.Plain (.value v) :=
  ⟨(fun _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩

variable (file : Program) (tags : Mem.Concrete.Tags)

private theorem args {labels : Labels} {env : Env} {op : Prim} {ps : List PE}
    {p : PE} {k : List Frame} {m : Mem.Concrete.State}
    (start : requestAux file labels m (.pureExpr p env) k false = arguments op ps env k) :
    Local file labels false ⟨.pureExpr p env,k,m⟩ [] (argState op [] ps env k m) := by
  cases ps with
  | nil => exact .single (.next start (plainApply _ _))
  | cons e rest => exact .single (.next start (plainPure e env))

private theorem primitiveSound {op : Prim} (plain : Core.PureEval.Plain op) {p : PE}
    {ps : List PE} {vs : List Val} {v : Val} {env : Env}
    (start : ∀ labels k m, requestAux file labels m (.pureExpr p env) k false = arguments op ps env k)
    (operands : TraceSound file tags env (.inr ps) (.inr vs)) (eval : primitive op vs tags = .ok v) :
    TraceSound file tags env (.inl p) (.inl v) := by
  intro labels k m he
  refine (args file (start labels k m)).trans ((operands labels op [] k m he).silentTail ?_)
  refine .next ?_ (plainValue v)
  rw [← he] at eval
  unfold tagsOf at eval
  cases op <;> simp only [Core.PureEval.Plain] at plain <;>
    simp [requestAux, awaitsScheduling, eval]

/-- The pure Core derivation runs above arbitrary raw arena frames without
performing a memory step. The local call flag here is explicitly `false`. -/
theorem localTraceSound {env : Env} {x : PE ⊕ List PE} {y : Val ⊕ List Val}
    (h : Eval file tags env x y) : TraceSound file tags env x y := by
  induction h with
  | nil => intro labels op acc k m _; simpa [argState] using
      (Local.refl (file := file) (labels := labels) (wc := false) (s := ⟨.apply op acc,k,m⟩))
  | @cons env p ps v vs _ _ ihp ihps =>
    intro labels op acc k m htags
    refine (ihp labels _ m htags).trans ?_
    cases ps with
    | nil =>
      refine .head (.next (k' := k) (by simp [requestAux, awaitsScheduling]) (plainApply op (acc ++ [v]))) ?_
      simpa [argState] using ihps labels op (acc ++ [v]) k m htags
    | cons q qs =>
      refine .head (.next (k' := .arguments op (acc ++ [v]) qs env :: k)
        (by simp [requestAux, awaitsScheduling]) (plainPure q env)) ?_
      simpa [argState] using ihps labels op (acc ++ [v]) k m htags
  | val =>
    intro labels k m _
    exact .single (.next (by simp [requestAux, awaitsScheduling]) (plainValue _))
  | sym hs =>
    intro labels k m _
    exact .single (.next (by simp [requestAux, awaitsScheduling, hs]) (plainValue _))
  | ctor _ hp ih | op _ hp ih | convInt _ hp ih | catchInt _ hp ih | wrapInt _ hp ih | not _ hp ih =>
    exact primitiveSound file tags (by trivial) (by intros; simp [requestAux, awaitsScheduling]) ih hp
  | @ifTrue env ann p yes no v _ _ ihp ihy =>
    intro labels k m htags
    refine .head (.next (k' := .pureIf yes no env :: k) (by simp [requestAux, awaitsScheduling])
      (plainPure p env)) ((ihp labels _ m htags).trans ?_)
    exact .head (.next (k' := k) (by simp [requestAux, awaitsScheduling]) (plainPure yes env))
      (ihy labels k m htags)
  | @ifFalse env ann p yes no v _ _ ihp ihn =>
    intro labels k m htags
    refine .head (.next (k' := .pureIf yes no env :: k) (by simp [requestAux, awaitsScheduling])
      (plainPure p env)) ((ihp labels _ m htags).trans ?_)
    exact .head (.next (k' := k) (by simp [requestAux, awaitsScheduling]) (plainPure no env))
      (ihn labels k m htags)
  | @case_ env ann p bs x xs body v _ hsel _ ihp ihb =>
    intro labels k m htags
    refine .head (.next (k' := .pureCase bs env :: k) (by simp [requestAux, awaitsScheduling])
      (plainPure p env)) ((ihp labels _ m htags).trans ?_)
    exact .head (.next (k' := k) (by simp [requestAux, awaitsScheduling, hsel])
      (plainPure body (extendEnv xs env))) (ihb labels k m htags)
  | @call env ann name ps vs body env' v _ hbody _ iha ihb =>
    intro labels k m htags
    refine (args file (op := .call name) (ps := ps) (by simp [requestAux, awaitsScheduling])).trans ?_
    refine (iha labels (.call name) [] k m htags).trans ?_
    exact .head (.next (k' := k) (by simp [requestAux, awaitsScheduling, hbody]) (plainPure body env'))
      (ihb labels k m htags)

end Silmaril.Proofs.Compiler.Core.PureArena.Soundness
