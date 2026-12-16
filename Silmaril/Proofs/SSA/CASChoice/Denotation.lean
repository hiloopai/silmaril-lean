module

public import Silmaril.SSA.CASChoice.Denotation.Defs

public section
namespace SSA.CASChoice.Proofs

open Nom RAV CASWinners Designated.Ref
open scoped ProdAlg
variable {A X : Type} [DecidableEq A] [Infinite A]

private noncomputable abbrev Stage (A : Type) [DecidableEq A] [Infinite A] := Designated.RAV.Atomic.iThr A

private theorem action (k : Atomic.sig.EOp) (a : (Atomic.asig A).Arg k)
    (c : (Atomic.asig A).Ret k → (Stage A).Tr X) (d : (Atomic.asig A).Ret k → Flip.Program A X)
    (hs : ∀ x, Tree.forget (c x) = embed (d x)) :
    Tree.forget (Tree.bind (Tree.thrF ((Designated.RAV.Atomic.interp A _).act k a)) c) =
      embed (Tree.node ⟨.inl k, a⟩ d) := by
  have eq := Designated.RAV.Atomic.act_bind (T := Stage A) k a c
  refine (congrArg Tree.forget eq).trans ?_
  refine (Tree.forget_node _ _ _).trans ?_
  refine Eq.trans ?_ (Tree.relabel₀_act (incl A) ghostIncl_retBij k a d).symm
  exact congrArg (Tree.node _) (funext hs)

theorem actionEq (P : Pure A) (k : Atomic.sig.EOp) {a b : (Atomic.asig A).Arg k}
    {c : (Atomic.asig A).Ret k → P.threads.Tr X} {d : (Atomic.asig A).Ret k → Flip.Program A X}
    (arg : a = b) (hs : ∀ x, Tree.forget (c x) = embed (d x)) :
    Tree.forget (Tree.bind (Tree.thrF (P.interp.act k a)) c) =
      embed (Tree.node ⟨.inl k, b⟩ d) := by
  subst a
  exact action k b c d hs

theorem result (x : X) :
    Tree.forget (Tree.ret x : (Designated.RAV.Atomic.iThr A).Tr X) = embed (A := A) (Tree.ret x) :=
  (Tree.forget_ret x).trans (Tree.relabel₀_ret (incl A) ghostIncl_retBij x).symm

theorem primitive_den (P : Pure A) :
    Tree.forget ((primitive P).den .unit) = embed (toss (A := A) id) := by
  simp only [primitive, CTm.den, Tm.lg, Tm.ren, Interpretation.val]
  apply action (A := A) (.inl .flip) PUnit.unit
  intro b
  exact result (A := A) b

theorem pick_den : Tree.forget ((pick (A := A)).den .unit) = embed (toss toNum) := by
  simp only [pick, standardNum, CTm.den, Tm.lg, Tm.ren, Interpretation.val]
  apply action (A := A) (.inl .flip) PUnit.unit
  rintro (_ | _) <;> exact result (A := A) _

private theorem thread (k : ThrKind) (v : ThrKind.ArgF A (Stage A).Fml k)
    (c : ThrKind.Ret A k → (Stage A).Tr X) (d : ThrKind.Ret A k → Flip.Program A X)
    (hs : ∀ x, Tree.forget (c x) = embed (d x)) :
    Tree.forget (Tree.bind (Tree.thrOp k v) c) =
      embed (Tree.node ⟨.inr k, ThrKind.forgetArg A _ k v⟩ d) := by
  refine (Tree.forget_thrOp_bind k v c).trans ?_
  refine (Tree.thrOp₀_bind ..).trans ?_
  refine Eq.trans ?_ (Tree.relabel₀_thr (incl A) ghostIncl_retBij k _ d).symm
  exact congrArg (Tree.node _) (funext hs)

private theorem joinEq {a b : A}
    {c : PUnit → (Stage A).Tr X} {d : PUnit → Flip.Program A X}
    (arg : a = b) (hs : ∀ x, Tree.forget (c x) = embed (d x)) :
    Tree.forget (Tree.bind (Tree.thrOp .join a) c) = embed (Tree.node ⟨.inr .join, b⟩ d) := by
  subst a
  exact thread .join b c d hs

private theorem stopped :
    Tree.forget (Tree.stopT : (Stage A).Tr X) =
      embed (Tree.node ⟨.inr .stop, PUnit.unit⟩ PEmpty.elim : Flip.Program A X) :=
  thread .stop .unit _ _ fun e => e.elim

private theorem args (P : Pure A) (num : Literal P)
    (hn : ∀ Γ (γ : P.interp.env Γ) n, P.interp.val (num n) γ = Val.num n)
    {Γ : Ctx P.sig} (γ : P.interp.env Γ) (v : Var Γ (.base .loc)) (n : ℕ) :
    P.interp.val (.pair (.var v) (.pair (num 0) (num n))) γ =
      (P.interp.var v γ, Val.num 0, Val.num n) := by
  simp only [Interpretation.val, hn]

private theorem contend_den (P : Pure A) {τ : P.sig.Ty} (num : Literal P)
    (ret : Tm P.sig .pure (Locals P) τ) (out : Val A → P.interp.ty τ)
    (hn : ∀ Γ (γ : P.interp.env Γ) n, P.interp.val (num n) γ = Val.num n)
    (hr : ∀ γ, P.interp.val ret γ = out γ.1.2) :
    Tree.forget ((contend P num ret).den .unit) = embed (Flip.program out) := by
  simp only [contend, CTm.den, Tree.bind_assoc, Tree.ret_bind]
  refine actionEq P (.inr .allocAt) ?_ ?_
  · exact (P.interp.val_lg _ _).trans (hn ..)
  intro l
  refine thread (A := A) .fork _ _ _ ?_
  rintro (a | _)
  · refine thread (A := A) .fork _ _ _ ?_
    rintro (b | _)
    · refine joinEq (A := A) ?_ ?_
      · simp only [Tm.lg, Tm.ren, Interpretation.val]; rfl
      intro _
      refine joinEq (A := A) ?_ ?_
      · simp only [Tm.lg, Tm.ren, Interpretation.val]; rfl
      intro _
      refine actionEq P (.inr .unshare) ?_ ?_
      · simp only [Tm.lg, Tm.ren, Interpretation.val]; rfl
      intro w
      refine actionEq P (.inl .free) ?_ ?_
      · simp only [Tm.lg, Tm.ren, Interpretation.val]; rfl
      intro _
      refine Eq.trans ?_ (result (A := A) (out w))
      apply congrArg (fun x => Tree.forget (Tree.ret x : (Stage A).Tr _))
      exact (P.interp.val_lg _ _).trans (hr _)
    · refine actionEq P (.inr .cas) ?_ ?_
      · exact (P.interp.val_lg _ _).trans (args P num hn _ _ _)
      intro _
      exact stopped
  · refine actionEq P (.inr .cas) ?_ ?_
    · exact (P.interp.val_lg _ _).trans (args P num hn _ _ _)
    intro _
    exact stopped

theorem number_den : Tree.forget ((number (A := A)).den .unit) = embed (Flip.program (A := A) id) := by
  apply contend_den (standard A) standardNum
  · intro Γ γ n; simp only [standardNum, Interpretation.val]; rfl
  · intro γ; simp only [Interpretation.val]; rfl

theorem tested_eval (Γ : Ctx (tested A).sig) (γ : (tested A).interp.env Γ) (n : ℕ) :
    (tested A).interp.val (testedNum (A := A) n) γ = Val.num n := by
  simp only [testedNum, Interpretation.val]; rfl

theorem flipCas_den : Tree.forget ((flipCas (A := A)).den .unit) = embed (Flip.program (A := A) isOne) := by
  apply contend_den (tested A) testedNum
  · exact tested_eval
  · intro γ; simp only [Interpretation.val]; rfl

end SSA.CASChoice.Proofs
