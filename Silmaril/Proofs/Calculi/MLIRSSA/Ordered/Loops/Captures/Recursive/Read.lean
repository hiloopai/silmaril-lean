module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive.Indexed.Read

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive.Indexed.Proofs

open Silmaril.MLIR
open Institution (Term Assignment Profile)

variable {O : Pure.OpSignature} {Γ Δ R : Ctx} {k : Kind} {rs : List Shape} {n : Nat} {s : Ty}

theorem decode_quote (c : Block O Γ k) : decode (quote c) = c := by
  induction c with
  | done _ => rfl
  | letOp op xs d ih => exact congrArg (Block.letOp op xs) ih
  | letIf t a b d ha hb hd =>
    change Block.letIf t (decode (quote a)) (decode (quote b)) (decode (quote d)) = _
    rw [ha, hb, hd]
  | letWhile a t b d ha ht hb hd =>
    change Block.letWhile (decode (quote a)) (decode (quote t)) (decode (quote b)) (decode (quote d)) = _
    rw [ha, ht, hb, hd]

private theorem constant {A : Type} (f : Fin 1 → A) : f = fun _ => f 0 :=
  funext fun i => congrArg f (Subsingleton.elim i 0)

private theorem block_eq (v : View O Γ (.computation k)) : quote v.block = v.write := by
  cases v; rfl

private def Inverts {Θ : Fin n → Ty} (t : Term (signature O) Θ s) : Prop :=
  ∀ {I} (env : Assignment (View O I) Θ), (read t env).write = t.subst (fun i => (env i).write)

private theorem onInput (t : Term (signature O) (single (.input Γ)) s) (ih : Inverts t) :
    (read t (fun _ => .input)).write = t := by
  have eq := ih (fun _ => .input)
  change _ = t.subst (fun _ => Term.var (S := signature O) (Γ := single (.input Γ)) 0) at eq
  have id : (fun _ : Fin 1 => Term.var (S := signature O) (Γ := single (.input Γ)) 0) = fun i => .var i :=
    by funext i; rw [Subsingleton.elim i 0]
  erw [id, Term.subst_id] at eq
  exact eq

private theorem child (t : Body O (Γ, k)) (ih : Inverts t) : quote (decode t) = t :=
  (block_eq _).trans (onInput t ih)

/-- In a single-packet context the operand of a computational node
has to be the input variable. Every region yields one computation. -/
private theorem assemble (op : Symbol O (profile (.input Γ) (.computation k) rs))
    (xs : Fin 1 → View O Δ (.input Γ)) (bs : (r : Fin rs.length) → Fin 1 → Body O (rs.get r))
    (i : Fin 1) (c : Block O Γ k) (ys : Children O rs)
    (hc : quote c = node op ys) (ok : ∀ r, ys r = bs r 0) :
    ((xs 0).bind c).write = Term.app (S := signature O) op (fun j => (xs j).write) bs i := by
  rw [Subsingleton.elim i 0, constant xs]
  generalize xs 0 = v
  cases v
  refine hc.trans (congrArg (fun bodies =>
    Term.app (S := signature O) op (fun _ => Term.var (S := signature O) (Γ := single (.input Γ)) 0) bodies 0) ?_)
  exact funext fun r => funext fun j => (ok r).trans (congrArg (bs r) (Subsingleton.elim 0 j))

private theorem readOp_eq {a : Institution.OpArity true} {p : Profile a Ty} (o : Symbol O p)
    (xs : Assignment (View O Δ) p.operand)
    (bs : (r : a.Region) → Institution.Block (signature O) (p.param r) (p.yield r))
    (ih : ∀ r j, Inverts (bs r j)) (i : Fin a.results) :
    (readOp o xs (fun r _ ys j => read (bs r j) ys) i).write =
      Term.app (S := signature O) o (fun j => (xs j).write) bs i := by
  cases o with
  | finish k t =>
    exact assemble _ xs bs i (.done t) .nil rfl (fun r => r.elim0)
  | call op args k =>
    refine assemble _ xs bs i (.letOp op args (decode (bs 0 0))) _ rfl ?_
    exact Fin.cases (child _ (ih 0 0)) (fun r => r.elim0)
  | branch t J k =>
    refine assemble _ xs bs i (.letIf t (decode (bs 0 0)) (decode (bs 1 0)) (decode (bs 2 0))) _ rfl ?_
    exact Fin.cases (child _ (ih 0 0)) (Fin.cases (child _ (ih 1 0)) (Fin.cases (child _ (ih 2 0)) (fun r => r.elim0)))
  | loop Γ S C P k =>
    refine assemble _ xs bs i (.letWhile (decode (bs 0 0)) (decode (bs 1 0))
      (decode (bs 2 0)) (decode (bs 3 0))) _ rfl ?_
    exact Fin.cases (child _ (ih 0 0)) (Fin.cases (child _ (ih 1 0))
      (Fin.cases (child _ (ih 2 0)) (Fin.cases (child _ (ih 3 0)) (fun r => r.elim0))))
  | observe R =>
    change Fin 1 at i
    change Fin 1 → View O Δ (.computation (.yield R)) at xs
    rw [Subsingleton.elim i 0, constant xs]
    generalize xs 0 = v
    cases v with
    | computation c =>
      refine congrArg (fun regions => Term.app (S := signature O) (Symbol.observe R)
        (fun _ => quote c) regions 0) ?_
      exact funext fun r => r.elim0

private theorem read_eq {Θ : Fin n → (signature O).Ty} {s : (signature O).Ty} (t : Term (signature O) Θ s) : Inverts t := by
  induction t with
  | var _ => intro I x; rfl
  | app op args bs i ha hb =>
    intro I x
    erw [read, readOp_eq op _ bs hb, Term.subst]
    exact congrArg (fun ws => Term.app op ws bs i) (funext fun j => ha j x)

theorem quote_decode (b : Body O (Γ, k)) : quote (decode b) = b :=
  child b (read_eq b)

theorem observe_decode (b : Observed O Γ R) : observe (decodeObserved b) = b := by
  refine Eq.trans ?_ (onInput b (read_eq b))
  unfold decodeObserved
  cases read b (fun _ => .input); rfl

end Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive.Indexed.Proofs
