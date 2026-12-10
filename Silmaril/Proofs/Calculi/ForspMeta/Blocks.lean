module

public import Silmaril.Calculi.ForspMeta.Program
public import Silmaril.Calculi.Forsp.Thms

/-!
# Certificates for straight-line words and branches

The finite walk stops *before* any recursive call. Its sole purpose is to
factor proofs about the expanded Forsp objects.
-/

@[expose] public section
namespace Silmaril.Calculi.ForspMeta.Proofs
open Forsp

variable {S D P W : Type}

inductive Exit (S D P W : Type) where
  | ret (xs : List (Val S D P W))
  | call (xs : List (Val S D P W))

def walk [DecidableEq S] (g : Rules S W) (h : ListHandler S D P W) :
    Block → List (Val S D P W) → Option (Exit S D P W)
  | .ret, xs => some (.ret xs)
  | .call, xs => some (.call xs)
  | .word w b, xs => (operate g h w xs).bind (walk g h b)
  | .branch y n, xs => match xs with
    | .data (.bit b) :: xs => if b then walk g h y xs else walk g h n xs
    | _ => none

variable [DecidableEq S] (g : Rules S W) (h : ListHandler S D P W)

def Finishes (body : Val S D P W) (xs ys : List (Val S D P W)) (limit : Nat) : Prop :=
  ∃ i st, i ≤ limit ∧
    Runs rules (graph (handler g h)) i (.start body bindings xs ()) (.done st) ∧ st.stack = ys

def Follows (x : Exit S D P W) (ys : List (Val S D P W)) (limit : Nat) : Prop :=
  match x with
  | .ret xs => xs = ys
  | .call xs => ∃ body tail, xs = .closure body bindings :: tail ∧
      Finishes g h body tail ys limit

variable {g h} {xs ys zs : List (Val S D P W)} {body : Val S D P W} {m n : Nat}

theorem Finishes.mono (f : Finishes g h body xs ys m) (hm : m ≤ n) :
    Finishes g h body xs ys n :=
  let ⟨i, st, hi, r, hs⟩ := f
  ⟨i, st, Nat.le_trans hi hm, r, hs⟩

theorem Finishes.prepend {pre : Val S D P W}
    (p : Runs rules (graph (handler g h)) n (.start pre bindings zs ())
      (.more (.start body bindings xs ())))
    (f : Finishes g h body xs ys m) : Finishes g h pre zs ys (n + m) :=
  let ⟨i, st, hi, r, hs⟩ := f
  ⟨n + i, st, Nat.add_le_add_left hi n, p.append r, hs⟩

private theorem callFinishes (f : Finishes g h body xs ys m) :
    Finishes g h call (.closure body bindings :: xs) ys (6 + m) := by
  let v : Val S D P W := .closure body bindings
  let e := (.fn, v) :: bindings
  have enter : Runs rules (graph (handler g h)) 5 (.start call bindings (v :: xs) ())
      (.more ((Config.start body bindings xs ()).save [(.nil, e)])) :=
    run_more_iff.mpr rfl
  obtain ⟨i, st, hi, r, hs⟩ := f
  exact ⟨_, _, by omega, (enter.append (r.returnTo .nil e [])).append (.done .done), hs⟩

omit [DecidableEq S] in
private theorem lookupWord (w : Word) :
    lookup (.op (.word w)) bindings = some (.prim (.word w) : Val S D P W) := by
  cases w <;> rfl

private theorem wordPrefix {w : Word} (hw : operate g h w xs = some ys) :
    Runs rules (graph (handler g h)) 2
      (.start (.pair (.sym (.op (.word w))) body) bindings xs ())
      (.more (.start body bindings ys ())) := by
  apply Runs.step (Step.resolve (by simp [rules]) (lookupWord w))
  apply Step.single
  apply Step.next
  simp [graph, handler, hw]

omit [DecidableEq S] in
private theorem spine (b : Block) : (b.object : Val S D P W).isSpine = true := by
  cases b <;> rfl

private theorem branchPrefix (y n : Block) (b : Bool) :
    Runs rules (graph (handler g h)) 4
      (.start (Block.branch y n).object bindings (.data (.bit b) :: xs) ())
      (.more (.start call bindings (.closure (if b then y.object else n.object) bindings :: xs)
        ())) := by
  apply Runs.step (Step.thunk (spine y))
  apply Runs.step (Step.thunk (spine n))
  apply run_more_iff.mpr
  cases b <;> rfl

theorem executes {b : Block} {x : Exit S D P W}
    (hw : walk g h b xs = some x) (hf : Follows g h x ys m) :
    Finishes g h b.object xs ys (b.cost + m) := by
  induction b generalizing xs with
  | ret =>
    cases Option.some.inj hw
    exact ⟨1, _, Nat.le_add_right .., .done .done, hf⟩
  | call =>
    cases Option.some.inj hw
    obtain ⟨body, tail, rfl, f⟩ := hf
    exact callFinishes f
  | word w b ih =>
    obtain ⟨zs, hop, hb⟩ := Option.bind_eq_some_iff.mp hw
    exact (Finishes.prepend (wordPrefix hop) (ih hb)).mono (by simp [Block.cost, Nat.add_assoc])
  | branch y n iy ineg =>
    simp only [walk] at hw
    split at hw
    · rename_i b tail
      have f : Finishes g h (if b then y.object else n.object) tail ys
          (max y.cost n.cost + m) := by
        cases b
        · exact (ineg hw).mono (by omega)
        · exact (iy hw).mono (by omega)
      exact (Finishes.prepend (branchPrefix y n b) (callFinishes f)).mono (by
        simp only [Block.cost]; omega)
    · contradiction

end Silmaril.Calculi.ForspMeta.Proofs
