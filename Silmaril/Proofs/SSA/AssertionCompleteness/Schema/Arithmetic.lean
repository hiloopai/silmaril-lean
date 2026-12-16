module

public import Silmaril.Proofs.SSA.AssertionCompleteness.Schema.Recursion

/-! Compile mathlib's vector presentation of primitive recursive functions.
Arguments are programs, so composition just substitutes the programs for
the inner functions. This is a finite representability theorem. -/

public section
noncomputable section

namespace Silmaril.SSA.AssertionCompleteness.Schema.Proofs

open _root_.SSA Prog

private def Computes {n} (f : List.Vector ℕ n → ℕ) : Prop :=
  ∀ (X : S.Ty) (args : Fin n → Prog X V), ∃ p : Prog X V,
    ∀ w x v, (∀ i, Good w ((args i).run w x) (Depth w (v.get i))) →
      Good w (p.run w x) (Depth w (f v))

private theorem computes_rec {n} {f : List.Vector ℕ n → ℕ} {g : List.Vector ℕ (n+2) → ℕ}
    (hf : Computes f) (hg : Computes g) :
    Computes (fun v : List.Vector ℕ (n+1) =>
      v.head.rec (f v.tail) fun j y => g (j ::ᵥ y ::ᵥ v.tail)) := by
  intro X args
  let tail : Fin n → Prog X V := fun i => args i.succ
  let step : Fin (n+2) → Prog (State X) V :=
    Fin.cases index (Fin.cases acc (fun i => input.seq (tail i)))
  obtain ⟨a, ha⟩ := hf X tail
  obtain ⟨b, hb⟩ := hg (State X) step
  refine ⟨primLoop (args 0) a b, ?_⟩
  intro w x v hv
  let F : ℕ → ℕ := fun k => k.rec (f v.tail) fun j y => g (j ::ᵥ y ::ᵥ v.tail)
  have ht (i : Fin n) : Good w ((tail i).run w x) (Depth w (v.tail.get i)) := by
    rw [List.Vector.get_tail]
    exact hv i.succ
  refine primLoop_good (args 0) a b w x F v.head ?_ (ha w x v.tail ht) ?_
  · simpa only [List.Vector.get_zero] using hv 0
  · intro j k i y di dy
    apply hb w _ (j ::ᵥ F j ::ᵥ v.tail)
    intro u
    refine Fin.cases ?_ (fun t => Fin.cases ?_ (fun z => ?_) t) u
    · simp only [step, Fin.cases_zero, index, seq, snd, fst, pureVal, Tree.ret_bind]
      exact Good.ret di
    · simp only [step, Fin.cases_succ, Fin.cases_zero, acc, seq, snd, pureVal, Tree.ret_bind]
      exact Good.ret dy
    · simp only [step, Fin.cases_succ, input, seq, fst, pureVal, Tree.ret_bind,
        List.Vector.get_cons_succ]
      exact ht z

private theorem computes {n} {f : List.Vector ℕ n → ℕ} (hf : Nat.Primrec' f) : Computes f := by
  induction hf with
  | zero =>
    intro X _
    refine ⟨unit.seq zero, fun w _ _ _ => ?_⟩
    simpa only [seq, unit, pureVal, Tree.ret_bind] using zero_good w
  | succ =>
    intro X args
    refine ⟨(args 0).seq inc, fun w x v hv => ?_⟩
    have h := hv 0
    rw [List.Vector.get_zero] at h
    exact h.bind (inc_good w v.head)
  | get i => exact fun _ args => ⟨args i, fun _ _ _ hv => hv i⟩
  | comp g _ _ hf hg =>
    intro X args
    choose inner hi using fun i => hg i X args
    obtain ⟨p, hp⟩ := hf X inner
    refine ⟨p, fun w x v hv => hp w x (List.Vector.ofFn fun i => g i v) ?_⟩
    intro i
    rw [List.Vector.get_ofFn]
    exact hi i w x v hv
  | prec _ _ hf hg => exact computes_rec hf hg

theorem binary {f : ℕ → ℕ → ℕ} (hf : Primrec₂ f) :
    ∃ p : Prog VV V, ∀ w m n x y, Depth w m x → Depth w n y →
      Good w (p.run w (x, y)) (Depth w (f m n)) := by
  let args : Fin 2 → Prog VV V := Fin.cases fst (fun _ => snd)
  obtain ⟨p, hp⟩ := computes (Nat.Primrec'.prim_iff₂.mpr hf) VV args
  refine ⟨p, fun w m n x y hx hy => hp w (x, y) (m ::ᵥ n ::ᵥ List.Vector.nil) ?_⟩
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact Good.ret hx
  · rw [Subsingleton.elim j 0]
    exact Good.ret hy

end Silmaril.SSA.AssertionCompleteness.Schema.Proofs
