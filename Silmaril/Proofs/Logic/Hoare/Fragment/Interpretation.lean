module

public import Silmaril.Logic.Hoare.Fragment.Interpretation

@[expose] public section

namespace Silmaril.Logic.Hoare.Fragment

open Typed

namespace Proofs

open Algebra
variable {P : Program} [Algebra P] (M : Interpretation P) [Compositional M]
  {i j k : P.Input} {o : P.Output}

theorem eval_assoc (a : P.Code i (out j)) (b : P.Code j (out k)) (c : P.Code k o) :
    M.eval (seq (seq a b) c) = M.eval (seq a (seq b c)) := by
  have e : M.eval (seq b c) = (fun y => (M.eval b y).andThen (M.eval c)) :=
    funext (Compositional.seq b c)
  funext x
  rw [Compositional.seq, Compositional.seq, Compositional.seq, e, Behavior.andThen_assoc]

variable {p : Set (M.Entry i)} {q : M.Post i (out j)} {r : Set (M.Entry j)}
  {s : M.Post j o} {t : M.Post i o} {a : P.Code i (out j)} {b : P.Code j o}

theorem partial_seq (ha : PartialCorrectness M.logic p a q) (hb : PartialCorrectness M.logic r b s)
    (h : M.Compatible q r s t) : PartialCorrectness M.logic p (seq a b) t := by
  intro x hx
  change (M.eval (seq a b) x).all False True (fun z => z ∈ t x)
  rw [Compositional.seq, Behavior.all_andThen]
  refine Behavior.all_mono _ _ _ ?_ (ha x hx)
  rintro (y | e) hy
  · exact Behavior.all_mono _ _ _ (fun _ hz => h.finish hy hz) (hb y (h.enter hy))
  · exact h.escape hy

theorem must_seq (ha : PartialCorrectness M.logic p a q) (ma : M.logic.must p a)
    (mb : M.logic.must r b) (h : M.Compatible q r s t) : M.logic.must p (seq a b) := by
  intro x hx
  change (M.eval (seq a b) x).all True False (fun _ => True)
  rw [Compositional.seq, Behavior.all_andThen]
  intro z hz
  rcases z with _ | ((y | e) | _)
  · exact ma x hx _ hz
  · exact mb y (h.enter (ha x hx _ hz))
  · trivial
  · trivial

theorem must_seq_iff (a : P.Code i (out j)) (b : P.Code j o) (p : Set (M.Entry i)) :
    M.logic.must p (seq a b) ↔ M.logic.must p a ∧
      ∀ x ∈ p, ∀ y, some (.returned (.inl y)) ∈ (M.eval a x).val.run → (M.eval b y).progress := by
  have e (x : M.Entry i) := Behavior.all_andThen (M.eval a x) (M.eval b) True False (fun _ => True)
  constructor
  · intro h
    have hx (x) (hxp : x ∈ p) :=
      (e x).1 (show ((M.eval a x).andThen (M.eval b)).progress from
        Compositional.seq a b x ▸ h x hxp)
    refine ⟨fun x hxp => Behavior.all_mono _ _ _ (fun _ _ => trivial) (hx x hxp), ?_⟩
    exact fun x hxp y hy => hx x hxp _ hy
  · rintro ⟨ha, hb⟩ x hx
    change (M.eval (seq a b) x).progress
    rw [Compositional.seq]
    apply (e x).2
    rintro (_ | ((y | _) | _)) hz
    · exact ha x hx _ hz
    · exact hb x hx y hz
    · trivial
    · trivial

theorem wlp_seq (a : P.Code i (out j)) (b : P.Code j o) (Q : M.Post i o) :
    wlp M.logic (seq a b) Q = wlp M.logic a (M.before b False True Q) := by
  apply Set.ext
  intro x
  change (M.eval (seq a b) x).all False True (fun z => z ∈ Q x) ↔ _
  rw [Compositional.seq, Behavior.all_andThen]
  rfl

theorem wp_seq (a : P.Code i (out j)) (b : P.Code j o) (Q : M.Post i o) :
    wp M.logic (seq a b) Q = wp M.logic a (M.before b False False Q) := by
  apply Set.ext
  intro x
  change (M.eval (seq a b) x).liberal _ ∧ (M.eval (seq a b) x).progress ↔
    (M.eval a x).liberal _ ∧ (M.eval a x).progress
  rw [← Behavior.total_iff, ← Behavior.total_iff, Compositional.seq, Behavior.total, Behavior.all_andThen]
  rfl

end Proofs
end Silmaril.Logic.Hoare.Fragment
