module

public import Silmaril.Logic.Hoare.Fragment.Interpretation
import Silmaril.Proofs.Logic.Hoare.Fragment.Interpretation

@[expose] public section

namespace Silmaril.Logic.Hoare.Fragment

open Typed

open Algebra
namespace Interpretation
variable {P : Program} [Algebra P] (M : Interpretation P) [Compositional M]
  {i j k : P.Input} {o : P.Output}

theorem eval_assoc (a : P.Code i (out j)) (b : P.Code j (out k)) (c : P.Code k o) :
    M.eval (seq (seq a b) c) = M.eval (seq a (seq b c)) :=
  Proofs.eval_assoc M a b c

/-- Choose the kernel of evaluation as the code equivalence. This is
explicit data, since two interpretations can observe different effects. -/
@[implicit_reducible] def lawful : Lawful P where
  equiv := ⟨fun a b => M.eval a = M.eval b, ⟨fun _ => rfl, Eq.symm, Eq.trans⟩⟩
  skip_seq a := funext fun x => by rw [Compositional.seq, Compositional.skip, Behavior.fallthrough]
  seq_skip a := funext fun x => by
    rw [Compositional.seq, funext (Compositional.skip (M := M)), Behavior.andThen_skip]
  assoc := M.eval_assoc
  seq_congr e f := funext fun x => by rw [Compositional.seq, Compositional.seq, e, f]

omit [Compositional M] in
theorem partial_iff_eval_eq {a b : P.Code i o} (e : M.eval a = M.eval b)
    (p : M.logic.Pre i) (q : M.logic.Post i o) :
    PartialCorrectness M.logic p a q ↔ PartialCorrectness M.logic p b q := by
  simp only [PartialCorrectness, Pointwise.logic, model, e]

omit [Compositional M] in
theorem must_iff_eval_eq {a b : P.Code i o} (e : M.eval a = M.eval b) (p : M.logic.Pre i) :
    M.logic.must p a ↔ M.logic.must p b := by
  simp only [Pointwise.logic, model, e]

theorem respects : @Respects P _ M.logic M.lawful :=
  letI := M.lawful
  ⟨fun e => M.partial_iff_eval_eq e _ _, fun e => M.must_iff_eval_eq e _⟩

instance : IdentityRules M.logic where
  idPost {i} p x := {z | x ∈ (show Set (M.Entry i) from p) ∧ z = .inl x}
  partial_skip p x hx := by
    change (M.eval (skip _) x).all False True _
    rw [Compositional.skip, Behavior.all_done]
    exact ⟨hx, rfl⟩
  must_skip _ x _ := by
    change (M.eval (skip _) x).all True False _
    rw [Compositional.skip, Behavior.all_done]
    trivial

variable {p : Set (M.Entry i)} {q : M.Post i (out j)} {r : Set (M.Entry j)}
  {s : M.Post j o} {t : M.Post i o} {a : P.Code i (out j)} {b : P.Code j o}

theorem partial_seq (ha : PartialCorrectness M.logic p a q) (hb : PartialCorrectness M.logic r b s)
    (h : M.Compatible q r s t) : PartialCorrectness M.logic p (seq a b) t :=
  Proofs.partial_seq M ha hb h

theorem must_seq (ha : PartialCorrectness M.logic p a q) (ma : M.logic.must p a)
    (mb : M.logic.must r b) (h : M.Compatible q r s t) : M.logic.must p (seq a b) :=
  Proofs.must_seq M ha ma mb h

instance : Rules M.logic where
  Compatible := M.Compatible
  partial_seq := M.partial_seq
  must_seq := M.must_seq

/-- Every post is available, so backwards propagation is exact. -/
theorem wlp_seq (a : P.Code i (out j)) (b : P.Code j o) (Q : M.Post i o) :
    wlp M.logic (seq a b) Q = wlp M.logic a (M.before b False True Q) :=
  Proofs.wlp_seq M a b Q

theorem wp_seq (a : P.Code i (out j)) (b : P.Code j o) (Q : M.Post i o) :
    wp M.logic (seq a b) Q = wp M.logic a (M.before b False False Q) :=
  Proofs.wp_seq M a b Q

theorem partial_seq_iff :
    PartialCorrectness M.logic p (seq a b) t ↔
      PartialCorrectness M.logic p a (M.before b False True t) := by
  rw [partial_iff_le_wlp, partial_iff_le_wlp, M.wlp_seq]

theorem total_seq_iff :
    TotalCorrectness M.logic p (seq a b) t ↔
      TotalCorrectness M.logic p a (M.before b False False t) := by
  rw [total_iff_le_wp, total_iff_le_wp, M.wp_seq]

/-- Must-progress is required from every reachable fallthrough, never
from inputs the sequel cannot receive. -/
theorem must_seq_iff (a : P.Code i (out j)) (b : P.Code j o) (p : Set (M.Entry i)) :
    M.logic.must p (seq a b) ↔ M.logic.must p a ∧
      ∀ x ∈ p, ∀ y, some (.returned (.inl y)) ∈ (M.eval a x).val.run → (M.eval b y).progress :=
  Proofs.must_seq_iff M a b p

theorem wlp_skip (Q : M.Post i (out i)) :
    wlp M.logic (skip i) Q = {x | Sum.inl x ∈ Q x} := by
  apply Set.ext; intro x
  change (M.eval (skip i) x).all False True _ ↔ _
  rw [Compositional.skip, Behavior.all_done]; rfl

theorem wp_skip (Q : M.Post i (out i)) :
    wp M.logic (skip i) Q = {x | Sum.inl x ∈ Q x} :=
  (Set.Subset.antisymm wp_le_wlp
    (wlp_le_wp_iff.mpr (IdentityRules.must_skip _))).trans (M.wlp_skip Q)

end Interpretation

end Silmaril.Logic.Hoare.Fragment
