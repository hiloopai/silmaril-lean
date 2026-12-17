module

public import Silmaril.SSA.CASViewRefinement.Examples.Defs
public import Silmaril.Proofs.SSA.CASViewRefinement.Boundary
import Silmaril.SSA.MixedSCBounds.Probe.Thms

/-! The strict mismatch example of Neel Krishnaswami, now with scheduled
exits, safety and erasure of both final histories. -/

public section
namespace SSA.CASViewRefinement.Proofs

open Nom RAV Examples
open Silmaril.SSA.MixedSCBounds (probe_ra_exits probe_ra_exit_step probe_ra_safe)
variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X] {l : A} {m n p : Mem A}
  {h : Hist A} {V W : RA.View A} {c d : Config A X} {x : X} {b : Val A ⊕ PUnit.{1}} {B : Finset A}

theorem finite_test (l : A) : Tree.FinSupp A (test l) := by
  let a : (thrSig A (Atomic.asig A)).Act := ⟨.inl (.inr .cas), (l, .num 5, .num 6)⟩
  refine ⟨supp (𝔸 := A) a.arg, fun π fix => ?_⟩
  have eq : π • a.arg = a.arg := smul_eq_of_fixes_supp fix
  unfold test
  erw [Tree.smul_node_mk, eq]
  congr 1
  funext b
  erw [Tree.smul_ret, smul_inv_smul]

theorem test_safe (e : m.val l = some ⟨h⟩) (seen : h.firstTs ≤ V.ts l) :
    ¬ RPoolFaults (Atomic.mach A) (start (test l) V) m :=
  probe_ra_safe (cas_safe (w := .num 5) (y := .num 6) e seen)

theorem test_exit (hs : CASOutcomes.Step l (.num 5) (.num 6) V m b W n) :
    RPoolExitsV (Atomic.mach A) (start (test l) V) m ∅ b W n :=
  probe_ra_exits hs

theorem test_step (hx : RPoolExitsV (Atomic.mach A) (start (test l) V) m B b W n) :
    CASOutcomes.Step l (.num 5) (.num 6) V m b W n :=
  (CASDiscard.binder_empty (probe_ra_exit_step hx)).2

-- With no private names on the left, even a matching nominal result
-- on the right must have exactly the same reply.
theorem reply_of_le (hl : Pool.OutLe (observed c m) (observed d n))
    (hx : RPoolExitsV (Atomic.mach A) c m ∅ x V p) :
    ∃ B W q, RPoolExitsV (Atomic.mach A) d n B x W q := by
  unfold observed outR at hl
  obtain ⟨_, _, eq, eq', sub⟩ := hl
  split at eq
  · cases eq
  split at eq'
  · cases eq'
  cases Option.some.inj eq
  cases Option.some.inj eq'
  obtain ⟨o, hr, he⟩ := sub ⟨some (Res.mk ∅ (x, p)), .inl ⟨_, _, _, hx.exits, rfl⟩, rfl⟩
  rcases hr with ⟨B, y, q, run, rfl⟩ | ⟨_, rfl⟩
  · simp only [Option.map_some, Over.eraseRun_mk] at he
    have same : y = x := congrArg Prod.fst (Res.eq_of_mk_eq_mk_empty (Option.some.inj he)).1
    subst y
    obtain ⟨W, run⟩ := run.exitsV
    exact ⟨B, W, q, run⟩
  · cases he

/-- Krishnaswami's two-message example gives strict inclusion on the physical
scheduler. The prefix returns through the new reply, while the direct test
can also return the old one. -/
theorem strict (e : m.val l = some ⟨CASDiscard.history l (.num 0) (.num 1)⟩) :
    let V := RA.View.pt l 1
    let c := start (discard l (.num 0) (.num 0) (test l)) V
    let d := start (test l) V
    Refines c m d m ∧ RPoolExitsV (Atomic.mach A) c m ∅ (.inl (.num 1)) (RA.View.pt l 2) m ∧
      ¬ Pool.OutLe (observed d m) (observed c m) := by
  have seen : (CASDiscard.history l (.num 0) (.num 1)).firstTs ≤ (RA.View.pt l 1).ts l := by
    rw [CASDiscard.history, Hist.firstTs_add _ _ (by simp), Hist.firstTs_one, RA.View.pt_ts_self]
  have only : MismatchOnly (CASDiscard.history l (.num 0) (.num 1)) ((RA.View.pt l 1).ts l)
      (.num 0) := by
    apply (mismatchOnly_iff (y := .num 0) e seen).mpr
    rintro ⟨_, _, hs⟩
    cases ((CASDiscard.prefix_iff e (by simp)).mp hs).1
  have fin := finite_test l
  refine ⟨discard_refines fin e seen only (test_safe e seen), ?_, ?_⟩
  · obtain ⟨_, st, next⟩ := CASDiscard.shared_reply (w := .num 5) (v := .num 6) e (by simp) (by simp)
    exact (discard_exits_iff fin).mpr ⟨_, _, _, st, test_exit next⟩
  · intro le
    obtain ⟨old, no⟩ := CASDiscard.separates (w := .num 5) (v := .num 6) e (by simp) (by simp)
    obtain ⟨B, W, q, run⟩ := reply_of_le le (test_exit old)
    obtain ⟨b, U, n, st, hx⟩ := (discard_exits_iff fin).mp run
    exact no ⟨b, U, n, W, q, st, test_step hx⟩

end SSA.CASViewRefinement.Proofs
