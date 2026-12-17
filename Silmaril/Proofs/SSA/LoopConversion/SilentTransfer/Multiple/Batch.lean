module

public import Silmaril.Proofs.SSA.LoopConversion.SilentTransfer.Multiple.Hold

/-! Iterate a one-sided square in Neel Krishnaswami's order on runs. -/

@[expose] public section
namespace SSA.LoopConversion.SilentTransfer.Proofs.Multiple

open Nom SepAlg Machine Pool Designated.SC.Std Sys.MarkRank
open scoped ProdAlg
noncomputable section

variable {A X Y Z : Type} [DecidableEq A] [Infinite A]
  [Nominal A X] [Nominal A Y] [Nominal A Z]

variable {s : Finset A} {P : Post A X} {Q : Post A Z}
  (c : Arrow s P (branch Y P)) (d : Arrow s Q (branch Y Q)) (a : Arrow s P Q)

def batches (n : ℕ) : Arrow s P (branch Y P) :=
  ⟨Tree.rounds c.run n, funSupports_rounds c.sup n,
    fun _ _ _ sub hx m => safeD_roundsRev c.sup c.safe n sub hx m⟩

def thenRound (r : Arrow s P (branch Y Q)) : Arrow s (branch Y P) (branch Y Q) where
  run := Sum.elim (fun y => Tree.ret (Sum.inl y)) r.run
  sup := fun π fix z => by
    cases z with
    | inl y => exact Tree.smul_ret π _
    | inr x => exact r.sup π fix x
  safe := by
    rintro D (y|x) p sub hx m
    · exact safeD_retRev (supports_ret_inl.mpr (supports_ret_inl.mp hx)) trivial
    exact r.safe D x p sub (supports_ret_inr.mp hx) m

def resume (f : Arrow s P (anyPost A Y)) : Arrow s (branch Y P) (anyPost A Y) where
  run := Sum.elim Tree.ret f.run
  sup := fun π fix z => by
    cases z with
    | inl y => exact Tree.smul_ret π _
    | inr x => exact f.sup π fix x
  safe := by
    rintro D (y|x) p sub hx m
    · exact safeD_retRev (supports_ret_inl.mp hx) trivial
    exact f.safe D x p sub (supports_ret_inr.mp hx) m

theorem batch_go (n : ℕ) : (batches c n).seq (resume c.loop) = c.loop :=
  Arrow.ext (funext (Tree.rounds_go c.run n))

theorem shift : a.edge.seq (resume d.loop) = resume (a.seq d.loop) := by
  apply Arrow.ext
  funext z
  cases z <;> simp only [resume, Arrow.seq, Arrow.edge, hat, Sum.elim_inl, Sum.elim_inr,
    Tree.ret_bind, Tree.bind_assoc]

theorem batches_le (sq : Arrow.Below (c.seq a.edge) (a.seq d)) (n : ℕ) :
    Arrow.Below ((batches c n).seq a.edge) (a.seq (batches d n)) := by
  induction n with
  | zero =>
    have eq : (batches c 0).seq a.edge = a.seq (batches d 0) :=
      Arrow.ext (funext fun x => Tree.ret_bind _ _)
    rw [eq]
    exact fun _ _ _ sub hx m => LeR.refl ((a.seq (batches d 0)).valid sub hx m)
  | succ n ih =>
    have cmp : Arrow.Below (thenRound ((batches c n).seq a.edge)) (thenRound (a.seq (batches d n))) := by
      rintro D (y|x) p sub hx m
      · exact LeR.refl ((thenRound (a.seq (batches d n))).valid sub hx m)
      exact ih D x p sub (supports_ret_inr.mp hx) m
    have prev := cmp.pre c
    have endR := sq.post (thenRound (batches d n))
    have l : (batches c (n+1)).seq a.edge = c.seq (thenRound ((batches c n).seq a.edge)) := by
      apply Arrow.ext
      funext x
      dsimp only [batches, Arrow.seq, thenRound]
      rw [Tree.rounds_succ, Tree.bind_assoc]
      congr 1
      funext z
      cases z with
      | inl _ => exact Tree.ret_bind _ _
      | inr _ => rfl
    have r : a.edge.seq (thenRound (batches d n)) = thenRound (a.seq (batches d n)) := by
      apply Arrow.ext
      funext z
      cases z <;> simp only [thenRound, Arrow.seq, Arrow.edge, hat, Sum.elim_inl, Sum.elim_inr,
        Tree.ret_bind, Tree.bind_assoc]
    rw [Arrow.assoc, r, Arrow.assoc] at endR
    rw [l]
    exact prev.trans endR

end
end SSA.LoopConversion.SilentTransfer.Proofs.Multiple
