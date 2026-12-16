module

public import Silmaril.SSA.AssertionSigma.Iteration.Defs
public import Silmaril.SSA.Krishnaswami.Lab.Sound.Thms
import Silmaril.Proofs.SSA.AssertionSigma.Iteration

/-! # A λ_lab model and induction principle (*SSA v2*, `lab-sigma.md` §§4.4, 7) -/

@[expose] public section

namespace Silmaril.SSA.AssertionSigma

open OmegaCompletePartialOrder

universe u

theorem bind_cont_left {R X Y : Type u} [OmegaCompletePartialOrder R] (s : X → Transformer R Y) :
    ωScottContinuous (fun t => bind t s) :=
  Proofs.bind_left s

theorem bind_cont_right {R X Y : Type u} [OmegaCompletePartialOrder R] (t : Transformer R X) :
    ωScottContinuous (bind (Y := Y) t) :=
  Proofs.bind_right t

/-- The continuous continuation monad, with the pointwise order.
No assumption that the answer is a powerset or has complements. -/
def answerMonad (R : Type u) [OmegaCompletePartialOrder R] [OrderBot R] :
    SSA.ContMonad.{u} where
  T X := Transformer R X
  ret := ret
  bind := bind
  ret_bind _ _ := rfl
  bind_ret _ := rfl
  bind_assoc _ _ _ := rfl
  bot_bind _ := rfl
  bind_cont_left := bind_cont_left
  bind_cont_right := bind_cont_right

/-- Krishnaswami's indexed Elgot construction supplies all five iteration laws. -/
noncomputable def model (R : Type u) [OmegaCompletePartialOrder R] [OrderBot R] :=
  (answerMonad R).toIndexedElgotFreyd

variable {D R X Y : Type u} [OmegaCompletePartialOrder R] [OrderBot R]

/-- All unrefined label equations, including fix and pure uniformity,
are sound for primitives interpreted by continuous answer transformers. -/
theorem sound_lab {S : SSA.Sig} (I : SSA.Interp S (model R))
    {Γ : SSA.Ctx S} {L : S.LTy} {P : S.CTy} {a b : SSA.LTm S Γ L P}
    (e : SSA.LEqv a b) : I.interpL a = I.interpL b :=
  I.sound_lab e

/-- §7, with arbitrary environment and all exit continuations quantified. -/
theorem iter_le (b : D × X → Transformer R (Y ⊕ X)) (u : D × X → Transformer R Y)
    (h : ∀ d x, bind (b (d, x)) (Sum.elim ret fun z => u (d, z)) ≤ u (d, x)) :
    (answerMonad R).iter b ≤ u :=
  SSA.Dom.lfp_le ((answerMonad R).iterF_cont b).monotone (fun ⟨d, x⟩ => h d x)

/-- Evaluate a loop at one environment and one continuation. -/
noncomputable def loop (b : X → Transformer R (Y ⊕ X)) (k : Y → R) : X → R :=
  SSA.Dom.lfp (unfold b k)

/-- The operational reading as an answer fixed point agrees with λ_lab iteration. -/
theorem iter_eval (b : D × X → Transformer R (Y ⊕ X)) (d : D) (k : Y → R) :
    (fun x => (show Transformer R Y from (answerMonad R).iter b (d, x)) k) =
      loop (fun x => b (d, x)) k :=
  SSA.Dom.lfp_fusion ((answerMonad R).iterF_cont b) (Proofs.unfold_cont _ k)
    (Proofs.eval_cont d k) rfl (Proofs.unfold_eval b d k)

theorem loop_fix (b : X → Transformer R (Y ⊕ X)) (k : Y → R) :
    unfold b k (loop b k) = loop b k :=
  SSA.Dom.lfp_fix (Proofs.unfold_cont b k)

theorem loop_le (b : X → Transformer R (Y ⊕ X)) (k : Y → R) (u : X → R)
    (h : unfold b k u ≤ u) : loop b k ≤ u :=
  SSA.Dom.lfp_le (Proofs.unfold_cont b k).monotone h

/-- The least fixed point is the join of finite unfoldings from bottom. -/
theorem loop_approx (b : X → Transformer R (Y ⊕ X)) (k : Y → R) :
    ∃ c : Chain (X → R), c 0 = ⊥ ∧ (∀ n, c (n + 1) = unfold b k (c n)) ∧ loop b k = ωSup c :=
  ⟨_, rfl, SSA.Dom.iterChain_succ _ _, SSA.Dom.lfp_eq _ (Proofs.unfold_cont b k).monotone⟩

/-- A self-loop has the least answer even though every invariant is preserved. -/
theorem spin (k : Y → R) : loop (fun x : X => ret (Sum.inr x)) k = ⊥ :=
  le_antisymm (loop_le _ _ _ (fun _ => le_rfl)) bot_le

end Silmaril.SSA.AssertionSigma
