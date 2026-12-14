module

public import Silmaril.Proofs.Calculi.Forth.ForspBridge.Words
public import Silmaril.Calculi.Forth.Denotation.Defs

/-! # Uniformity after grouping and observing exits -/

public section
namespace Silmaril.Calculi.Forth.ForspBridge.Proofs
open Embedding (Target cells unpack_cells fault)
open Elgot

variable {A N P W : Type} {T : Target A N P}

theorem decoded {r : Effects.Reply A W} {o} (ho : Represents T r o) : decode o = some r := by
  cases ho with
  | ok s => simp [decode, store, unpack_cells]
  | error e s =>
    rcases s with ⟨xs, w⟩
    cases e <;> simp [decode, store, fault, readFault, unpack_cells]
    cases xs <;> simp [cells, Embedding.unpack]
    rw [← cells, unpack_cells]; rfl
  | unbound n s => simp [decode, store, readFault, unpack_cells]
  | branch y n w => rfl

universe v
variable [DecidableEq N] {m : Type → Type v}
variable [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]
variable (T : Target A N P) (h : Effects.HandlerM m A P W)

theorem correspondence {B : Type} (k : Exit A N P W → m B) (l : Effects.Reply A W → m B)
    (agree : ∀ r o, Represents T r o → k o = l r) (c : Effects.Config A N P W) :
    (ForspElgot.denoteConfig rules (forward T h) (config T c) >>= k) =
      (Denotation.denote (source T) h c >>= l) := by
  let g := Effects.stepM (source T) h
  have square : (mapReturn g l >=> liftPure (Sum.map id (config T))) =
      (liftPure (config T) >=> mapReturn (group T h) k) := by
    funext x
    simp only [Bind.kleisliRight, liftPure, Function.comp_apply, pure_bind, mapReturn]
    rw [observeGroup T h _ (fun r => l r >>= pure ∘ Sum.inl)
      (fun r o hr => by rw [agree r o hr]), bind_assoc]
    congr 1
    funext z
    cases z <;> simp [bind_assoc]
    exact map_eq_pure_bind _ _
  have eq := LawfulElgotMonad.uniformity (mapReturn g l) (mapReturn (group T h) k)
    (config T) square
  rw [← LawfulElgotMonad.naturality, ← LawfulElgotMonad.naturality] at eq
  unfold group part at eq
  rw [iter_partition_target] at eq
  simpa only [liftPure, Function.comp_apply, Bind.kleisliRight, pure_bind,
    Denotation.denote, ForspElgot.denoteConfig] using (congrFun eq c).symm

end Silmaril.Calculi.Forth.ForspBridge.Proofs
