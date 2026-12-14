module

public import Silmaril.Calculi.Forth.ForspBridge.Defs
public import Silmaril.Calculi.Forth.Denotation.Defs
public import Silmaril.Calculi.ForspElgot.ITree.Thms
import Silmaril.Proofs.Calculi.Forth.ForspBridge.Iteration

/-! # Forth in Forsp for arbitrary complete Elgot handlers -/

@[expose] public section
namespace Silmaril.Calculi.Forth.ForspBridge
open Embedding (Target)
open Elgot

universe v
variable {A N P W : Type} {T : Target A N P}

theorem Represents.decode_eq {r : Effects.Reply A W} {o} (ho : Represents T r o) :
    decode o = some r :=
  Proofs.decoded ho

theorem Represents.unique {r s : Effects.Reply A W} {o}
    (hr : Represents T r o) (hs : Represents T s o) : r = s :=
  Option.some.inj (hr.decode_eq.symm.trans hs.decode_eq)

variable [DecidableEq N] {m : Type → Type v}
variable [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]
variable (T : Target A N P) (h : Effects.HandlerM m A P W) (c : Effects.Config A N P W)

/-- Any two effectful observations that agree at related exits give
equal computations, also for recursive dictionaries and saved frames. -/
theorem denote_bind {B : Type} (k : Exit A N P W → m B) (l : Effects.Reply A W → m B)
    (agree : ∀ r o, Represents T r o → k o = l r) :
    (ForspElgot.denoteConfig rules (forward T h) (config T c) >>= k) =
      (Denotation.denote (source T) h c >>= l) :=
  Proofs.correspondence T h k l agree c

/-- Reading the host result never introduces a decoding failure. -/
theorem denote_decode :
    decode <$> ForspElgot.denoteConfig rules (forward T h) (config T c) =
      some <$> Denotation.denote (source T) h c := by
  rw [map_eq_pure_bind, map_eq_pure_bind]
  exact denote_bind T h c _ _ (fun _ _ hr => congrArg pure hr.decode_eq)

/-- Hide administrative events, forward user requests and read the exit.
The optional result distinguishes malformed host exits from silent divergence. -/
noncomputable def hide (t : ForspITree.Tree (Embedding.Symbol N) A (Embedding.Op P) W) :
    ITree.Tree (Denotation.Event A P W) (Option (Effects.Reply A W)) :=
  decode <$> ITree.Interpret.fold (ForspElgot.eventHandler (forward T Denotation.request)) t

/-- Equality of whole open weak trees. No primitive handler has been chosen. -/
theorem hide_tree :
    hide T (ForspITree.denote rules (config T c)) = some <$> Denotation.tree (source T) c := by
  rw [hide, ForspElgot.fold_denote, Denotation.tree]
  exact denote_decode T Denotation.request c

end Silmaril.Calculi.Forth.ForspBridge
