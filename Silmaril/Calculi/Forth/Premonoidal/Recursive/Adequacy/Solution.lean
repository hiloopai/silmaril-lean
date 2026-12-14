module

public import Silmaril.Calculi.Forth.Premonoidal.Recursive.Adequacy.Thms
import Silmaril.Proofs.Calculi.Forth.Premonoidal.Recursive.Solution

/-! # The recursive solution realizes the open fold and extends the finite interpretation -/

public section
namespace Silmaril.Calculi.Forth.Premonoidal.Recursive
open CategoryTheory
open Typed Concrete
open scoped Elgot.Nondet

variable {A N P T W : Type} {S : Spec A P T} {sig : Signatures N T}
  {i j o s : Shape T} {xs ys ws : Code A N P}
  {m : Type → Type} [Monad m] [LawfulMonad m] [Elgot.Iterate m] [Elgot.LawfulElgotMonad m]
  (rules : Effects.Rules A N P) (b : Bodies S sig rules.dict)
  {raw : Effects.HandlerM m A P W} {h : Prefix S (StateT W m)}

/-- Closure agrees with structural interpretation at the solved name assignment. -/
theorem meaning_code (hm : Realizes raw h) (f : HasType S sig ws i o) :
    meaning rules b h f = (model rules.test h).code (names rules b h) f :=
  Proofs.meaning_code rules b hm f

/-- Simultaneous dictionary equations for the chosen solution.
These equations alone would not determine the meaning of a self-call. -/
theorem names_solution (hm : Realizes raw h) (n : N) (e : Effect T) (ok : sig n = some e) :
    names rules b h n e ok = (model rules.test h).code (names rules b h) (b.typing n e ok) :=
  meaning_code rules b hm (b.typing n e ok)

theorem meaning_seq (hm : Realizes raw h) (f : HasType S sig xs i j) (g : HasType S sig ys j o) :
    meaning rules b h (f.seq g) = meaning rules b h f ≫ meaning rules b h g := by
  rw [meaning_code rules b hm, Model.code_seq, meaning_code rules b hm, meaning_code rules b hm]

/-- The two certificates only have to agree on code and endpoints. -/
theorem meaning_finite (hm : Realizes raw h) (f : HasType S sig ws i o)
    (p : Finite S rules.dict ws i o) :
    meaning rules b h f = (model rules.test h).denote p :=
  Proofs.meaning_finite rules b hm f p

/-- Finite expansion needs no global signature or well-typed dictionary. -/
theorem finite_code (hm : Realizes raw h) (p : Finite S rules.dict ws i o) (x : Stack S i) (w : W) :
    Denotation.code rules raw ws ⟨x.val, w⟩ = reply <$> (p.denote rules.test (handler h) x).run w :=
  Proofs.finite_code rules hm p x w

end Silmaril.Calculi.Forth.Premonoidal.Recursive
