module

public import Silmaril.Calculi.Forth.Premonoidal.Recursive.Solutions.SmallModel.Defs
import Silmaril.Proofs.Calculi.Forth.Premonoidal.Recursive.Solutions.Transport

/-! # Equality in a larger target, including native Forth interaction trees -/

public section
namespace Silmaril.Calculi.Forth.Premonoidal.Recursive.SmallModel
open Typed Concrete Elgot

universe v
variable {m : Type → Type v} [∀ X, Small.{0} (m X)]
  [Monad m] [LawfulMonad m]
  {A P N T W : Type} {S : Spec A P T} {sig : Signatures N T}
  (rules : Effects.Rules A N P) (b : Bodies S sig rules.dict)
  {raw : Effects.HandlerM m A P W} {h : Prefix S (StateT W (Carrier m))}
  {ws : Code A N P} {i o : Shape T}

/-- Check realization solely on primitive inputs and outputs in the
original carrier, at each legal prefix and arbitrary untouched tail. -/
theorem realizes_iff : Realizes (encodeHandler raw) h ↔
    ∀ p e (ok : S.prim p e) s (x : Stack S e.input) (tail : Stack S s) w,
      raw p ⟨x.val ++ tail.val, w⟩ = observe tail <$> decode ((h p e ok x).run w) :=
  Proofs.realizes_iff

variable [Iterate m] [LawfulElgotMonad m]

private noncomputable def morphism : ForspElgot.IterHom (Carrier m) m :=
  ⟨decode, decode_pure, decode_bind, embedding.map_iter⟩

/-- Decoding commutes with the chosen unbounded interpretation. -/
theorem decode_code (raw : Effects.HandlerM m A P W) (ws : Code A N P) (st : Effects.Store A W) :
    decode (Denotation.code rules (encodeHandler raw) ws st) = Denotation.code rules raw ws st := by
  have he := Denotation.map_code morphism (encodeHandler raw) rules ws st
  simpa [morphism, encodeHandler] using he

/-- Equality of computations in the original target, after decoding
the open premonoidal fold at the chosen dictionary solution. -/
theorem code_eq_open (hm : Realizes (encodeHandler raw) h)
    (f : HasType S sig ws i o) (x : Stack S i) (w : W) :
    Denotation.code rules raw ws ⟨x.val, w⟩ =
      decode (Typed.Open.lower (((model rules.test h).code (names rules b h) f).of x :
        StateT W (Carrier m) (Stack S o)) w) := by
  rw [← decode_code, code_eq rules b hm f, ← meaning_code rules b hm, ← bind_pure_comp]
  rfl

theorem calls_eq_open (hm : Realizes (encodeHandler raw) h) {n : N}
    (hp : CallType sig n i o) (x : Stack S i) (w : W) :
    Denotation.calls rules raw n ⟨x.val, w⟩ =
      decode (Typed.Open.lower ((((stackLayout S).lift (J (StateT W (Carrier m)))).instantiate
        (names rules b h n) hp).of x : StateT W (Carrier m) (Stack S o)) w) :=
  (decode_code rules raw [.call n] _).symm.trans
    (congrArg decode (calls_eq_lower rules b hm hp x w))

end Silmaril.Calculi.Forth.Premonoidal.Recursive.SmallModel
