module

public import Silmaril.Logic.Hoare.Transport.Rules

/-!
# Interpreting a typed frontend in an existing Hoare logic

A frontend can obtain its semantics by precomposing with a lowering.
For independently specified semantics the agreement must instead be proved.
-/

@[expose] public section

namespace Silmaril.Logic.Hoare.Transport

open Typed

variable (P : Program) {Q : Program} (T : HoareLogic Q)
  (input : P.Input → Q.Input) (output : P.Output → Q.Output)
  (code : ∀ {i o}, P.Code i o → Q.Code (input i) (output o))

/-- Retain the assertions and interpret each program by its lowering. -/
def reindex : HoareLogic P where
  Pre i := T.Pre (input i)
  Post i o := T.Post (input i) (output o)
  partialValid p c q := T.partialValid p (code c) q
  must p c := T.must p (code c)

/-- The interpreted language inherits representability whenever the
target has it. No surjectivity on code is required. -/
instance [WLP T] : WLP (reindex P T input output code) where
  wlp c q := wlp T (code c) q
  spec p c q := WLP.spec (logic := T) p (code c) q

instance [WP T] : WP (reindex P T input output code) where
  wp c q := wp T (code c) q
  spec p c q := WP.spec (logic := T) p (code c) q

/-- An exact interpretation of judgments, even for a many-to-one lowering. -/
def lowering : Refinement (reindex P T input output code) T where
  input := input
  output := output
  code := code
  pre := id
  post := id
  pre_mono := fun h => h
  post_mono := fun h => h
  mapPartial h := h
  mapTotal h := h

theorem lowering_exact : Exact (lowering P T input output code) :=
  ⟨fun h => h, fun h => h⟩

variable {P T} {S : HoareLogic P}

/-- A target derivation can serve as a source certificate by definition.
This does not identify it with any independently given source proof system. -/
def Translation.pullProofs (f : Translation S T) (D : ProofSystem T) : ProofSystem S where
  partialDeriv p c q := D.partialDeriv (f.pre p) (f.code c) (f.post q)
  totalDeriv p c q := D.totalDeriv (f.pre p) (f.code c) (f.post q)

theorem Exact.sound {f : Refinement S T} (hf : Exact f) (D : ProofSystem T) [Sound D] :
    Sound (f.toTranslation.pullProofs D) :=
  ⟨fun d => hf.reflectPartial (Sound.partial_sound (D := D) d),
    fun d => hf.reflectTotal (Sound.total_sound (D := D) d)⟩

end Silmaril.Logic.Hoare.Transport
