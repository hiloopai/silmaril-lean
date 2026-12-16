module

public import Silmaril.SSA.Krishnaswami.Conc.Valid.Thms
public import Silmaril.SSA.Krishnaswami.Ref.RulesStep.Thms
public import Silmaril.SSA.Krishnaswami.Ref.Par.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Step.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The typing rules of the actions and of the ghost steps, with threads (notes/concurrent/syntax.md 3.6, 3.8)

A step of the model, in a thread.  Its triple (`Ref/RulesStep.lean`, `Ghost/Triples.lean`) gives the
safety of the step with nothing shared (`Triple.safe`), which gives safety with the split
determined (`Safe.safeD`).  The frame is a part of the calculus: it may have tokens and the
obligation token.

* `safe_step`: a step of the model followed by a region.
* `CValidReg.op`, `CValidReg.opFresh`, `CValidReg.inhale`, `CValidReg.exhale`, `CValidReg.observe`,
  `CValidReg.new`.

Partial mode, effects left out.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l}

/-- A state of the model as a part of the calculus: no token, no obligation token. -/
abbrev stPart (T : ThrModel I) (h : W) : LPart 𝔸 W T.Fml := ((h, emp), Obs.none)

/-- A part beside the empty state is itself. -/
theorem join_stPart_emp (f : LPart 𝔸 W T.Fml) : Join (stPart T emp) f f :=
  ⟨join_comm (join_emp f.1), Obs.join_none_left f.2⟩

theorem eq_of_join_stPart_emp {f qf : LPart 𝔸 W T.Fml} (h : Join (stPart T emp) f qf) : qf = f :=
  join_func h (join_stPart_emp f)

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- The only state of `emp` is supported by every set. -/
theorem supports_empSet (s : Finset 𝔸) : Supports (↑s : Set 𝔸) ({emp} : Set W) :=
  supports_set fun π _ p hp => by
    rw [Set.mem_singleton_iff] at hp ⊢
    rw [hp, NomSepAlg.smul_emp (𝔸 := 𝔸)]

end Ref

end SSA
