module

public import Silmaril.SSA.ImplementationMaps.Model.Thms
public import Silmaril.SSA.ConcurrentMorphisms.Pools.Thms
public import Silmaril.SSA.ConcurrentMorphisms.Add.Thms
public import Silmaril.SSA.ConcurrentMorphisms.Gap.Thms

/-!
# Implementing atomic actions under interference

New proofs for Neel Krishnaswami's *ssa-v2*. See the topic README for
the step conditions, the comparison with H4 and examples of substitution.
-/

public section

namespace SSA.ConcurrentMorphisms

open Nom Ref Ref.ImplementationMaps

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {F : Syntax I} (keep : F.body I.sched.ch.kind = none)
  {f : S.EOp} {v : I.ty (S.esrc f)} {x : I.ty (S.etrg f)} {s D : Finset 𝔸} {h u : W}

/-- Concurrent H4 at an ordinary instruction in the native assertion calculus.
Keep the scheduler and interpret the implementation in the model with ghosts. -/
theorem reduct_action_iff (p : Path I.M s (F.code ⟨f, v⟩) h x u)
    {E : Env 𝔸 W} {q : E.Q} (inc : s ⊆ D) (fit : E.Fits h q)
    (ob : AOb 𝔸 W E.Q (I.ty (S.etrg f))) :
    I.M.AShow E D (F.code ⟨f, v⟩) h q ob ↔
      (reduct F keep).M.AShow E D ((reduct F keep).act f v) h q ob :=
  let step : Updates (reduct F keep).M ⟨.inl f, v⟩ h x u := p.pull_updates
  let r := Path.atomic (b := (⟨.inl f, v⟩ : I.sig.Act)) p step
  ⟨r.1.replay inc fit, r.2.replay inc fit⟩

end SSA.ConcurrentMorphisms
