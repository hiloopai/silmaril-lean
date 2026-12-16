module

public import Silmaril.SSA.ImplementationDerivations.Bridge.Defs
import Silmaril.Proofs.SSA.ImplementationDerivations.Bridge

/-! Share sequential bodies with the threaded calculus of Neel Krishnaswami. -/

public section

namespace SSA.Ref.ImplementationDerivations

open Nom Silmaril.SSA.SpawnLaws

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} (T : ThrModel I)

variable {Γ Δ : Ctx S} {l : S.LTy} {p : S.CTy} (u : RTm I Γ l p)

theorem seq_subst (s : Sequential u) (σ : Subst Γ Δ) : Sequential (u.subst σ) :=
  Proofs.seq_subst u s σ

theorem embed_subst (s : Sequential u) (σ : Subst Γ Δ) :
    embed T (u.subst σ) (seq_subst u s σ) = (embed T u s).subst σ :=
  Proofs.embed_subst T u s σ

theorem embed_local (s : Sequential u) : (embed T u s).Local ↔ NoInhale u :=
  Proofs.embed_local T u s

variable (A : ImplementationMaps.Syntax I) (keep : A.body I.sched.ch.kind = none)
  (seq : ∀ f c, A.body f = some c → Sequential c)

theorem seq_represent (s : Sequential u) : Sequential (ImplementationMaps.represent A keep u) :=
  Proofs.seq_represent u A keep s

include seq in
theorem seq_term (s : Sequential u) : Sequential (A.term u) :=
  Proofs.seq_term u A seq s

/-- On shared syntax, translating from the atomic model gives exactly the
threaded embedding of the sequential implementation. Works at labels too. -/
theorem fromReduct_term (s : Sequential u) :
    (fromReduct T A keep seq).term
      (embed ((Runtime.atomic A keep).threads T) (ImplementationMaps.represent A keep u)
        (seq_represent u A keep s)) =
      embed T (A.term u) (seq_term u A seq s) :=
  Proofs.fromReduct_term T u A keep seq s

/-- The source restriction against inhale discharges the fork movement
obligation in the threaded rules for embedded sequential bodies. -/
theorem fromReduct_local (no : ∀ f c, A.body f = some c → NoInhale c) :
    ∀ f c, (fromReduct T A keep seq).body f = some c → c.Local :=
  Proofs.fromReduct_local T A keep seq no

end SSA.Ref.ImplementationDerivations
