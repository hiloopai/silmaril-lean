module

public import Silmaril.SSA.ImplementationMaps.Observation.Defs
import Silmaril.Proofs.SSA.ImplementationMaps.Observation.Strict
import Silmaril.Proofs.SSA.ImplementationMaps.Observation.Expansion
import Silmaril.Proofs.SSA.ImplementationMaps.Observation.Contracts
import Silmaril.Proofs.SSA.ImplementationMaps.Observation.Exact

/-! # Blocked runs and total correctness under action implementation -/

public section

namespace SSA.Ref.ImplementationMaps

open Nom Machine

section Trees

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig} {W X : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  [Nominal 𝔸 X] {M : Machine 𝔸 S W} {a : S.Act} {c d : Tree S.R X} {w v : W}

theorem strict_some {O} : (strict M).step a w = some O ↔ M.step a w = some O ∧ O.Nonempty :=
  Proofs.strict_some

theorem strict_step {B} : (strict M).Step c w B d v ↔ M.Step c w B d v :=
  Proofs.strict_step

theorem strict_reaches : (strict M).Reaches c w d v ↔ M.Reaches c w d v :=
  Proofs.strict_reaches

theorem strict_faults : (strict M).Faults c w ↔ M.Faults c w ∨ M.Blocked c w :=
  Proofs.strict_faults

theorem strict_out (he : M.Equivariant) (hi : M.NoInvent) {s : Finset 𝔸}
    (hs : Supports (↑s : Set 𝔸) c) (hf : ¬ (strict M).Faults c w) :
    (strict M).out c w = M.out c w :=
  Proofs.strict_out he hi hs hf


variable {T : ActSig} [∀ k, Nominal 𝔸 (T.Arg k)] [∀ k, Nominal 𝔸 (T.Ret k)]
  {N : Machine 𝔸 T W} {t : Tree T.R X} {P : Set W} {Q : Set (X × W)}
  {m : Mode} {D : Finset 𝔸} {ε : Fx} {φ : X → Fx}

/-- Effectful framed contracts transfer between action signatures.
Total correctness additionally monitors blocked branches. -/
theorem Preserves.holds (k : Preserves N M c t) (he : M.Equivariant) (hw : NomSepAlg.W1 𝔸 W)
    (b : m = .tot → Preserves (strict N) (strict M) c t)
    (h : M.HoldsL m ε D c P Q φ) : N.HoldsL m ε D t P Q φ :=
  Proofs.move_holds he hw k b h

end Trees

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type}
  [NomSepAlg 𝔸 W] {I : Model 𝔸 S W} {F : Syntax I} (keep : F.body I.sched.ch.kind = none)

/-- The source's no-inhale condition and (I0) exclude hidden blocking. -/
theorem unblocked_of_noInhale (h0 : Silmaril.SSA.SpawnLaws.Progress I)
    (bodies : ∀ f t, F.body f = some t → Silmaril.SSA.SpawnLaws.NoInhale t) : Unblocked F :=
  Proofs.unblocked_of_noInhale h0 bodies

/-- Total typing on covered inputs suffices, even if a body contains inhale. -/
theorem unblocked_of_specs {U V : Specs I} {E D : EffAlg I} {G : Effects F E D}
    (H : Actions G U V) (K : Logic F) (m : ValidModel V)
    (cover : ∀ f, (F.body f).isSome → Covers F keep U f) : Unblocked F :=
  Proofs.unblocked_of_specs keep H K m cover

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 𝔸 W)

include he hi hw

/-- Exactly when (H4) holds even on faulting inputs. -/
theorem progress_iff : Progress F ↔
    ∀ {X : Type} [Nominal 𝔸 X] {s : Finset 𝔸} (e : I.T X), Supports (↑s : Set 𝔸) e →
      ∀ w, (reduct F keep).M.out e w = I.M.out (expand F.fullCode e) w :=
  Proofs.progress_iff keep he hi hw

/-- Exactly when expansion introduces no blocked branch in a safe unblocked run. -/
theorem unblocked_iff : Unblocked F ↔
    ∀ {X : Type} [Nominal 𝔸 X] {s : Finset 𝔸} (e : I.T X), Supports (↑s : Set 𝔸) e →
      ∀ w, ¬ (reduct F keep).M.Faults e w → ¬ (reduct F keep).M.Blocked e w →
        ¬ I.M.Blocked (expand F.fullCode e) w :=
  Proofs.unblocked_iff keep he hi hw

/-- On nonfaulting inputs the presence of a blocked branch agrees. -/
theorem blocked_iff (hp : Progress F) (hu : Unblocked F) {X : Type} [Nominal 𝔸 X]
    {e : I.T X} {s : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) e) {w : W}
    (nf : ¬ (reduct F keep).M.Faults e w) :
    (reduct F keep).M.Blocked e w ↔ I.M.Blocked (expand F.fullCode e) w :=
  Proofs.blocked_iff keep he hi hw hp hu hs nf

variable {X : Type} [Nominal 𝔸 X] {e : I.T X} {s : Finset 𝔸} {P : Set W} {Q : Set (X × W)}
  {m : Mode} {D : Finset 𝔸} {ε : Fx} {φ : X → Fx}

/-- Partial correctness and all effect predicates transfer without a progress hypothesis. -/
theorem expand_holds (hu : m = .tot → Unblocked F) (hs : Supports (↑s : Set 𝔸) e)
    (h : (reduct F keep).M.HoldsL m ε D e P Q φ) :
    I.M.HoldsL m ε D (expand F.fullCode e) P Q φ :=
  Proofs.expand_holds keep he hi hw hu hs h

/-- Reflection uses progress in either mode. No hidden-blocking premise is needed. -/
theorem reflect_holds (hp : Progress F) (hs : Supports (↑s : Set 𝔸) e)
    (h : I.M.HoldsL m ε D (expand F.fullCode e) P Q φ) :
    (reduct F keep).M.HoldsL m ε D e P Q φ :=
  Proofs.reflect_holds keep he hi hw hp hs h

end SSA.Ref.ImplementationMaps
