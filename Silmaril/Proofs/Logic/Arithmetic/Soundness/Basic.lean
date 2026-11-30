module

public import Silmaril.Logic.Arithmetic.Soundness.Defs
public import Silmaril.Logic.Arithmetic.Peano
import Silmaril.Proofs.Logic.Arithmetic.Soundness.Bounded

@[expose] public section

namespace Silmaril.Proofs.Logic.Arithmetic.Soundness

open Silmaril.Logic.Arithmetic
open Silmaril.Logic.Arithmetic.Soundness
open Silmaril.Logic.Arithmetic.Hierarchy
open Silmaril.Logic.Metatheory

variable {Ax : AxiomFamily}

theorem standardSound_of_validStandard (h : ValidStandard Ax) : StandardSound Ax :=
  fun _ ⟨d⟩ => d.sound (fun a => h a) Fin.elim0 (by simp [Satisfies])

theorem omegaConsistent_of_standardSound (h : StandardSound Ax) : OmegaConsistent Ax :=
  OmegaLanguage.omegaConsistent_of_arithSound (A := omegaLanguage) (tr := id) h

theorem consistent_of_omegaConsistent (h : OmegaConsistent Ax) : Consistent Ax := by
  rintro ⟨d⟩
  obtain ⟨k, hk⟩ := h .bot ⟨.botElim d⟩
  exact hk ⟨.botElim d⟩

theorem omegaConsistent_true_ex (h : OmegaConsistent Ax) {p : Formula 1}
    (hr : NumeralRefutable Ax p) (hp : Provable Ax (.ex p)) : TrueInNat (.ex p) := by
  classical
  obtain ⟨k, hk⟩ := h p hp
  exact ⟨k, (true_numeralInstance p k).1 (Classical.byContradiction (fun hn => hk (hr k hn)))⟩

theorem sigma1Sound_of_omegaConsistent (h : OmegaConsistent Ax)
    (hn : Sigma1Presentable Ax) : Sigma1Sound Ax := by
  intro φ hφ hprov
  obtain ⟨p, ⟨d⟩, agree, refute⟩ := hn φ hφ
  obtain ⟨dφ⟩ := hprov
  exact agree (omegaConsistent_true_ex h refute ⟨.impElim d dφ⟩)

theorem numeralRefutable_of_extendsQ (hQ : ExtendsQ Ax) (p : BoundedFormula 1) :
    NumeralRefutable Ax p.toFormula := by
  intro k hk
  obtain ⟨d⟩ := bounded_numeralRefutable p k hk
  exact ⟨d.map (fun a => Classical.choice (hQ a))⟩

theorem boundedSigma1_presentable (hQ : ExtendsQ Ax) (hn : BoundedSigma1Normalizes Ax) :
    Sigma1Presentable Ax := by
  intro φ hφ
  obtain ⟨p, hd, hs⟩ := hn φ hφ
  exact ⟨p.toFormula, hd, hs, numeralRefutable_of_extendsQ hQ p⟩

end Silmaril.Proofs.Logic.Arithmetic.Soundness
