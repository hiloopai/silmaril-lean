module

public import Silmaril.Computability.HaltingSpectrum.Defs

public section

namespace Silmaril.Proofs.Computability.HaltingSpectrum

open Silmaril.Computability.HaltingSpectrum
open Nat.Partrec (Code)

theorem isSpectrum_iff_re (s : Set Nat) : IsSpectrum s ↔ REPred (· ∈ s) := by
  constructor
  · rintro ⟨c, rfl⟩
    exact (Code.eval_part.comp (Computable.const c) Computable.id).dom_re
  · intro hs
    have h : Partrec (fun n => (Part.assert (n ∈ s) fun _ => Part.some ()).map
        (fun _ => (0 : Nat))) :=
      hs.map (Computable.const 0).to₂
    obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp h)
    refine ⟨c, Set.ext fun n => ?_⟩
    change (c.eval n).Dom ↔ n ∈ s
    simp [hc, Part.assert]

theorem computable_specialize (c : Code) : Computable (specialize c) :=
  (Code.primrec₂_curry.comp (Primrec.const _) Primrec.id).to_comp

theorem eval_specialize (c : Code) (n input : Nat) :
    (specialize c n).eval input = c.eval n := by
  rw [specialize, Code.eval_curry]
  simp [Code.eval, Nat.unpair_pair]
  exact Part.bind_some n c.eval

theorem exists_code_eval_family (family : Nat → Code) (h : Computable family) :
    ∃ c : Code, ∀ n, c.eval n = (family n).eval 0 := by
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp
    (Code.eval_part.comp h (Computable.const 0)))
  exact ⟨c, congrFun hc⟩

theorem isSpectrum_iff_isBlankSpectrum (s : Set Nat) : IsSpectrum s ↔ IsBlankSpectrum s := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨specialize c, computable_specialize c,
      Set.ext fun n => by simp [blankSpectrum, spectrum, eval_specialize]⟩
  · rintro ⟨family, hgen, rfl⟩
    obtain ⟨c, heval⟩ := exists_code_eval_family family hgen
    exact ⟨c, Set.ext fun n => by simp [blankSpectrum, spectrum, heval n]⟩

end Silmaril.Proofs.Computability.HaltingSpectrum
