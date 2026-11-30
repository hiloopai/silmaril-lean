module

public import Silmaril.Calculi.PCF.Godel.Effective.Defs
import all Silmaril.Calculi.PCF.Godel.Defs
import Silmaril.Calculi.PCF.ExactPartrec

namespace Silmaril.Proofs.Calculi.PCF.Godel

open Silmaril.Calculi.PCF Silmaril.Calculi.PCF.Godel
open Cslib.LambdaCalculus.LocallyNameless.Stlc
open Nat.Partrec (Code)

private theorem node_primrec (tag : Nat) : Primrec (node tag) := by
  unfold node
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 16) Primrec.id) (Primrec.const tag))
    (Primrec.const 1)

private theorem numeral_primrec :
    Primrec (fun n => encodeTerm (Term.num (p := false) (Γ := []) n)) := by
  refine (Primrec.nat_rec₁ (node 3 0) ((node_primrec 4).comp Primrec.snd).to₂).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    change node 4 _ = node 4 (encodeTerm (Term.num (p := false) (Γ := []) n))
    rw [ih]

private theorem app_numeral_computable (u : Closed false (Ty.nat ⤳ Ty.nat)) :
    Computable (fun c : Code => (termNat false [] .nat).encode
      (.app u (Term.num (Encodable.encode c)))) := by
  change Computable (fun c : Code => node 2
    (Nat.pair (encodeTy .nat) (Nat.pair (encodeTerm u) (encodeTerm (Term.num (p := false)
      (Γ := []) (Encodable.encode c))))))
  exact ((node_primrec 2).comp (Primrec₂.natPair.comp (Primrec.const (encodeTy .nat))
    (Primrec₂.natPair.comp (Primrec.const (encodeTerm u))
      (numeral_primrec.comp Primrec.encode)))).to_comp

public theorem halting_reduces_to_pcf : (fun c : Code => (c.eval 0).Dom) ≤₀ NatHalts := by
  let source (n : Nat) : Part Nat := (Denumerable.ofNat Code n).eval 0
  have hsource : Partrec source :=
    Code.eval_part.comp (Computable.ofNat Code) (Computable.const 0)
  obtain ⟨u, hu⟩ := partrec_definable_exact hsource
  refine ⟨fun c => (termNat false [] .nat).encode (.app u (Term.num (Encodable.encode c))),
    app_numeral_computable u, ?_⟩
  intro c
  rw [NatHalts, encodedHalts_iff]
  have atCode : source (Encodable.encode c) = c.eval 0 := by
    unfold source
    rw [Denumerable.ofNat_encode]
  change (c.eval 0).Dom ↔ _
  rw [← atCode, Part.dom_iff_mem]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨Term.num n, (hu _ n).mpr hn⟩
  · rintro ⟨v, hv⟩
    obtain ⟨n, rfl⟩ := hv.value.eq_num
    exact ⟨n, (hu _ n).mp hv⟩

public theorem nonhalting_reduces_to_pcf :
    (fun c : Code => ¬ (c.eval 0).Dom) ≤₀ (fun n => ¬ NatHalts n) :=
  let ⟨f, hf, hspec⟩ := halting_reduces_to_pcf
  ⟨f, hf, fun c => (hspec c).not⟩

public theorem natHalts_complement_not_re : ¬ REPred (fun n => ¬ NatHalts n) := by
  rintro h
  obtain ⟨f, hf, hspec⟩ := nonhalting_reduces_to_pcf
  exact ComputablePred.halting_problem_not_re 0
    ((show REPred (fun c => ¬ NatHalts (f c)) from Partrec.comp h hf).of_eq
      fun c => (hspec c).symm)

end Silmaril.Proofs.Calculi.PCF.Godel
