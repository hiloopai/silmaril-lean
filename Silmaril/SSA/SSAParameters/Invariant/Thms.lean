module

public import Silmaril.SSA.SSAParameters.Invariant.Defs
public import Silmaril.SSA.SSAParameters.Prune.Thms
import Silmaril.Proofs.SSA.SSAParameters.Invariant

/-! Multi-block uniformity with pure encodings of entry invariants. -/

public section

namespace SSA.Parameters.Encoding

variable {S : Sig} {Γ L N M : Ctx S} (e : Encoding S Γ N M)
  (V : Blocks S Γ L N) (W : Blocks S Γ L M) (s : Rgn S Γ (N ++ L)) (r : Rgn S Γ (M ++ L))

/-- Check the entry and one open block equation per specialized label.
There are no obligations on original blocks outside the image. -/
theorem specialize
    (entry : Rgn.Eqv r (s.lsubst e.jumps))
    (step : ∀ ⦃A⦄ (x : Var N A), Rgn.Eqv (e.enter W x) ((V x).lsubst e.jumps.wk)) :
    Rgn.Eqv (.wh M r W) (.wh N s V) :=
  Proofs.specialize e V W s r entry step

/-- Sufficient certificate by computation. The bound is on simplification passes,
independent of the number of recursive invocations. -/
theorem specialize_of_simplify (n : Nat)
    (entry : simplify n r = s.lsubst e.jumps)
    (step : ∀ ⦃A⦄ (x : Var N A), simplify n (e.enter W x) = (V x).lsubst e.jumps.wk) :
    Rgn.Eqv (.wh M r W) (.wh N s V) :=
  e.specialize V W s r ((simplify_eqv n r).symm.trans (.of_eq entry))
    (fun _ x => (simplify_eqv n _).symm.trans (.of_eq (step x)))

end SSA.Parameters.Encoding
