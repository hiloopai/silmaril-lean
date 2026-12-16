module

public import Silmaril.SSA.TypedCompleteness.Chains.Defs
import Silmaril.Proofs.SSA.TypedCompleteness.Chains.Invariant
import Silmaril.Proofs.SSA.TypedCompleteness.Chains.Typing
import Silmaril.Proofs.SSA.TypedCompleteness.Chains.Support

/-!
# Original derivations for Neel Krishnaswami's SSA allocation chains

New results on C2 in *ssa-v2*, `notes/lab-assertions.md` §6.4.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.TypedCompleteness.Chains

open Nom Ref SSA.Std HeapTypicality

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l : sig.LTy}
  {r t : RTm (model N) Γ l .reg} {L : LTyR (model N) Γ l} {P : Assn (model N) Γ}
  {E : EffAlg (model N)} {k : ℕ}

theorem chain_ren (hc : Chain r) (ρ : Ren Γ Δ) : Chain (r.ren ρ) :=
  Proofs.chain_ren hc ρ

theorem pass_ren (hc : Chain r) (ρ : Ren Γ Δ) (δ : (model N).env Δ)
    {w : Heap N} {H : (model N).lab l → Set (Heap N)} :
    Pass k (r.ren ρ) δ w H ↔ Pass k r ((model N).renEnv ρ δ) w H :=
  Proofs.pass_ren hc ρ δ

/-- Every original typing bounds the adaptive exclusions. -/
theorem necessary {m : Mode} {ε : E.E Γ} (hc : Chain r)
    (d : Der (specs N) E (.reg m L r P ε)) : Uniform L r P :=
  Proofs.necessary hc d

/-- Only one endpoint need be a chain. Intermediates are unrestricted. -/
theorem necessary_eq (hc : Chain r) (d : Der (specs N) E (.eqReg L r t P)) : Uniform L r P :=
  Proofs.necessary_eq hc d

/-- All support outside the domain can be excluded at every step.
This bound is sufficient and need not be minimal. -/
theorem of_support (hc : Chain r) (ht : TypReg L r P) {γ : (model N).env Γ} {w : Heap N}
    (hw : w ∈ P.sat γ) (bound : ((supp γ ∪ supp w) \ w.dom).card ≤ k) :
    Pass k r γ w (L.at γ) :=
  Proofs.of_support hc ht hw bound

variable {A : sig.Ty} {s : RTm (model N) Γ (.arr A) .reg}
  {U : Assn (model N) (A :: Γ)} {φ ψ ε : Fx}

/-- Change the exit effect freely. With identity effect the chain has
a total deterministic, nonblocking typing. -/
theorem total (hc : Chain s) (h : Uniform (.arr A U ψ) s P) (he : Fx.detNb.le ε) (hx : φ.le ε) :
    Der (specs N) (effects N) (.reg .tot (.arr A U φ) s P ε) :=
  Proofs.total hc h he hx

/-- Exact criterion at the given contract, with no bound on the owned heap. -/
theorem typing_iff (hc : Chain s) :
    Der (specs N) (effects N) (.reg .part (.arr A U φ) s P Fx.none) ↔ Uniform (.arr A U φ) s P :=
  ⟨necessary hc, fun h => (total hc h (Fx.le_none _) (Fx.le_none _)).forgetReg⟩

/-- For a chain even the self-equation has the same precise threshold. -/
theorem self_iff (hc : Chain s) :
    Der (specs N) (effects N) (.eqReg (.arr A U φ) s s P) ↔ Uniform (.arr A U φ) s P :=
  ⟨necessary_eq hc, fun h => ((typing_iff hc).mpr h).reflReg⟩

end SSA.TypedCompleteness.Chains
