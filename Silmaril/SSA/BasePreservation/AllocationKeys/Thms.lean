module

public import Silmaril.SSA.BasePreservation.AllocationKeys.Defs
import Silmaril.Proofs.SSA.BasePreservation.AllocationKeys.Coverage

/-! # Proving isolated-cell comparisons by preserving heap keys

New results for Neel Krishnaswami's *ssa-v2*. See `NOTICES/KrishnaswamiSSA`
and `docs/projects/compilers/ssa-v2/comparisons/isolated-allocation-keys.md`.
-/

public section
namespace SSA.BasePreservation.AllocationKeys
open Nom Ref SSA.Std BaseStructure Standard Escape Parameters

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty} {l : sig.LTy} {i : sig.CTy}
  {P : Assn (model N) Γ} {Q : Assn (model N) (A :: Addr :: Γ)} {p : Code N Γ}
  {u : RTm (model N) Δ (.arr A) .reg} {v : RTm (model N) Γ (.arr p.A) .reg} {ε : Fx}

/-- The two code tests survive any simultaneous substitution. -/
theorem Check.subst {b : Bool} {t : RTm (model N) Γ l i} (h : Check b t) (σ : Subst Γ Δ) :
    Check b (t.subst σ) :=
  Proofs.reindex h σ

/-- A uniformly isolated output satisfies the key condition. -/
theorem allocated (h : ∀ γ, (p.P.sat γ).Nonempty → IsolatedCell.Hidden p.Q γ) : Allocated p.P p.Q :=
  Proofs.allocated h

/-- Change the fresh exit and recover nonblocking from totality alone. Code may use all
actual parameters. The input needs supported names and the witness must be a key. -/
theorem retype (σ : Subst Γ Δ) (hp : Footprints.Owned P) (hq : Allocated P Q) (h : Check false u)
    (d : Proven (.reg .tot (.arr A ((freshExit Q).substS σ.lift) .one) u (P.substS σ) ε)) :
    Proven (.reg .tot (.arr A (freshExit (Q.substS σ.lift.lift)) .one) u (P.substS σ) Fx.nbOnly) :=
  Proofs.retype σ hp hq h d

/-- Conclude the comparison of the original code with the original specification.
Use `ProducerTest.call` to compose with any separately typed caller. -/
theorem equation (σ : Subst Γ Δ) (e : ChangeExits.Edit p.c v)
    (hq : Allocated p.P p.Q) (h : Check false v)
    (d : Proven (subst (heapSubst N) p.typing σ)) :
    Proven (subst (heapSubst N) (ProducerTest.equation p) σ) :=
  Proofs.equation σ e hq h d

/-- Solve the one-location comparison, including when a typed edit passes the test. -/
theorem edited (e : ChangeExits.Edit p.c v) (hq : Allocated p.P p.Q)
    (h : Check false v) (d : Proven (ProtectedNames.trial p)) : Proven (ProducerTest.fresh p) :=
  Proofs.trial e hq h d

/-- Direct comparison on the isolated branch. No test on the trial derivation. -/
theorem isolated (hq : ∀ γ, (p.P.sat γ).Nonempty → IsolatedCell.Hidden p.Q γ)
    (h : Check false p.c) (d : Proven (ProtectedNames.trial p)) : Proven (ProducerTest.fresh p) :=
  edited (.same _) (allocated hq) h d

/-! ## A live comparison left open by the earlier code and exit tests -/

namespace Overwrite
variable (N) (k : ℕ)

/-- Unbounded cell contents are compatible with a fixed key. -/
theorem fixed : FixedKeys (footprint N Γ) :=
  Proofs.Overwrite.fixed N

theorem check : Check false (code N k).c :=
  Proofs.Overwrite.check N k

theorem hidden (γ : (model N).env []) : IsolatedCell.Hidden (code N k).Q γ :=
  Proofs.Overwrite.hidden N k γ

theorem live : ProducerTest.Escaping (code N k) :=
  IsolatedCell.allocation_live N k

/-- Even after any allowed edit the old nonblocking code test fails. -/
theorem remaining : IsolatedCell.Remaining (code N k) :=
  Proofs.Overwrite.remaining N k

theorem trial : Proven (ProtectedNames.trial (code N k)) :=
  Proofs.Overwrite.trial N k

/-- Compare the unchanged program, with its pointer inhale and active
observation, to the weakened specification on a fresh added address. -/
theorem comparison : Proven (ProducerTest.fresh (code N k)) :=
  isolated (fun γ _ => hidden N k γ) (check N k) (trial N k)

end Overwrite
end SSA.BasePreservation.AllocationKeys
