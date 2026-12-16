module

public import Silmaril.SSA.LocalDivergence.Relay.Machine.Thms
public import Silmaril.SSA.LocalDivergence.Relay.Owned.Thms
public import Silmaril.SSA.LocalDivergence.Relay.Program.Thms
public import Silmaril.SSA.LocalDivergence.Relay.Safety.Defs
public import Silmaril.SSA.LocalDivergence.Relay.Start.Thms
import Silmaril.Proofs.SSA.LocalDivergence.Relay.Safety.Worker
import Silmaril.Proofs.SSA.LocalDivergence.Relay.Safety.Parent
import Silmaril.Proofs.SSA.LocalDivergence.Relay.Safety.Loops

/-!
# Safety of the relay

Both rounds satisfy the safety and support hypotheses of Neel Krishnaswami's
pool comparison. The round order is a separate premise. Safety allows any
message on the channel. A worker that cannot issue the next level blocks safely.
See NOTICES/KrishnaswamiSSA for attribution and source revision.
-/

public section
namespace SSA.LocalDivergence.Relay
open Nom Pool SepAlg
open scoped ProdAlg

variable {X : Type} [Nominal ℤ X]
  {Q : Finset ℤ → Set (X × PartR)} {Sp : Finset ℤ → Set PartR} {D : Finset ℤ} {p : PartR}

/-- A worker is safe at any supported phase for which it owns the requisite resources. -/
theorem safe_work {w : Worker} {i : ℕ} {q : Phase}
    (hs : Supports (↑D : Set ℤ) (work (X := X) w q)) (hp : Owned w i q p) :
    engine.SafeD sem Q Sp D (work w q) p :=
  Proofs.Safety.safe_work hs hp

/-- A round can use any continuation that accepts the unheld share at the new index. -/
theorem safe_parent {f : Tag → ℤ → Code X} {a : Tag} {prev : Option ℤ}
    (hf : ∀ (E : Finset ℤ) b y p', Supports (↑E : Set ℤ) (f b y) →
      Sub (handling wire b.1 false) p' → engine.SafeD sem Q Sp E (f b y) p')
    (hs : Supports (↑D : Set ℤ) (parent f (.pick a prev))) (hp : Sub (handling wire a.1 false) p) :
    engine.SafeD sem Q Sp D (parent f (.pick a prev)) p :=
  Proofs.Safety.safe_parent hf hs hp

/-- The full uniformity hypotheses, with projection forgetting the private key. -/
theorem unif : UnifHyp engine sem J J' params source target project :=
  Proofs.Safety.unif

theorem initial_mem : (initial, handling wire 0 false) ∈ J params :=
  Sub.of_join_left (join_emp _)

theorem goodS : Good engine sem params (start (Tree.dagger source initial)) (still.part ()) :=
  SafeRet.good_one (Machine.SafeD.dagger supports_source unif.hc le_rfl
    (fun π hπ => by rw [Tree.smul_ret, supports_initial π hπ]) initial_mem) (startFits _)

theorem goodT : Good engine sem params (start (Tree.dagger target (project initial))) (still.part ()) :=
  SafeRet.good_one (Machine.SafeD.dagger supports_target unif.hc' le_rfl
    (fun π hπ => by rw [Tree.smul_ret, supports_project_initial π hπ])
    (unif.hτJ _ _ _ initial_mem)) (startFits _)

end SSA.LocalDivergence.Relay
