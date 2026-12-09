module

public import Silmaril.Cerberus.Bmc.InitializedGuardReadout.Defs
import Silmaril.Proofs.Cerberus.Bmc.InitializedGuardReadout.Correctness

@[expose] public section

namespace Silmaril.Cerberus.Bmc.InitializedGuardReadout

open Core CoreAdapter CoreVariadic Core.Dynamics Preexec PreexecCat

variable {σ a : Type} {param : ScalarParamInit.Parameter} {input : ScalarParamInit.ScalarInputs param}
  {keys : CoreDirectData.InputKeys} {e : E Codec.wireModel a}

/-- The selected IDs are deterministic at fixed pure fuel, environment and
supplied motif values. -/
theorem Collects.unique {file : Program} {fuel : Nat} {results : ReadCells} {env : Env} {p : Path}
    {xs ys : List ActionId} (h : Collects file fuel results env p e xs) (h' : Collects file fuel results env p e ys) :
    xs = ys := Proofs.Cerberus.Bmc.InitializedGuardReadout.collects_unique h h'

/-- A partial input suffices when selected named sequence sites have cells.
No other site is queried by the concrete readout. -/
theorem readout_of_ready (p : InitializedCandidate.Profile σ param input keys e) :
    ∃ n, ∀ (file : Program) (env : Env) (v : σ) (fuel : Nat) (results : ReadCells), n ≤ fuel →
      Ready results (DirectScalarCandidate.sequenceSites [] e) (ordinaryIds p v) →
      Collects file fuel results env [] e (ordinaryIds p v) :=
  Proofs.Cerberus.Bmc.InitializedGuardReadout.profile_readout p

/-- Starting with no Boolean assumptions about the incoming environment,
actual pure evaluation and lexical pattern matches suffice to read out exactly
these ordinary active IDs, in source order. The bound is uniform in the file,
environment, valuation and supplied motif values. Fuel is per pure evaluation,
not a number of effectful Core steps. Inactive paths evaluate no RHSs. -/
theorem readout (p : InitializedCandidate.Profile σ param input keys e) :
    ∃ n, ∀ (file : Program) (env : Env) (v : σ) (fuel : Nat) (results : ReadResults), n ≤ fuel →
      Collects file fuel results.cells env [] e (ordinaryIds p v) := by
  obtain ⟨n, h⟩ := readout_of_ready p
  exact ⟨n, fun file env v fuel results hn => h file env v fuel results.cells hn (fun _ _ _ _ _ _ _ => ⟨_, rfl⟩)⟩

/-- At sufficient depth any lexical readout gives the same ordered active IDs. -/
theorem readout_iff (p : InitializedCandidate.Profile σ param input keys e) :
    ∃ n, ∀ (file : Program) (env : Env) (v : σ) (fuel : Nat) (results : ReadResults) (xs : List ActionId), n ≤ fuel →
      (Collects file fuel results.cells env [] e xs ↔ xs = ordinaryIds p v) := by
  obtain ⟨n, h⟩ := readout p
  refine ⟨n, fun file env v fuel results _ hn => ?_⟩
  exact ⟨fun hc => hc.unique (h file env v fuel results hn), fun he => he ▸ h file env v fuel results hn⟩

/-- The ordinary action retained by this lexical readout is active in the
same initialized bounded candidate. The separate initializer is not read out. -/
theorem ordinary_active_iff (p : InitializedCandidate.Profile σ param input keys e) (v : σ)
    (obs : InitializedCandidate.Inputs p) (loc : Cat.Matrix (ids p.metadata.preexec).length)
    (i : Vertex p.body.metadata.preexec) :
    actionId p.metadata.preexec (p.lift i) ∈ ordinaryIds p v ↔ (p.fixed v obs loc).active (p.lift i) = true :=
  Proofs.Cerberus.Bmc.InitializedGuardReadout.ordinary_active_iff p v obs loc i

/-- The local match of the supplied integer leaves a marked pointer key
unchanged. The right child of an admitted motif is a store leaf, not a new
guard scope; no observation of the integer is needed to pick its path. -/
theorem motif_pointer_frame {s ptr : Sym} {x y : E Codec.wireModel a}
    (h : CoreDirectData.Link keys s x y) (hptr : keys ptr.key = true) (p : Path) (pann : List Annot)
    (results : ReadCells) (env body : Env)
    (hb : sequenceEnv results p env (.mk pann (.base (some s, .loaded .integer))) = some body) :
    body.lookup ptr = env.lookup ptr :=
  Proofs.Cerberus.Bmc.InitializedGuardReadout.motif_pointer_frame h hptr p pann results env body hb

end Silmaril.Cerberus.Bmc.InitializedGuardReadout
