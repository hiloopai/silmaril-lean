module

public import Silmaril.SSA.MemoryDialects.Typed.Defs
public import Silmaril.SSA.Krishnaswami.Conc.Closed.Thms
public import Silmaril.SSA.Krishnaswami.Std.EqTEqEff.Thms
import Silmaril.Proofs.SSA.MemoryDialects.Typed.Replay
import Silmaril.Proofs.SSA.MemoryDialects.Typed.Ladder
import Silmaril.Proofs.SSA.MemoryDialects.Typed.Logic

/-! # Direct typed transfer for Neel Krishnaswami's standard model

The entry points are `derived_region`, `derived_label` and `derived_total`.
Apply `Sound.program` for all finite observations of a program with SC DRF,
or `Sound.owned` for a single transfer-certified log.
-/

public section
namespace Silmaril.SSA.MemoryDialects.Typed

open _root_.SSA _root_.SSA.Nom _root_.SSA.Ref
open scoped SSA.ProdAlg

variable {X : Type} [Nominal Nat X] {σ σ' : State X} {h h' g w : Store}
  {aux : Nat → Bool} {s s' : World Slot} {e : Event Slot} {es : List (Event Slot)}
  {b : Base} {p : Option RacePolicy}

theorem decode_start (h : Store) : h.val = decode (fun _ => false) (start h) := by
  funext a
  cases hv : h.val a <;> simp [decode, start, World.initial, hv]

/-- Only the triggering read reply needs to change at a first race. -/
theorem admits : AdmitsRequests (prefixes aux σ h) := Proofs.SSA.MemoryDialects.Typed.admits

theorem Base.of_sc (b : Base) (p : Option RacePolicy) (path : (MemoryDialects.sc Slot).Path s es s') :
    b.observe p s es s' := Proofs.SSA.MemoryDialects.Typed.of_sc b p path

theorem Base.to_full (obs : b.observe p s es s') : fullUB s es s' :=
  Proofs.SSA.MemoryDialects.Typed.to_full obs

/-- A discipline on SC prefixes suffices, even for prefixes with pending TSO stores. -/
theorem DRF.feasible (drf : DRF aux σ h s) (log : prefixes aux σ h es)
    (ok : (b.obs s).feasible es) : (scObs s).feasible es ∧ ¬ Race .conflicts es :=
  Proofs.SSA.MemoryDialects.Typed.feasible drf log b ok

theorem DRF.collapse (drf : DRF aux σ h s) (log : prefixes aux σ h es)
    (obs : b.observe p s es s') : (sc Slot).Path s es s' ∧ ¬ Race .conflicts es :=
  Proofs.SSA.MemoryDialects.Typed.collapse drf log (Base.to_full obs)

/-- Equality of finite trace/endpoint relations on each scheduled word. -/
theorem DRF.observe_iff (drf : DRF aux σ h s) (log : prefixes aux σ h es) :
    b.observe p s es s' ↔ (sc Slot).Path s es s' :=
  ⟨fun obs => (drf.collapse log obs).1, b.of_sc p⟩

theorem drf_of_owned (cert : ∀ es, prefixes aux σ h es → (scObs s).feasible es →
    ∃ o o', Owns o es o') : DRF aux σ h s := by
  intro es log ok
  obtain ⟨_, _, own⟩ := cert es log ok
  exact (raceFree_iff ..).mp (own.raceFree _)

/-- Ordinary steps are source pool steps. Finish and hidden CAS can stutter. -/
theorem Issue.reflect (issue : Issue aux σ h e σ' h') (eq : h.val = decode aux s)
    (step : SCStep s e s') (safe : ¬ I.M.PoolFault σ h) :
    Genuine e ∧ h'.val = decode aux s' ∧
      (I.M.PoolStep σ h (made e) σ' h' ∨ (σ' = σ ∧ h' = h ∧ made e = ∅)) :=
  Proofs.SSA.MemoryDialects.Typed.reflect issue eq step safe

theorem Schedule.replay (log : Schedule aux σ h es σ' h') (eq : h.val = decode aux s)
    (path : (sc Slot).Path s es s') (safe : ¬ I.M.PoolFaults σ h) :
    h'.val = decode aux s' ∧ (∀ e ∈ es, Genuine e) ∧ I.M.PoolReaches σ h σ' h' ∧
      ∀ x, σ'.Done x → I.M.PoolExits σ h (privateNames es) x h' :=
  Proofs.SSA.MemoryDialects.Typed.replay log eq path safe

/-- Apply any source scheduler triple, including one obtained by a semantic adapter. -/
theorem transfer {Pre : Set Store} {Q : Set (X × Store)}
    (tr : I.M.withSched.Triple (SSA.run σ) Pre Q) (pre : h ∈ Pre) : Sound σ h Q :=
  Proofs.SSA.MemoryDialects.Typed.transfer tr pre

theorem Sound.program {Q : Set (X × Store)} (typed : Sound σ h Q) (frame : SepAlg.Join h g w)
    (eq : w.val = decode aux s) (drf : DRF aux σ w s) (log : Schedule aux σ w es σ' h')
    (obs : b.observe p s es s') : Guarantee σ w g Q aux es σ' h' s' :=
  typed frame eq log obs (drf.collapse ⟨_, _, log⟩ obs).2

/-- A certificate for one log suffices for that log, independently of other executions. -/
theorem Sound.owned {Q : Set (X × Store)} (typed : Sound σ h Q) (frame : SepAlg.Join h g w)
    (eq : w.val = decode aux s) {o o'} (cert : Owns o es o') (log : Schedule aux σ w es σ' h')
    (obs : b.observe p s es s') : Guarantee σ w g Q aux es σ' h' s' :=
  typed frame eq log obs ((raceFree_iff ..).mp (cert.raceFree _))

variable {Γ : Ctx SSA.Std.sig} {l k : SSA.Std.sig.LTy} {L : LTyR T.parts Γ l}
  {γ : I.env Γ}

theorem valid_region {P : CAssn T Γ} {r : CTm T Γ l .reg}
    (valid : CValidReg L r P) (pre : mainPart h ∈ P.sat γ) :
    Sound (St.init (SSA.Tree.forget (r.den γ))) h (Machine.plus (postD L γ (Obs.obs ⊤ ∅))) :=
  Proofs.SSA.MemoryDialects.Typed.valid_region valid pre

theorem valid_label {M : LTyR T.parts Γ k} {t : CTm T Γ l (.lab k)} {a : I.lab k}
    (valid : CValidLab L t M) (pre : mainPart h ∈ M.at γ a) :
    Sound (St.init (SSA.Tree.forget (t.den γ a))) h (Machine.plus (postD L γ (Obs.obs ⊤ ∅))) :=
  Proofs.SSA.MemoryDialects.Typed.valid_label valid pre

theorem valid_total {A : SSA.Std.sig.Ty} {Q : CAssn T [A]} {φ : Fx} {P : CAssn T []}
    {r : CTm T [] (.arr A) .reg}
    (valid : CValidRegT (.arr A ((obsA T [A] ⊤ ∅).star Q) φ) r P)
    (pre : mainPart h ∈ P.sat (PUnit.unit : I.env [])) :
    let init := St.init (SSA.Tree.forget (r.den (PUnit.unit : I.env [])))
    Sound init h (Machine.plus (exitPostT Q)) ∧
      ∀ g w, SepAlg.Join h g w → ¬ I.M.PoolDiverges init w ∧ ¬ I.M.PoolDeadlocks init w :=
  Proofs.SSA.MemoryDialects.Typed.valid_total valid pre

/-- The standard specifications and equality at a type discharge all model
premises of the typing theorem, including the two effect-equality rules. -/
theorem standard_valid {j : CJudg T (SSA.Std.eff Nat)}
    (der : CDer (SSA.Std.specs Nat) (SSA.Std.eff Nat) (SSA.Std.ax Nat) j) : j.Safe :=
  (der.valid_std SSA.Std.equivariant SSA.Std.noInvent SSA.Heap.w1 SSA.Std.w2 SSA.Std.localAct
    SSA.Std.specs_valid (SSA.Std.teqEq Nat) SSA.Std.sat_teqEq_inner SSA.Std.keepsEff_teqEq).1

theorem derived_region {P : CAssn T Γ} {r : CTm T Γ l .reg}
    {ε : (SSA.Std.eff Nat).E Γ}
    (der : CDer (SSA.Std.specs Nat) (SSA.Std.eff Nat) (SSA.Std.ax Nat)
      (.reg .part L r P ε))
    (pre : mainPart h ∈ P.sat γ) :
    Sound (St.init (SSA.Tree.forget (r.den γ))) h (Machine.plus (postD L γ (Obs.obs ⊤ ∅))) :=
  valid_region (standard_valid der) pre

theorem derived_label {M : LTyR T.parts Γ k} {t : CTm T Γ l (.lab k)} {a : I.lab k}
    (der : CDer (SSA.Std.specs Nat) (SSA.Std.eff Nat) (SSA.Std.ax Nat)
      (.lab .part L t M))
    (pre : mainPart h ∈ M.at γ a) :
    Sound (St.init (SSA.Tree.forget (t.den γ a))) h (Machine.plus (postD L γ (Obs.obs ⊤ ∅))) :=
  valid_label (standard_valid der) pre

theorem derived_total {A : SSA.Std.sig.Ty} {Q : CAssn T [A]} {φ : Fx} {P : CAssn T []}
    {r : CTm T [] (.arr A) .reg}
    {ε : (SSA.Std.eff Nat).E []}
    (der : CDer (SSA.Std.specs Nat) (SSA.Std.eff Nat) (SSA.Std.ax Nat)
      (.reg .tot (.arr A ((obsA T [A] ⊤ ∅).star Q) φ) r P ε))
    (pre : mainPart h ∈ P.sat (PUnit.unit : I.env [])) :
    let init := St.init (SSA.Tree.forget (r.den (PUnit.unit : I.env [])))
    Sound init h (Machine.plus (exitPostT Q)) ∧
      ∀ g w, SepAlg.Join h g w → ¬ I.M.PoolDiverges init w ∧ ¬ I.M.PoolDeadlocks init w :=
  valid_total (standard_valid der) pre

end Silmaril.SSA.MemoryDialects.Typed
