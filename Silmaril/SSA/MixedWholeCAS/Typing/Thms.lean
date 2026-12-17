module

public import Silmaril.SSA.MixedWholeCAS.Rules.Thms
public import Silmaril.SSA.AtomicStageAdequacy.Pool.Defs
public import Silmaril.SSA.KrishnaswamiStageOps.Conc.SafetySound.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.SafetySound.Thms
import Silmaril.Proofs.SSA.MixedWholeCAS.Typing

public section

namespace SSA.MixedWholeCAS

open Nom SepAlg RAV RAV.Atomic Designated.RAV.Atomic Designated.Ref
open AtomicVisibility (Visible)
open AtomicVisibility.Accounting (Assignment)
open AtomicVisibility.Mixed (Fits)
open Silmaril.SSA.AtomicStageAdequacy (bare)
open scoped ProdAlg

variable {A F : Type} [DecidableEq A] [Infinite A] [Nominal A F]
  {N : sig.ThrDes} {T : ThrModel (interp A F) N} [Nonempty T.Fml] {app : F → Val A → T.Fml}
  {l : sig.LTy} {V : RA.View A} {p g m : Mem A} {o : Obs}
  {P : PostL T l} {s : Finset A} {c : T.Tr ((interp A F).lab l)}
  {pre : Set (LPart A (StW A F) T.Fml)}

/-- Initialize from a bare heap and any compatible physical frame.
The caller need only be current on the owned heap. -/
theorem valid_initial (hv : (relation T app).ValidAt P s c pre)
    (hp : (((erase p, emp), emp), o) ∈ pre) (cur : Cur V p) (j : Join p g m) :
    ∃ w : Assignment A F T.Fml ((interp A F).lab l) (gsigW A F),
      Fits (restricts (sem := (erasure A F).semUp T.sem) (app := app))
        ((erasure A F).upQ (fun _ => poolPost P o)) (fun _ => ∅) (bare F T.Fml g) w ∧
      w.cfg = (St.init (Tree.forget c), Views.init V) ∧ w.mem = m :=
  Proofs.valid_initial hv hp cur j

/-- Every reachable CAS, including in a child, sees all of its
live publications. This holds even without consecutive initial histories. -/
theorem valid_visible (hv : (relation T app).ValidAt P s c pre)
    (hp : (((erase p, emp), emp), o) ∈ pre) (cur : Cur V p) (j : Join p g m)
    {d : St A (gsigW A F) ((interp A F).lab l) × Views A} {n : Mem A}
    (path : RPoolReaches (machW A F) (St.init (Tree.forget c), Views.init V) m d n)
    {i : Thr A} {v : A × Val A × Val A}
    {κ : Val A ⊕ PUnit → Tree (thrSig A (gsigW A F)).R ((interp A F).lab l)}
    (node : d.1.tree i = some (Tree.node ⟨.inl (.inl (.inr .cas)), v⟩ κ)) :
    ∃ h, n.val v.1 = some ⟨h⟩ ∧ Visible v.1 h (d.2.view i) :=
  Proofs.valid_visible hv hp cur j path node

/-- Strong SC is exact on consecutive histories at a valid input. -/
theorem valid (hv : (relation T app).ValidAt P s c pre)
    (hp : (((erase p, emp), emp), o) ∈ pre) (cur : Cur V p) (j : Join p g m) (hc : Atomic.Chain m) :
    Exact (St.init (Tree.forget c), Views.init V) m :=
  Proofs.valid hv hp cur j hc

variable {he : ∀ (π : FinPerm A) (q : F) (v : Val A), app (π • q) (π • v) = π • app q v}
  {E : CEffAlg T} {Ax : CAx T} {Rl : Bool → SSA.Ref.CRuleD16 → Prop} {μ : Mode}
  (hRo : ¬ Rl false .roInv) (hR : ¬ Rl false .eqEffectReg) (hL : ¬ Rl false .eqEffectLab)
  {Γ : Ctx sig} {ξ : Comp Γ} {L : LTyR T.parts Γ l}
  {r : CTm T Γ ξ l .reg} {H : CAssn T Γ} {ε : E.E Γ}
  {k : sig.LTy} {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}

include hRo hR hL

omit [Nonempty T.Fml] in
/-- Region validity in Krishnaswami's earlier lockset calculus. -/
theorem lockset_reg
    (h : Lockset.Ref.CDerOn (specs T app he) E Ax Rl (.reg μ L r H ε)) :
    (relation T app).ValidReg L r H := by
  have hv := Lockset.Ref.CDerOn.reg_validIn (safety T app he) hRo hR hL h
  cases μ <;> exact hv

omit [Nonempty T.Fml] in
/-- Label validity in the lockset calculus. -/
theorem lockset_lab
    (h : Lockset.Ref.CDerOn (specs T app he) E Ax Rl (.lab μ L t M)) :
    (relation T app).ValidLab L t M := by
  have hv := Lockset.Ref.CDerOn.lab_validIn (safety T app he) hRo hR hL h
  cases μ <;> exact hv

omit [Nonempty T.Fml] in
/-- Region validity with the released run-order rules. -/
theorem reg_valid
    (h : RunOrder.Ref.CDerOn (specs T app he) E Ax Rl (.reg μ L r H ε)) :
    (relation T app).ValidReg L r H := by
  have hv := RunOrder.Ref.CDerOn.reg_validIn (safety T app he) hRo hR hL h
  cases μ <;> exact hv

omit [Nonempty T.Fml] in
/-- Label validity with the released run-order rules. -/
theorem lab_valid
    (h : RunOrder.Ref.CDerOn (specs T app he) E Ax Rl (.lab μ L t M)) :
    (relation T app).ValidLab L t M := by
  have hv := RunOrder.Ref.CDerOn.lab_validIn (safety T app he) hRo hR hL h
  cases μ <;> exact hv

/-- Strong SC for any typed region, including forks, joins and loops. -/
theorem region (h : RunOrder.Ref.CDerOn (specs T app he) E Ax Rl (.reg μ L r H ε))
    (γ : (interp A F).env Γ) (hp : (((erase p, emp), emp), o) ∈ H.sat γ)
    (cur : Cur V p) (j : Join p g m) (hc : Atomic.Chain m) :
    Exact (St.init (Tree.forget (r.den γ)), Views.init V) m :=
  valid (reg_valid hRo hR hL h γ) hp cur j hc

/-- The same result at every input of a typed label. -/
theorem label (h : RunOrder.Ref.CDerOn (specs T app he) E Ax Rl (.lab μ L t M))
    (γ : (interp A F).env Γ) (e : (interp A F).lab k) (hp : (((erase p, emp), emp), o) ∈ M.at γ e)
    (cur : Cur V p) (j : Join p g m) (hc : Atomic.Chain m) :
    Exact (St.init (Tree.forget (t.den γ e)), Views.init V) m :=
  valid (lab_valid hRo hR hL h γ e) hp cur j hc

end SSA.MixedWholeCAS
