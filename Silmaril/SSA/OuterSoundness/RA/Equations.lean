module

public import Silmaril.SSA.OuterSoundness.RA.Observations
public import Silmaril.SSA.OuterSoundness.Thms
public import Silmaril.SSA.Krishnaswami.Conc.CtxSound.Thms

/-!
# Typed rewrites on Neel Krishnaswami's standard λ_lab under release/acquire

Both flags and all pinned rules, including inner effect transfer.
The RA conclusions concern observed executions. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.OuterSoundness.RA

open Nom SepAlg Ref SSA.Std RAModelBridge
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {root : A} {m : Memory A}
  {h g : Heap A} {o : Obs} {b : Bool}

section Open
variable {Γ : Ctx sig} {l k : sig.LTy} {L : LTyR (thr A).parts Γ l}
  {P : CAssn (thr A) Γ} {r t : CTm (thr A) Γ l .reg} {γ : (model A).env Γ}

/-- The initial name set must cover the environment. -/
theorem regions (eq : CEqReg (poolEq A) L r t P) (e : Entry root m h g)
    (hp : ((h, emp), o) ∈ P.sat γ) (names : supp (𝔸 := A) γ ⊆ insert root (supp m.heap)) :
    Agreement root (startAt root (r.den γ) m) (startAt root (t.den γ) m) :=
  pool e (eq γ _ hp _ names e.known).2.2

/-- At label entry also account for names in the incoming exit. -/
theorem labels {u v : CTm (thr A) Γ l (.lab k)} {K : LTyR (thr A).parts Γ k}
    {x : (model A).lab k} (eq : CEqLab (poolEq A) L u v K) (e : Entry root m h g)
    (hp : ((h, emp), o) ∈ K.at γ x) (names : supp (𝔸 := A) γ ∪ supp x ⊆ insert root (supp m.heap)) :
    Agreement root (startAt root (u.den γ x) m) (startAt root (v.den γ x) m) :=
  pool e (eq γ x _ hp _ names e.known).2.2

/-- Discharge the two sides and every other subtree of a typed context.
The hole may own lock or thread tokens, even though the pool starts with none. -/
theorem context {J : CCtxJ (thr A) Γ l} {R : CRule → Prop}
    (eq : CDer (specs A) (eff A) (ax A) (.eqReg b L r t P))
    (ctx : CCtxDer (specs A) (eff A) (ax A) R L P J) :
    (J.eq r t).Holds (poolEq A) :=
  CCtxDer.sound_of equivariant noInvent Heap.w1 localAct specs_valid
    (fun _ d => (standard d.toCDer).valid.1) (poolEq A) (standard eq) ctx
end Open

section Closed
variable {l : sig.LTy} {L : LTyR (thr A).parts [] l} {P : CAssn (thr A) []}
  {r t : CTm (thr A) [] l .reg}

/-- Executions of closed terms have no additional input names. -/
theorem closed (eq : CDer (specs A) (eff A) (ax A) (.eqReg b L r t P))
    (e : Entry root m h g) (hp : ((h, emp), o) ∈ P.sat PUnit.unit) :
    Agreement root (startAt root (r.den PUnit.unit) m) (startAt root (t.den PUnit.unit) m) :=
  regions (standard eq) e hp ((supp_subset (t := ∅) fun _ _ => rfl).trans (Finset.empty_subset _))

variable {T : sig.Ty} {Q : CAssn (thr A) [T]} {φ : Fx} {ε : (eff A).E []}
  {a : CTm (thr A) [] (.arr T) .reg}

/-- Standard partial typing, without a restriction on the rules used. -/
theorem correct (d : CDer (specs A) (eff A) (ax A) (.reg .part (.arr T Q φ) a P ε))
    (e : Entry root m h g) (hp : ((h, emp), Obs.obs ⊤ ∅) ∈ P.sat PUnit.unit) :
    Correct root (startAt root (a.den PUnit.unit) m) g (Machine.plus (exitPost Q (Obs.obs ⊤ ∅))) :=
  valid_correct (standard d).1 e.wf e.split e.sees hp

/-- Total typing restores the top-level obligation token at exit. -/
theorem total (d : CDer (specs A) (eff A) (ax A)
    (.reg .tot (.arr T ((Ref.obsA (thr A) [T] ⊤ ∅).star Q) φ) a P ε))
    (e : Entry root m h g) (hp : ((h, emp), Obs.obs ⊤ ∅) ∈ P.sat PUnit.unit) :
    Total root (startAt root (a.den PUnit.unit) m) g (Machine.plus (exitPostT Q)) :=
  valid_total (standard d).1 e.wf e.split e.sees hp

end Closed

end SSA.OuterSoundness.RA
