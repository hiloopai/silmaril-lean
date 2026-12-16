module

public import Silmaril.SSA.KrishnaswamiCAS.RA.SafetyRel.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.Thread.Thms
import Silmaril.Proofs.SSA.KrishnaswamiCAS.RA.SafetyThread

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafetyThread.lean
   Revision bed92cca65c5cd18f093585f182c6932944f0ddc. See docs/ssa/ssa-v2/krishnaswami-cas.md. -/

/-!
# The clauses of threads and locks, for RA-safety (notes/concurrent/safety.md 4.4, ra/cas.md 5.2)

The clause of each of the seven thread formers (`Conc/SafetyNode.lean`) for the safety relation of
RA in the partial mode (`raPart R T`, `RA/SafetyRel.lean`).  Each is proved from the clause of
RA-safety for its node (`RSafeDF`, `RA/Safe.lean`): none uses SC safety, or the comparison of
RA-safety with it.

The proofs are those of `Conc/Thread.lean` with a view.  The holding is a view and an RA part; the
assertion is about the erasure of the part.  So the RA part is split over the SC split of its
erasure (`Over.eraseP_split`), a side whose erasure is a token is that token, the view stays
current for each side, and a part that arrives at a view (`join`, `acquire`, `destroy`) is current
at the join of the two views.

* `RAV.rSafeD_stop`, `rSafeD_fork`, `rSafeD_join`, `rSafeD_detach`, `rSafeD_newlock`,
  `rSafeD_acquire`, `rSafeD_release`, `rSafeD_destroy`: a node is RA-safe if its clause holds.
* `Kn.split`: a known holding whose erasure is a product is a product of two known holdings over
  the factors.
* `raPart_fork`, `raPart_join`, `raPart_detach`, `raPart_newlock`, `raPart_acquire`,
  `raPart_release`, `raPart_destroy`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

/-! ## One rule for each thread node -/

section Nodes

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]
  {MR : Machine 𝔸 (S.withView 𝔸) Mem} {Fml : Type} [Nominal 𝔸 Fml] {semR : RSem 𝔸 Mem Fml}
  {X : Type} [Nominal 𝔸 X] {Q : RPostQ 𝔸 Mem Fml X} {Sp : RPostS 𝔸 Mem Fml} {D : Finset 𝔸}
  {V : RA.View 𝔸} {p : Part 𝔸 Mem Fml}

/-- `stop` is RA-safe if the view and the part are in the second postcondition. -/
theorem rSafeD_stop
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .stop, PUnit.unit⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hV : supp (𝔸 := 𝔸) V ⊆ D) (hm : (V, p) ∈ Sp D) :
    RSafeD MR semR Q Sp D V
      (Tree.node (⟨.inr .stop, PUnit.unit⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  proof_rSafeD_stop hs hV hm

/-- `fork[P, Q]` is RA-safe if its clause holds. -/
theorem rSafeD_fork {P Qf : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hV : supp (𝔸 := 𝔸) V ⊆ D) (hP : RPrecise semR P) {pc pp : Part 𝔸 Mem Fml}
    (hpc : pc ∈ semR P V) (hj : Join pc pp p)
    (h : ∀ a ∉ D,
      RSafeD MR semR (fun _ => ∅) (stopPost semR Qf) (insert a D) V (κ (Sum.inr PUnit.unit)) pc ∧
      ∀ pp', Join pp (hdl Mem a Qf) pp' →
        RSafeD MR semR Q Sp (insert a D) V (κ (Sum.inl a)) pp') :
    RSafeD MR semR Q Sp D V
      (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  proof_rSafeD_fork hs hV hP hpc hj h

/-- `join a` is RA-safe if its clause holds. -/
theorem rSafeD_join {a : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .join, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .join, a⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hV : supp (𝔸 := 𝔸) V ⊆ D) {Qf : Fml} {p₀ : Part 𝔸 Mem Fml} (hj : Join p₀ (hdl Mem a Qf) p)
    (h : ∀ (Va : RA.View 𝔸), ∀ pq ∈ semR Qf Va, ∀ p', Join p₀ pq p' →
      RSafeD MR semR Q Sp (D ∪ supp pq ∪ supp Va) (V ⊔ Va) (κ PUnit.unit) p') :
    RSafeD MR semR Q Sp D V (Tree.node (⟨.inr .join, a⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  proof_rSafeD_join hs hV hj h

/-- `detach a` is RA-safe if its clause holds. -/
theorem rSafeD_detach {a : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .detach, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .detach, a⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hV : supp (𝔸 := 𝔸) V ⊆ D) {Qf : Fml} {p₀ : Part 𝔸 Mem Fml} (hj : Join p₀ (hdl Mem a Qf) p)
    (he : ∀ (Va : RA.View 𝔸), ∀ pq ∈ semR Qf Va, pq = emp)
    (h : RSafeD MR semR Q Sp D V (κ PUnit.unit) p₀) :
    RSafeD MR semR Q Sp D V (Tree.node (⟨.inr .detach, a⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  proof_rSafeD_detach hs hV hj he h

/-- `newlock[R]` is RA-safe if its clause holds. -/
theorem rSafeD_newlock {Rf : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .newlock, Rf⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .newlock, Rf⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hV : supp (𝔸 := 𝔸) V ⊆ D) (hP : RPrecise semR Rf) {pR p₀ : Part 𝔸 Mem Fml}
    (hm : pR ∈ semR Rf V) (hj : Join pR p₀ p)
    (h : ∀ ℓ ∉ D, ∀ p', Join p₀ (cell Mem ℓ (LCell.full false Rf)) p' →
      RSafeD MR semR Q Sp (insert ℓ D) V (κ ℓ) p') :
    RSafeD MR semR Q Sp D V (Tree.node (⟨.inr .newlock, Rf⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  proof_rSafeD_newlock hs hV hP hm hj h

/-- `acquire ℓ` is RA-safe if its clause holds. -/
theorem rSafeD_acquire {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .acquire, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hV : supp (𝔸 := 𝔸) V ⊆ D) {cl : LCell Fml} {p₀ : Part 𝔸 Mem Fml} (hh : cl.held = false)
    (hj : Join p₀ (cell Mem ℓ cl) p)
    (h : ∀ (Vl : RA.View 𝔸), ∀ pR ∈ semR cl.fml Vl, ∀ p₁ p',
      Join p₀ (cell Mem ℓ (cl.setHeld true)) p₁ → Join p₁ pR p' →
        RSafeD MR semR Q Sp (D ∪ supp pR ∪ supp Vl) (V ⊔ Vl) (κ PUnit.unit) p') :
    RSafeD MR semR Q Sp D V (Tree.node (⟨.inr .acquire, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  proof_rSafeD_acquire hs hV hh hj h

/-- `release ℓ` is RA-safe if its clause holds. -/
theorem rSafeD_release {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .release, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .release, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hV : supp (𝔸 := 𝔸) V ⊆ D) {cl : LCell Fml} {p₀ pR p₁ : Part 𝔸 Mem Fml}
    (hh : cl.held = true) (hP : RPrecise semR cl.fml) (hj : Join p₀ (cell Mem ℓ cl) p)
    (hm : pR ∈ semR cl.fml V) (hj' : Join pR p₁ p₀)
    (h : ∀ p', Join p₁ (cell Mem ℓ (cl.setHeld false)) p' →
      RSafeD MR semR Q Sp D V (κ PUnit.unit) p') :
    RSafeD MR semR Q Sp D V (Tree.node (⟨.inr .release, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  proof_rSafeD_release hs hV hh hP hj hm hj' h

/-- `destroy ℓ` is RA-safe if its clause holds. -/
theorem rSafeD_destroy {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .destroy, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .destroy, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hV : supp (𝔸 := 𝔸) V ⊆ D) {Rf : Fml} {p₀ : Part 𝔸 Mem Fml}
    (hj : Join p₀ (cell Mem ℓ (LCell.full false Rf)) p)
    (h : ∀ (Vl : RA.View 𝔸), ∀ pR ∈ semR Rf Vl, ∀ p', Join p₀ pR p' →
      RSafeD MR semR Q Sp (D ∪ supp pR ∪ supp Vl) (V ⊔ Vl) (κ PUnit.unit) p') :
    RSafeD MR semR Q Sp D V (Tree.node (⟨.inr .destroy, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  proof_rSafeD_destroy hs hV hj h

end Nodes

end RAV

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Mem : Type} [NomSepAlg 𝔸 Mem] {R : RAV.Over I.Mt Mem} {T : ThrModelD16 I}

section Rules

/-- (W1) for RA parts: the names of a join. -/
theorem rpsupp (R : RAV.Over I.Mt Mem) {a b c : Part 𝔸 Mem T.Fml} (h : Join a b c) :
    supp (𝔸 := 𝔸) c = supp a ∪ supp b :=
  proof_rpsupp R h

/-- A cell of an RA part has the same names held or not. -/
theorem supp_rcell_setHeld (ℓ : 𝔸) (cl : LCell T.Fml) (b : Bool) :
    supp (𝔸 := 𝔸) (cell Mem ℓ (cl.setHeld b)) = supp (cell Mem ℓ cl) :=
  proof_supp_rcell_setHeld ℓ cl b

/-- A known part whose erasure is a product is a product of two parts over the factors.  The view
is current for each, and the names of each are known. -/
theorem Kn.split {V : RA.View 𝔸} {D : Finset 𝔸} {r : Part 𝔸 Mem T.Fml} {h₁ h₂ : Part 𝔸 W T.Fml}
    (hc : R.Cur V r.1) (hr : supp (𝔸 := 𝔸) r ⊆ D) (hj : Join h₁ h₂ (R.eraseP r)) :
    ∃ r₁ r₂ : Part 𝔸 Mem T.Fml, Join r₁ r₂ r ∧ R.eraseP r₁ = h₁ ∧ R.eraseP r₂ = h₂ ∧
      R.Cur V r₁.1 ∧ R.Cur V r₂.1 ∧ supp (𝔸 := 𝔸) r₁ ⊆ D ∧ supp (𝔸 := 𝔸) r₂ ⊆ D :=
  Kn.proof_split hc hr hj

/-- The clause of `fork`, in the partial mode.  The part of `P` goes to the child, at the view of
the parent; the child ends with a part of `Q` at the view at which it stops.  The parent keeps the
frame and gets the handle. -/
theorem raPart_fork : (raPart R T).Fork :=
  proof_raPart_fork

/-- The clause of `join`, in the partial mode.  The handle is given up, and the part that the
child ended with arrives, at the view at which it stopped: the thread goes on at the join of the
two views. -/
theorem raPart_join : (raPart R T).Join :=
  proof_raPart_join

/-- The clause of `detach`.  The handle of a thread that ends with nothing is given up. -/
theorem raPart_detach : (raPart R T).Detach :=
  proof_raPart_detach

/-- The clause of `newlock`.  The part of `R` goes into the lock, at the view of the thread, and
the thread gets the whole of the lock. -/
theorem raPart_newlock {tot : Prop} : (raPart R T).Newlock tot :=
  proof_raPart_newlock

/-- The clause of `acquire`.  The fraction of the thread becomes a `held`, and the part of the
lock arrives, at the view at which it was released: the thread goes on at the join of the two
views.  The lockset of the `obs` gets the level of `R`. -/
theorem raPart_acquire {tot : Prop} : (raPart R T).Acquire tot :=
  proof_raPart_acquire

/-- The clause of `release`.  The part of `R` goes back, at the view of the thread, and the `held`
becomes a fraction again.  The lockset of the `obs` loses the level of `R`. -/
theorem raPart_release {tot : Prop} : (raPart R T).Release tot :=
  proof_raPart_release

/-- The clause of `destroy`.  A thread that has the whole lock, not held, takes what is in it, at
the view at which it was released. -/
theorem raPart_destroy : (raPart R T).Destroy :=
  proof_raPart_destroy

end Rules

end Ref

end SSA
