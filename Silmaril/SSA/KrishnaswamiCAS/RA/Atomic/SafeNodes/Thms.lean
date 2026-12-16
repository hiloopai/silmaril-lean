module

public import Silmaril.SSA.Krishnaswami9BA.RA.Atomic.Safe.Thms
public import Silmaril.SSA.Krishnaswami.Thread.SafeLaws.Thms
import Silmaril.Proofs.SSA.KrishnaswamiCAS.RA.Atomic.SafeNodes

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/SafeNodes.lean
   Revision bed92cca65c5cd18f093585f182c6932944f0ddc. See docs/ssa/ssa-v2/krishnaswami-cas.md. -/

/-!
# The thread nodes, for RA-safety with clauses (notes/concurrent/ra/cas.md 5.2)

One lemma for each thread node: the node is RA-safe, for any family of clauses, if the clause of
step 1 for it holds of RA-safety of its subtrees.  A thread node is of no kind of the machine, so it
is old for every family (`xOld_thread`), and has the clauses of step 1 (`RSafeXF.of_old`).  They
are the lemmas `rSafeD_stop` … `rSafeD_destroy` of `RA/SafetyThread.lean`, with `RSafeX MR semR E`
in the place of `RSafeD MR semR`.

* `xOld_thread`: a thread node is not a node of a kind with a clause.
* `rSafeX_stop`, `rSafeX_fork`, `rSafeX_join`, `rSafeX_detach`, `rSafeX_newlock`,
  `rSafeX_acquire`, `rSafeX_release`, `rSafeX_destroy`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

section Nodes

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]
  {MR : Machine 𝔸 (S.withView 𝔸) Mem} {Fml : Type} [Nominal 𝔸 Fml] {semR : RSem 𝔸 Mem Fml}
  {E : XFam 𝔸 S Mem Fml}
  {X : Type} [Nominal 𝔸 X] {Q : RPostQ 𝔸 Mem Fml X} {Sp : RPostS 𝔸 Mem Fml} {D : Finset 𝔸}
  {V : RA.View 𝔸} {p : Part 𝔸 Mem Fml}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- A thread node is not a node of a kind with a clause. -/
theorem xOld_thread (t : ThrKind) (v : (thrSigF 𝔸 Fml S).Arg (.inr t))
    (κ : (thrSigF 𝔸 Fml S).R ⟨.inr t, v⟩ → Tree (thrSigF 𝔸 Fml S).R X) :
    XOld E (Tree.node (⟨.inr t, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) :=
  proof_xOld_thread t v κ

/-- `stop` is RA-safe if the view and the part are in the second postcondition. -/
theorem rSafeX_stop
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .stop, PUnit.unit⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hV : supp (𝔸 := 𝔸) V ⊆ D) (hm : (V, p) ∈ Sp D) :
    RSafeX MR semR E Q Sp D V
      (Tree.node (⟨.inr .stop, PUnit.unit⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  proof_rSafeX_stop hs hV hm

/-- `fork[P, Q]` is RA-safe if its clause holds. -/
theorem rSafeX_fork {P Qf : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hV : supp (𝔸 := 𝔸) V ⊆ D) (hP : RPrecise semR P) {pc pp : Part 𝔸 Mem Fml}
    (hpc : pc ∈ semR P V) (hj : Join pc pp p)
    (h : ∀ a ∉ D,
      RSafeX MR semR E (fun _ => ∅) (stopPost semR Qf) (insert a D) V (κ (Sum.inr PUnit.unit)) pc ∧
      ∀ pp', Join pp (hdl Mem a Qf) pp' →
        RSafeX MR semR E Q Sp (insert a D) V (κ (Sum.inl a)) pp') :
    RSafeX MR semR E Q Sp D V
      (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  proof_rSafeX_fork hs hV hP hpc hj h

/-- `join a` is RA-safe if its clause holds. -/
theorem rSafeX_join {a : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .join, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .join, a⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hV : supp (𝔸 := 𝔸) V ⊆ D) {Qf : Fml} {p₀ : Part 𝔸 Mem Fml} (hj : Join p₀ (hdl Mem a Qf) p)
    (h : ∀ (Va : RA.View 𝔸), ∀ pq ∈ semR Qf Va, ∀ p', Join p₀ pq p' →
      RSafeX MR semR E Q Sp (D ∪ supp pq ∪ supp Va) (V ⊔ Va) (κ PUnit.unit) p') :
    RSafeX MR semR E Q Sp D V (Tree.node (⟨.inr .join, a⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  proof_rSafeX_join hs hV hj h

/-- `detach a` is RA-safe if its clause holds. -/
theorem rSafeX_detach {a : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .detach, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .detach, a⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hV : supp (𝔸 := 𝔸) V ⊆ D) {Qf : Fml} {p₀ : Part 𝔸 Mem Fml} (hj : Join p₀ (hdl Mem a Qf) p)
    (he : ∀ (Va : RA.View 𝔸), ∀ pq ∈ semR Qf Va, pq = emp)
    (h : RSafeX MR semR E Q Sp D V (κ PUnit.unit) p₀) :
    RSafeX MR semR E Q Sp D V (Tree.node (⟨.inr .detach, a⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  proof_rSafeX_detach hs hV hj he h

/-- `newlock[R]` is RA-safe if its clause holds. -/
theorem rSafeX_newlock {Rf : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .newlock, Rf⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .newlock, Rf⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hV : supp (𝔸 := 𝔸) V ⊆ D) (hP : RPrecise semR Rf) {pR p₀ : Part 𝔸 Mem Fml}
    (hm : pR ∈ semR Rf V) (hj : Join pR p₀ p)
    (h : ∀ ℓ ∉ D, ∀ p', Join p₀ (cell Mem ℓ (LCell.full false Rf)) p' →
      RSafeX MR semR E Q Sp (insert ℓ D) V (κ ℓ) p') :
    RSafeX MR semR E Q Sp D V (Tree.node (⟨.inr .newlock, Rf⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  proof_rSafeX_newlock hs hV hP hm hj h

/-- `acquire ℓ` is RA-safe if its clause holds. -/
theorem rSafeX_acquire {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .acquire, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hV : supp (𝔸 := 𝔸) V ⊆ D) {cl : LCell Fml} {p₀ : Part 𝔸 Mem Fml} (hh : cl.held = false)
    (hj : Join p₀ (cell Mem ℓ cl) p)
    (h : ∀ (Vl : RA.View 𝔸), ∀ pR ∈ semR cl.fml Vl, ∀ p₁ p',
      Join p₀ (cell Mem ℓ (cl.setHeld true)) p₁ → Join p₁ pR p' →
        RSafeX MR semR E Q Sp (D ∪ supp pR ∪ supp Vl) (V ⊔ Vl) (κ PUnit.unit) p') :
    RSafeX MR semR E Q Sp D V (Tree.node (⟨.inr .acquire, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  proof_rSafeX_acquire hs hV hh hj h

/-- `release ℓ` is RA-safe if its clause holds. -/
theorem rSafeX_release {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .release, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .release, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hV : supp (𝔸 := 𝔸) V ⊆ D) {cl : LCell Fml} {p₀ pR p₁ : Part 𝔸 Mem Fml}
    (hh : cl.held = true) (hP : RPrecise semR cl.fml) (hj : Join p₀ (cell Mem ℓ cl) p)
    (hm : pR ∈ semR cl.fml V) (hj' : Join pR p₁ p₀)
    (h : ∀ p', Join p₁ (cell Mem ℓ (cl.setHeld false)) p' →
      RSafeX MR semR E Q Sp D V (κ PUnit.unit) p') :
    RSafeX MR semR E Q Sp D V (Tree.node (⟨.inr .release, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  proof_rSafeX_release hs hV hh hP hj hm hj' h

/-- `destroy ℓ` is RA-safe if its clause holds. -/
theorem rSafeX_destroy {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .destroy, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .destroy, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hV : supp (𝔸 := 𝔸) V ⊆ D) {Rf : Fml} {p₀ : Part 𝔸 Mem Fml}
    (hj : Join p₀ (cell Mem ℓ (LCell.full false Rf)) p)
    (h : ∀ (Vl : RA.View 𝔸), ∀ pR ∈ semR Rf Vl, ∀ p', Join p₀ pR p' →
      RSafeX MR semR E Q Sp (D ∪ supp pR ∪ supp Vl) (V ⊔ Vl) (κ PUnit.unit) p') :
    RSafeX MR semR E Q Sp D V (Tree.node (⟨.inr .destroy, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  proof_rSafeX_destroy hs hV hj h

end Nodes

end RAV

end SSA
