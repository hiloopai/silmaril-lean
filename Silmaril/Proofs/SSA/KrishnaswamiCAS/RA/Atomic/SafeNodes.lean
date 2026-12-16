module

public import Silmaril.SSA.Krishnaswami9BA.RA.Atomic.Safe.Thms
public import Silmaril.SSA.Krishnaswami.Thread.SafeLaws.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/SafeNodes.lean
   Revision bed92cca65c5cd18f093585f182c6932944f0ddc. See docs/ssa/ssa-v2/krishnaswami-cas.md. -/

public section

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
theorem proof_xOld_thread (t : ThrKind) (v : (thrSigF 𝔸 Fml S).Arg (.inr t))
    (κ : (thrSigF 𝔸 Fml S).R ⟨.inr t, v⟩ → Tree (thrSigF 𝔸 Fml S).R X) :
    XOld E (Tree.node (⟨.inr t, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) := fun k v' κ' e => by
  have h := Tree.node_kind_eq e
  cases h

/-- A clause of `RSafeDF` for another kind of node holds of a node. -/
local macro "other_node" : tactic =>
  `(tactic| (intros; first
      | (have h := Tree.node_kind_eq ‹Tree.node _ _ = Tree.node _ _›; cases h; done)
      | exact (Tree.ret_ne_node _ _ _ (Eq.symm ‹Tree.node _ _ = Tree.ret _›)).elim))

theorem proof_rSafeX_stop
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .stop, PUnit.unit⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hV : supp (𝔸 := 𝔸) V ⊆ D) (hm : (V, p) ∈ Sp D) :
    RSafeX MR semR E Q Sp D V
      (Tree.node (⟨.inr .stop, PUnit.unit⟩ : (thrSigF 𝔸 Fml S).Act) κ) p := by
  refine RSafeX.fold (RSafeXF.of_old ?_ (proof_xOld_thread _ _ κ))
  constructor <;> try other_node
  · exact hs
  · exact hV
  · exact fun _ _ => hm

theorem proof_rSafeX_fork {P Qf : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hV : supp (𝔸 := 𝔸) V ⊆ D) (hP : RPrecise semR P) {pc pp : Part 𝔸 Mem Fml}
    (hpc : pc ∈ semR P V) (hj : Join pc pp p)
    (h : ∀ a ∉ D,
      RSafeX MR semR E (fun _ => ∅) (stopPost semR Qf) (insert a D) V (κ (Sum.inr PUnit.unit)) pc ∧
      ∀ pp', Join pp (hdl Mem a Qf) pp' →
        RSafeX MR semR E Q Sp (insert a D) V (κ (Sum.inl a)) pp') :
    RSafeX MR semR E Q Sp D V
      (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 Fml S).Act) κ) p := by
  refine RSafeX.fold (RSafeXF.of_old ?_ (proof_xOld_thread _ _ κ))
  constructor <;> try other_node
  · exact hs
  · exact hV
  · intro P' Qf' κ' e
    obtain ⟨hv, rfl⟩ := Tree.node_mk_inj e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show ((P, Qf) : Fml × Fml) = (P', Qf') from hv)
    exact ⟨hP, pc, pp, hpc, hj, h⟩

theorem proof_rSafeX_join {a : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .join, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .join, a⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hV : supp (𝔸 := 𝔸) V ⊆ D) {Qf : Fml} {p₀ : Part 𝔸 Mem Fml} (hj : Join p₀ (hdl Mem a Qf) p)
    (h : ∀ (Va : RA.View 𝔸), ∀ pq ∈ semR Qf Va, ∀ p', Join p₀ pq p' →
      RSafeX MR semR E Q Sp (D ∪ supp pq ∪ supp Va) (V ⊔ Va) (κ PUnit.unit) p') :
    RSafeX MR semR E Q Sp D V (Tree.node (⟨.inr .join, a⟩ : (thrSigF 𝔸 Fml S).Act) κ) p := by
  refine RSafeX.fold (RSafeXF.of_old ?_ (proof_xOld_thread _ _ κ))
  constructor <;> try other_node
  · exact hs
  · exact hV
  · intro a' κ' e
    obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj e
    exact ⟨Qf, p₀, hj, h⟩

theorem proof_rSafeX_detach {a : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .detach, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .detach, a⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hV : supp (𝔸 := 𝔸) V ⊆ D) {Qf : Fml} {p₀ : Part 𝔸 Mem Fml} (hj : Join p₀ (hdl Mem a Qf) p)
    (he : ∀ (Va : RA.View 𝔸), ∀ pq ∈ semR Qf Va, pq = emp)
    (h : RSafeX MR semR E Q Sp D V (κ PUnit.unit) p₀) :
    RSafeX MR semR E Q Sp D V (Tree.node (⟨.inr .detach, a⟩ : (thrSigF 𝔸 Fml S).Act) κ) p := by
  refine RSafeX.fold (RSafeXF.of_old ?_ (proof_xOld_thread _ _ κ))
  constructor <;> try other_node
  · exact hs
  · exact hV
  · intro a' κ' e
    obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj e
    exact ⟨Qf, p₀, hj, he, h⟩

theorem proof_rSafeX_newlock {Rf : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .newlock, Rf⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .newlock, Rf⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hV : supp (𝔸 := 𝔸) V ⊆ D) (hP : RPrecise semR Rf) {pR p₀ : Part 𝔸 Mem Fml}
    (hm : pR ∈ semR Rf V) (hj : Join pR p₀ p)
    (h : ∀ ℓ ∉ D, ∀ p', Join p₀ (cell Mem ℓ (LCell.full false Rf)) p' →
      RSafeX MR semR E Q Sp (insert ℓ D) V (κ ℓ) p') :
    RSafeX MR semR E Q Sp D V (Tree.node (⟨.inr .newlock, Rf⟩ : (thrSigF 𝔸 Fml S).Act) κ) p := by
  refine RSafeX.fold (RSafeXF.of_old ?_ (proof_xOld_thread _ _ κ))
  constructor <;> try other_node
  · exact hs
  · exact hV
  · intro Rf' κ' e
    obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj e
    exact ⟨hP, pR, p₀, hm, hj, h⟩

theorem proof_rSafeX_acquire {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .acquire, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hV : supp (𝔸 := 𝔸) V ⊆ D) {cl : LCell Fml} {p₀ : Part 𝔸 Mem Fml} (hh : cl.held = false)
    (hj : Join p₀ (cell Mem ℓ cl) p)
    (h : ∀ (Vl : RA.View 𝔸), ∀ pR ∈ semR cl.fml Vl, ∀ p₁ p',
      Join p₀ (cell Mem ℓ (cl.setHeld true)) p₁ → Join p₁ pR p' →
        RSafeX MR semR E Q Sp (D ∪ supp pR ∪ supp Vl) (V ⊔ Vl) (κ PUnit.unit) p') :
    RSafeX MR semR E Q Sp D V (Tree.node (⟨.inr .acquire, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ) p := by
  refine RSafeX.fold (RSafeXF.of_old ?_ (proof_xOld_thread _ _ κ))
  constructor <;> try other_node
  · exact hs
  · exact hV
  · intro ℓ' κ' e
    obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj e
    exact ⟨cl, p₀, hh, hj, h⟩

theorem proof_rSafeX_release {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .release, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .release, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hV : supp (𝔸 := 𝔸) V ⊆ D) {cl : LCell Fml} {p₀ pR p₁ : Part 𝔸 Mem Fml}
    (hh : cl.held = true) (hP : RPrecise semR cl.fml) (hj : Join p₀ (cell Mem ℓ cl) p)
    (hm : pR ∈ semR cl.fml V) (hj' : Join pR p₁ p₀)
    (h : ∀ p', Join p₁ (cell Mem ℓ (cl.setHeld false)) p' →
      RSafeX MR semR E Q Sp D V (κ PUnit.unit) p') :
    RSafeX MR semR E Q Sp D V (Tree.node (⟨.inr .release, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ) p := by
  refine RSafeX.fold (RSafeXF.of_old ?_ (proof_xOld_thread _ _ κ))
  constructor <;> try other_node
  · exact hs
  · exact hV
  · intro ℓ' κ' e
    obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj e
    exact ⟨cl, p₀, pR, p₁, hh, hP, hj, hm, hj', h⟩

theorem proof_rSafeX_destroy {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .destroy, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .destroy, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hV : supp (𝔸 := 𝔸) V ⊆ D) {Rf : Fml} {p₀ : Part 𝔸 Mem Fml}
    (hj : Join p₀ (cell Mem ℓ (LCell.full false Rf)) p)
    (h : ∀ (Vl : RA.View 𝔸), ∀ pR ∈ semR Rf Vl, ∀ p', Join p₀ pR p' →
      RSafeX MR semR E Q Sp (D ∪ supp pR ∪ supp Vl) (V ⊔ Vl) (κ PUnit.unit) p') :
    RSafeX MR semR E Q Sp D V (Tree.node (⟨.inr .destroy, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ) p := by
  refine RSafeX.fold (RSafeXF.of_old ?_ (proof_xOld_thread _ _ κ))
  constructor <;> try other_node
  · exact hs
  · exact hV
  · intro ℓ' κ' e
    obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj e
    exact ⟨Rf, p₀, hj, h⟩

end Nodes

end RAV

end SSA
