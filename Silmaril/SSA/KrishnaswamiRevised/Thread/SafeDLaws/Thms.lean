module

public import Silmaril.SSA.Krishnaswami.Thread.SafeDLaws.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.Parts.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.SafeDLaws

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/SafeDLaws.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [Nominal 𝔸 X] {Y : Type u} [Nominal 𝔸 Y]

/-! ## One rule for each kind of tree -/

section Nodes

variable {R : SafeRelD 𝔸 S W Fml X} {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {p : Part 𝔸 W Fml}

/-- The clauses for `ret x`. -/
theorem safeDF_retRev {x : X}
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)) (hm : (x, p) ∈ Q D) :
    M.SafeDFRev sem R Q Sp D (Tree.ret x) p :=
  proof_safeDF_retRev hx hm

/-- The clauses for `⊥`. -/
theorem safeDF_botRev : M.SafeDFRev sem R Q Sp D (⊥ : Tree (thrSigF 𝔸 Fml S).R X) p :=
  proof_safeDF_botRev

/-- One unfolding of an action of the model. -/
theorem safeDF_baseRev {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (h : ∀ g w, Join p.1 g w → M.step ⟨k, v⟩ w ≠ none ∧
      ∀ B b w', M.ActStep ⟨k, v⟩ w B b w' → Disjoint B D →
        ∃ h', Join h' g w' ∧ R Q Sp (D ∪ supp w ∪ supp (b, w')) (κ b) (h', p.2)) :
    M.SafeDFRev sem R Q Sp D (Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  proof_safeDF_baseRev hs h

/-- One unfolding of `stop`. -/
theorem safeDF_stopRev
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .stop, PUnit.unit⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hm : p ∈ Sp D) :
    M.SafeDFRev sem R Q Sp D
      (Tree.node (⟨.inr .stop, PUnit.unit⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  proof_safeDF_stopRev hs hm

/-- One unfolding of `fork[P, Q]`. -/
theorem safeDF_forkRev {P Qf : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hP : Precise sem P) {pc pp : Part 𝔸 W Fml} (hpc : pc ∈ sem P) (hj : Join pc pp p)
    (h : ∀ a ∉ D,
      R (fun _ => ∅) (fun _ => sem Qf) (insert a D) (κ (Sum.inr PUnit.unit)) pc ∧
      ∀ pp', Join pp (hdl W a Qf) pp' → R Q Sp (insert a D) (κ (Sum.inl a)) pp') :
    M.SafeDFRev sem R Q Sp D
      (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  proof_safeDF_forkRev hs hP hpc hj h

/-- One unfolding of `join a`. -/
theorem safeDF_joinRev {a : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .join, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .join, a⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    {Qf : Fml} {p₀ : Part 𝔸 W Fml} (hj : Join p₀ (hdl W a Qf) p)
    (h : ∀ pq ∈ sem Qf, ∀ p', Join p₀ pq p' → R Q Sp (D ∪ supp pq) (κ PUnit.unit) p') :
    M.SafeDFRev sem R Q Sp D (Tree.node (⟨.inr .join, a⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  proof_safeDF_joinRev hs hj h

/-- One unfolding of `detach a`. -/
theorem safeDF_detachRev {a : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .detach, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .detach, a⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    {Qf : Fml} {p₀ : Part 𝔸 W Fml} (hj : Join p₀ (hdl W a Qf) p)
    (he : ∀ pq ∈ sem Qf, pq = emp) (h : R Q Sp D (κ PUnit.unit) p₀) :
    M.SafeDFRev sem R Q Sp D (Tree.node (⟨.inr .detach, a⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  proof_safeDF_detachRev hs hj he h

/-- One unfolding of `newlock[R]`. -/
theorem safeDF_newlockRev {Rf : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .newlock, Rf⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .newlock, Rf⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hP : Precise sem Rf) {pR p₀ : Part 𝔸 W Fml} (hm : pR ∈ sem Rf) (hj : Join pR p₀ p)
    (h : ∀ ℓ ∉ D, ∀ p', Join p₀ (cell W ℓ (LCell.full false Rf)) p' →
      R Q Sp (insert ℓ D) (κ ℓ) p') :
    M.SafeDFRev sem R Q Sp D
      (Tree.node (⟨.inr .newlock, Rf⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  proof_safeDF_newlockRev hs hP hm hj h

/-- One unfolding of `acquire ℓ`. -/
theorem safeDF_acquireRev {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .acquire, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    {cl : LCell Fml} {p₀ : Part 𝔸 W Fml} (hh : cl.held = false)
    (hj : Join p₀ (cell W ℓ cl) p)
    (h : ∀ pR ∈ sem cl.fml, ∀ p₁ p', Join p₀ (cell W ℓ (cl.setHeld true)) p₁ → Join p₁ pR p' →
      R Q Sp (D ∪ supp pR) (κ PUnit.unit) p') :
    M.SafeDFRev sem R Q Sp D (Tree.node (⟨.inr .acquire, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  proof_safeDF_acquireRev hs hh hj h

/-- One unfolding of `release ℓ`. -/
theorem safeDF_releaseRev {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .release, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .release, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    {cl : LCell Fml} {p₀ pR p₁ : Part 𝔸 W Fml} (hh : cl.held = true) (hpr : Precise sem cl.fml)
    (hj : Join p₀ (cell W ℓ cl) p) (hm : pR ∈ sem cl.fml) (hj' : Join pR p₁ p₀)
    (h : ∀ p', Join p₁ (cell W ℓ (cl.setHeld false)) p' → R Q Sp D (κ PUnit.unit) p') :
    M.SafeDFRev sem R Q Sp D (Tree.node (⟨.inr .release, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  proof_safeDF_releaseRev hs hh hpr hj hm hj' h

/-- One unfolding of `destroy ℓ`. -/
theorem safeDF_destroyRev {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .destroy, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .destroy, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    {Rf : Fml} {p₀ : Part 𝔸 W Fml} (hj : Join p₀ (cell W ℓ (LCell.full false Rf)) p)
    (h : ∀ pR ∈ sem Rf, ∀ p', Join p₀ pR p' → R Q Sp (D ∪ supp pR) (κ PUnit.unit) p') :
    M.SafeDFRev sem R Q Sp D (Tree.node (⟨.inr .destroy, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  proof_safeDF_destroyRev hs hj h

/-- `ret x` is safe with a part of the postcondition. -/
theorem safeD_retRev {x : X}
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)) (hm : (x, p) ∈ Q D) :
    M.SafeDRev sem Q Sp D (Tree.ret x) p :=
  proof_safeD_retRev hx hm

/-- `⊥` is safe. -/
theorem safeD_botRev (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)) (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml))
    (D : Finset 𝔸) (p : Part 𝔸 W Fml) :
    M.SafeDRev sem Q Sp D (⊥ : Tree (thrSigF 𝔸 Fml S).R X) p :=
  SafeDRev.fold safeDF_botRev

/-- An action of the model is safe if its clause holds. -/
theorem safeD_baseRev {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (h : ∀ g w, Join p.1 g w → M.step ⟨k, v⟩ w ≠ none ∧
      ∀ B b w', M.ActStep ⟨k, v⟩ w B b w' → Disjoint B D →
        ∃ h', Join h' g w' ∧
          M.SafeDRev sem Q Sp (D ∪ supp w ∪ supp (b, w')) (κ b) (h', p.2)) :
    M.SafeDRev sem Q Sp D (Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  SafeDRev.fold (safeDF_baseRev hs h)

/-- `stop` is safe if its clause holds. -/
theorem safeD_stopRev
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .stop, PUnit.unit⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hm : p ∈ Sp D) :
    M.SafeDRev sem Q Sp D (Tree.node (⟨.inr .stop, PUnit.unit⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  SafeDRev.fold (safeDF_stopRev hs hm)

/-- `fork[P, Q]` is safe if its clause holds. -/
theorem safeD_forkRev {P Qf : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hP : Precise sem P) {pc pp : Part 𝔸 W Fml} (hpc : pc ∈ sem P) (hj : Join pc pp p)
    (h : ∀ a ∉ D,
      M.SafeDRev sem (fun _ => ∅) (fun _ => sem Qf) (insert a D) (κ (Sum.inr PUnit.unit)) pc ∧
      ∀ pp', Join pp (hdl W a Qf) pp' → M.SafeDRev sem Q Sp (insert a D) (κ (Sum.inl a)) pp') :
    M.SafeDRev sem Q Sp D (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  SafeDRev.fold (safeDF_forkRev hs hP hpc hj h)

/-- `join a` is safe if its clause holds. -/
theorem safeD_joinRev {a : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .join, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .join, a⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    {Qf : Fml} {p₀ : Part 𝔸 W Fml} (hj : Join p₀ (hdl W a Qf) p)
    (h : ∀ pq ∈ sem Qf, ∀ p', Join p₀ pq p' →
      M.SafeDRev sem Q Sp (D ∪ supp pq) (κ PUnit.unit) p') :
    M.SafeDRev sem Q Sp D (Tree.node (⟨.inr .join, a⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  SafeDRev.fold (safeDF_joinRev hs hj h)

/-- `detach a` is safe if its clause holds. -/
theorem safeD_detachRev {a : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .detach, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .detach, a⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    {Qf : Fml} {p₀ : Part 𝔸 W Fml} (hj : Join p₀ (hdl W a Qf) p)
    (he : ∀ pq ∈ sem Qf, pq = emp) (h : M.SafeDRev sem Q Sp D (κ PUnit.unit) p₀) :
    M.SafeDRev sem Q Sp D (Tree.node (⟨.inr .detach, a⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  SafeDRev.fold (safeDF_detachRev hs hj he h)

/-- `newlock[R]` is safe if its clause holds. -/
theorem safeD_newlockRev {Rf : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .newlock, Rf⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .newlock, Rf⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hP : Precise sem Rf) {pR p₀ : Part 𝔸 W Fml} (hm : pR ∈ sem Rf) (hj : Join pR p₀ p)
    (h : ∀ ℓ ∉ D, ∀ p', Join p₀ (cell W ℓ (LCell.full false Rf)) p' →
      M.SafeDRev sem Q Sp (insert ℓ D) (κ ℓ) p') :
    M.SafeDRev sem Q Sp D (Tree.node (⟨.inr .newlock, Rf⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  SafeDRev.fold (safeDF_newlockRev hs hP hm hj h)

/-- `acquire ℓ` is safe if its clause holds. -/
theorem safeD_acquireRev {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .acquire, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    {cl : LCell Fml} {p₀ : Part 𝔸 W Fml} (hh : cl.held = false)
    (hj : Join p₀ (cell W ℓ cl) p)
    (h : ∀ pR ∈ sem cl.fml, ∀ p₁ p', Join p₀ (cell W ℓ (cl.setHeld true)) p₁ → Join p₁ pR p' →
      M.SafeDRev sem Q Sp (D ∪ supp pR) (κ PUnit.unit) p') :
    M.SafeDRev sem Q Sp D (Tree.node (⟨.inr .acquire, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  SafeDRev.fold (safeDF_acquireRev hs hh hj h)

/-- `release ℓ` is safe if its clause holds. -/
theorem safeD_releaseRev {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .release, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .release, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    {cl : LCell Fml} {p₀ pR p₁ : Part 𝔸 W Fml} (hh : cl.held = true) (hpr : Precise sem cl.fml)
    (hj : Join p₀ (cell W ℓ cl) p) (hm : pR ∈ sem cl.fml) (hj' : Join pR p₁ p₀)
    (h : ∀ p', Join p₁ (cell W ℓ (cl.setHeld false)) p' →
      M.SafeDRev sem Q Sp D (κ PUnit.unit) p') :
    M.SafeDRev sem Q Sp D (Tree.node (⟨.inr .release, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  SafeDRev.fold (safeDF_releaseRev hs hh hpr hj hm hj' h)

/-- `destroy ℓ` is safe if its clause holds. -/
theorem safeD_destroyRev {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .destroy, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .destroy, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    {Rf : Fml} {p₀ : Part 𝔸 W Fml} (hj : Join p₀ (cell W ℓ (LCell.full false Rf)) p)
    (h : ∀ pR ∈ sem Rf, ∀ p', Join p₀ pR p' →
      M.SafeDRev sem Q Sp (D ∪ supp pR) (κ PUnit.unit) p') :
    M.SafeDRev sem Q Sp D (Tree.node (⟨.inr .destroy, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  SafeDRev.fold (safeDF_destroyRev hs hj h)

end Nodes

/-! ## A node with the same action and other subtrees -/

/-- One unfolding of a node, from one unfolding of a node with the same action.  The subtrees of
the first node are in `R₀`; those of the other node are asked to be in `R`: for the postconditions
of the node, and, for the child of a `fork`, for the postconditions of a child. -/
theorem SafeDFRev.node_map {R₀ : SafeRelD 𝔸 S W Fml X} {R : SafeRelD 𝔸 S W Fml Y}
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Q' : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)}
    {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {p : Part 𝔸 W Fml}
    {a : (thrSigF 𝔸 Fml S).Act} {κ : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R X}
    {κ' : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R Y}
    (hsup : Supports (↑D : Set 𝔸) (Tree.node a κ'))
    (hF : M.SafeDFRev sem R₀ Q Sp D (Tree.node a κ) p)
    (hstop : p ∈ Sp D → p ∈ Sp' D)
    (hmain : ∀ D' r p', D ⊆ D' → R₀ Q Sp D' (κ r) p' → R Q' Sp' D' (κ' r) p')
    (hchild : ∀ D' r p' (Qf : Fml), D ⊆ D' →
      R₀ (fun _ => ∅) (fun _ => sem Qf) D' (κ r) p' →
      R (fun _ => ∅) (fun _ => sem Qf) D' (κ' r) p') :
    M.SafeDFRev sem R Q' Sp' D (Tree.node a κ') p :=
  SafeDFRev.proof_node_map hsup hF hstop hmain hchild

/-! ## Weaker postconditions -/

/-- Weaker postconditions.  A child of a `fork` keeps its own. -/
theorem SafeDRev.conseq {Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hs : M.SafeDRev sem Q Sp D c p) (hQ : ∀ D, Q D ⊆ Q' D) (hS : ∀ D, Sp D ⊆ Sp' D) :
    M.SafeDRev sem Q' Sp' D c p :=
  SafeDRev.proof_conseq hs hQ hS

/-! ## Sequencing -/

/-- Sequencing.  The second tree is safe from each part of the postcondition of the first,
whatever names the first has shown.  The postcondition at `stop` is the same: `stop ; d` is `stop`.
A child of a `fork` of the first tree does not return, so nothing is asked of the second tree for
it. -/
theorem SafeDRev.bind {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {d : X → Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Q' : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {sd : Finset 𝔸} (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D)
    (hc : M.SafeDRev sem Q Sp D c p)
    (hk : ∀ D' x p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) →
      (x, p') ∈ Q D' → M.SafeDRev sem Q' Sp D' (d x) p') :
    M.SafeDRev sem Q' Sp D (Tree.bind c d) p :=
  SafeDRev.proof_bind hd hsd hc hk

/-- One unfolding beside a frame.  The threads of `R` beside the frame are asked to be in `R'`,
for the postconditions beside the frame.  At `fork` the frame goes to the parent; the child keeps
its part and its postconditions.  The part in the meaning of the formula of a `fork` or of a
`newlock` is the same beside the frame. -/
theorem SafeDFRev.frame {R R' : SafeRelD 𝔸 S W Fml X} {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p f pf : Part 𝔸 W Fml} (hF : M.SafeDFRev sem R Q Sp D c p) (hj : Join p f pf)
    (hmain : ∀ D' c' p' pf', Join p' f pf' → R Q Sp D' c' p' →
      R' (framePostD Q f) (frameStopD Sp f) D' c' pf')
    (hchild : ∀ (Qf : Fml) D' c' p',
      R (fun _ => ∅) (fun _ => sem Qf) D' c' p' → R' (fun _ => ∅) (fun _ => sem Qf) D' c' p') :
    M.SafeDFRev sem R' (framePostD Q f) (frameStopD Sp f) D c pf :=
  SafeDFRev.proof_frame hF hj hmain hchild

/-- The frame rule: a part that the thread does not use is left as it is.  At `fork` the frame
goes to the parent; the child keeps its part and its postconditions. -/
theorem SafeDRev.frame {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p f pf : Part 𝔸 W Fml} (hs : M.SafeDRev sem Q Sp D c p) (hj : Join p f pf) :
    M.SafeDRev sem (framePostD Q f) (frameStopD Sp f) D c pf :=
  SafeDRev.proof_frame hs hj

/-! ## Loops -/

/-- The rule for loops: the body is safe from each part of the invariant, for the postcondition
of the loop or the invariant again.  A loop that does not end is safe.  A child of a `fork` of the
body runs the rest of the loop; it does not return, so nothing is asked of the loop for it. -/
theorem SafeDRev.dagger {c : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)} {sc : Finset 𝔸}
    (hcs : FunSupports (↑sc : Set 𝔸) c) {Q : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)}
    {J : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hc : ∀ D x p, sc ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) →
      (x, p) ∈ J D → M.SafeDRev sem (fun D => sumPost (Q D) (J D)) Sp D (c x) p)
    {D : Finset 𝔸} {x : X} {p : Part 𝔸 W Fml} (hsc : sc ⊆ D)
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)) (hm : (x, p) ∈ J D) :
    M.SafeDRev sem Q Sp D (Tree.dagger c x) p :=
  SafeDRev.proof_dagger hcs hc hsc hx hm

/-! ## The bridge from the safety of a tree of the model -/

/-- A tree of the model that is safe with nothing shared is safe as a thread tree with the split
determined, with any tokens.  The tokens are the same at the end. -/
theorem Safe.safeDRev {Q : Finset 𝔸 → Set (X × W)} {D : Finset 𝔸} {c : Tree S.R X}
    {h : W} (hs : M.Safe {emp} D c h Q) (τ : Tok 𝔸 Fml) (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) :
    M.SafeDRev sem (fun D' => {y | y.2.2 = τ ∧ (y.1, y.2.1) ∈ Q D'}) Sp D
      (Tree.thrF c) ((h, τ) : Part 𝔸 W Fml) :=
  Safe.proof_safeDRev hs τ Sp

end Machine

end SSA
