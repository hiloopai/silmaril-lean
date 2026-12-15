module

public import Silmaril.SSA.Krishnaswami.Thread.SafeDLaws.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.SafeDLaws

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/SafeDLaws.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Tree

section Embed

variable {𝔸 : Type u} {Fml : Type u} {S : ActSig.{u}} {X Y : Type u}

theorem thrF_ret (x : X) :
    thrF (ret x : Tree S.R X) = (ret x : Tree (thrSigF 𝔸 Fml S).R X) :=
  proof_thrF_ret x

theorem thrF_bot : thrF (⊥ : Tree S.R X) = (⊥ : Tree (thrSigF 𝔸 Fml S).R X) :=
  proof_thrF_bot

/-- A node of the model is the node of the same action. -/
theorem thrF_node (a : S.Act) (κ : S.R a → Tree S.R X) :
    thrF (node a κ) =
      node (⟨.inl a.kind, a.arg⟩ : (thrSigF 𝔸 Fml S).Act) fun b => thrF (κ b) :=
  proof_thrF_node a κ

theorem thrF_node_mk (k : S.Kind) (v : S.Arg k) (κ : S.Ret k → Tree S.R X) :
    thrF (node (⟨k, v⟩ : S.Act) κ) =
      node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) fun b => thrF (κ b) :=
  proof_thrF_node_mk k v κ

theorem thrF_bind (c : Tree S.R X) (k : X → Tree S.R Y) :
    (thrF (bind c k) : Tree (thrSigF 𝔸 Fml S).R Y) = bind (thrF c) fun x => thrF (k x) :=
  mapSig_bind _ _ c k

theorem thrF_dagger (c : X → Tree S.R (Y ⊕ X)) (x : X) :
    (thrF (dagger c x) : Tree (thrSigF 𝔸 Fml S).R Y) = dagger (fun x => thrF (c x)) x :=
  mapSig_dagger _ _ c x

/-- Forgetting the formulas keeps sequencing. -/
theorem forget_bind (c : Tree (thrSigF 𝔸 Fml S).R X) (d : X → Tree (thrSigF 𝔸 Fml S).R Y) :
    (forget (bind c d) : Tree (thrSig 𝔸 S).R Y) = bind (forget c) fun x => forget (d x) :=
  mapSig_bind _ _ c d

/-- Forgetting the formulas keeps loops. -/
theorem forget_dagger (c : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)) (x : X) :
    (forget (dagger c x) : Tree (thrSig 𝔸 S).R Y) = dagger (fun x => forget (c x)) x :=
  mapSig_dagger _ _ c x

/-- A tree of the model, read with formulas and then with the formulas forgotten, is the tree read
as a thread tree. -/
theorem forget_thrF (c : Tree S.R X) :
    forget (thrF c : Tree (thrSigF 𝔸 Fml S).R X) = (thr c : Tree (thrSig 𝔸 S).R X) :=
  proof_forget_thrF c

end Embed

variable {𝔸 : Type u} [DecidableEq 𝔸] {Fml : Type u} [Nominal 𝔸 Fml] {S : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {X : Type u} [Nominal 𝔸 X]

/-- The embedding is equivariant. -/
theorem smul_thrF (π : FinPerm 𝔸) (c : Tree S.R X) :
    π • (thrF c : Tree (thrSigF 𝔸 Fml S).R X) = thrF (π • c) :=
  proof_smul_thrF π c

/-- A support of a tree of the model supports it as a thread tree with formulas. -/
theorem thrF_supports {s : Set 𝔸} {c : Tree S.R X} (hs : Supports s c) :
    Supports s (thrF c : Tree (thrSigF 𝔸 Fml S).R X) :=
  proof_thrF_supports hs

end Tree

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
theorem safeDF_ret {x : X}
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)) (hm : (x, p) ∈ Q D) :
    M.SafeDF sem R Q Sp D (Tree.ret x) p :=
  proof_safeDF_ret hx hm

/-- The clauses for `⊥`. -/
theorem safeDF_bot : M.SafeDF sem R Q Sp D (⊥ : Tree (thrSigF 𝔸 Fml S).R X) p :=
  proof_safeDF_bot

/-- One unfolding of an action of the model. -/
theorem safeDF_base {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (h : ∀ g w, Join p.1 g w → M.step ⟨k, v⟩ w ≠ none ∧
      ∀ B b w', M.ActStep ⟨k, v⟩ w B b w' → Disjoint B D →
        ∃ h', Join h' g w' ∧ R Q Sp (D ∪ supp w ∪ supp (b, w')) (κ b) (h', p.2)) :
    M.SafeDF sem R Q Sp D (Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  proof_safeDF_base hs h

/-- One unfolding of `stop`. -/
theorem safeDF_stop
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .stop, PUnit.unit⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hm : p ∈ Sp D) :
    M.SafeDF sem R Q Sp D
      (Tree.node (⟨.inr .stop, PUnit.unit⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  proof_safeDF_stop hs hm

/-- One unfolding of `fork[P, Q]`. -/
theorem safeDF_fork {P Qf : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hP : Precise sem P) {pc pp : Part 𝔸 W Fml} (hpc : pc ∈ sem P) (hj : Join pc pp p)
    (h : ∀ a ∉ D,
      R (fun _ => ∅) (fun _ => sem Qf) (insert a D) (κ (Sum.inr PUnit.unit)) pc ∧
      ∀ pp', Join pp (hdl W a Qf) pp' → R Q Sp (insert a D) (κ (Sum.inl a)) pp') :
    M.SafeDF sem R Q Sp D
      (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  proof_safeDF_fork hs hP hpc hj h

/-- One unfolding of `join a`. -/
theorem safeDF_join {a : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .join, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .join, a⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    {Qf : Fml} {p₀ : Part 𝔸 W Fml} (hj : Join p₀ (hdl W a Qf) p)
    (h : ∀ pq ∈ sem Qf, ∀ p', Join p₀ pq p' → R Q Sp (D ∪ supp pq) (κ PUnit.unit) p') :
    M.SafeDF sem R Q Sp D (Tree.node (⟨.inr .join, a⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  proof_safeDF_join hs hj h

/-- One unfolding of `detach a`. -/
theorem safeDF_detach {a : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .detach, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .detach, a⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    {Qf : Fml} {p₀ : Part 𝔸 W Fml} (hj : Join p₀ (hdl W a Qf) p)
    (he : ∀ pq ∈ sem Qf, pq = emp) (h : R Q Sp D (κ PUnit.unit) p₀) :
    M.SafeDF sem R Q Sp D (Tree.node (⟨.inr .detach, a⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  proof_safeDF_detach hs hj he h

/-- One unfolding of `newlock[R]`. -/
theorem safeDF_newlock {Rf : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .newlock, Rf⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .newlock, Rf⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hP : Precise sem Rf) {pR p₀ : Part 𝔸 W Fml} (hm : pR ∈ sem Rf) (hj : Join pR p₀ p)
    (h : ∀ ℓ ∉ D, ∀ p', Join p₀ (cell W ℓ (LCell.full false Rf)) p' →
      R Q Sp (insert ℓ D) (κ ℓ) p') :
    M.SafeDF sem R Q Sp D
      (Tree.node (⟨.inr .newlock, Rf⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  proof_safeDF_newlock hs hP hm hj h

/-- One unfolding of `acquire ℓ`. -/
theorem safeDF_acquire {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .acquire, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    {cl : LCell Fml} {p₀ : Part 𝔸 W Fml} (hh : cl.held = false)
    (hj : Join p₀ (cell W ℓ cl) p)
    (h : ∀ pR ∈ sem cl.fml, ∀ p₁ p', Join p₀ (cell W ℓ (cl.setHeld true)) p₁ → Join p₁ pR p' →
      R Q Sp (D ∪ supp pR) (κ PUnit.unit) p') :
    M.SafeDF sem R Q Sp D (Tree.node (⟨.inr .acquire, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  proof_safeDF_acquire hs hh hj h

/-- One unfolding of `release ℓ`. -/
theorem safeDF_release {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .release, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .release, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    {cl : LCell Fml} {p₀ pR p₁ : Part 𝔸 W Fml} (hh : cl.held = true)
    (hj : Join p₀ (cell W ℓ cl) p) (hm : pR ∈ sem cl.fml) (hj' : Join pR p₁ p₀)
    (h : ∀ p', Join p₁ (cell W ℓ (cl.setHeld false)) p' → R Q Sp D (κ PUnit.unit) p') :
    M.SafeDF sem R Q Sp D (Tree.node (⟨.inr .release, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  proof_safeDF_release hs hh hj hm hj' h

/-- One unfolding of `destroy ℓ`. -/
theorem safeDF_destroy {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .destroy, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .destroy, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    {Rf : Fml} {p₀ : Part 𝔸 W Fml} (hj : Join p₀ (cell W ℓ (LCell.full false Rf)) p)
    (h : ∀ pR ∈ sem Rf, ∀ p', Join p₀ pR p' → R Q Sp (D ∪ supp pR) (κ PUnit.unit) p') :
    M.SafeDF sem R Q Sp D (Tree.node (⟨.inr .destroy, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  proof_safeDF_destroy hs hj h

/-- `ret x` is safe with a part of the postcondition. -/
theorem safeD_ret {x : X}
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)) (hm : (x, p) ∈ Q D) :
    M.SafeD sem Q Sp D (Tree.ret x) p :=
  proof_safeD_ret hx hm

/-- `⊥` is safe. -/
theorem safeD_bot (Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)) (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml))
    (D : Finset 𝔸) (p : Part 𝔸 W Fml) :
    M.SafeD sem Q Sp D (⊥ : Tree (thrSigF 𝔸 Fml S).R X) p :=
  SafeD.fold safeDF_bot

/-- An action of the model is safe if its clause holds. -/
theorem safeD_base {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (h : ∀ g w, Join p.1 g w → M.step ⟨k, v⟩ w ≠ none ∧
      ∀ B b w', M.ActStep ⟨k, v⟩ w B b w' → Disjoint B D →
        ∃ h', Join h' g w' ∧
          M.SafeD sem Q Sp (D ∪ supp w ∪ supp (b, w')) (κ b) (h', p.2)) :
    M.SafeD sem Q Sp D (Tree.node (⟨.inl k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  SafeD.fold (safeDF_base hs h)

/-- `stop` is safe if its clause holds. -/
theorem safeD_stop
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .stop, PUnit.unit⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hm : p ∈ Sp D) :
    M.SafeD sem Q Sp D (Tree.node (⟨.inr .stop, PUnit.unit⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  SafeD.fold (safeDF_stop hs hm)

/-- `fork[P, Q]` is safe if its clause holds. -/
theorem safeD_fork {P Qf : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hP : Precise sem P) {pc pp : Part 𝔸 W Fml} (hpc : pc ∈ sem P) (hj : Join pc pp p)
    (h : ∀ a ∉ D,
      M.SafeD sem (fun _ => ∅) (fun _ => sem Qf) (insert a D) (κ (Sum.inr PUnit.unit)) pc ∧
      ∀ pp', Join pp (hdl W a Qf) pp' → M.SafeD sem Q Sp (insert a D) (κ (Sum.inl a)) pp') :
    M.SafeD sem Q Sp D (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  SafeD.fold (safeDF_fork hs hP hpc hj h)

/-- `join a` is safe if its clause holds. -/
theorem safeD_join {a : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .join, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .join, a⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    {Qf : Fml} {p₀ : Part 𝔸 W Fml} (hj : Join p₀ (hdl W a Qf) p)
    (h : ∀ pq ∈ sem Qf, ∀ p', Join p₀ pq p' →
      M.SafeD sem Q Sp (D ∪ supp pq) (κ PUnit.unit) p') :
    M.SafeD sem Q Sp D (Tree.node (⟨.inr .join, a⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  SafeD.fold (safeDF_join hs hj h)

/-- `detach a` is safe if its clause holds. -/
theorem safeD_detach {a : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .detach, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .detach, a⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    {Qf : Fml} {p₀ : Part 𝔸 W Fml} (hj : Join p₀ (hdl W a Qf) p)
    (he : ∀ pq ∈ sem Qf, pq = emp) (h : M.SafeD sem Q Sp D (κ PUnit.unit) p₀) :
    M.SafeD sem Q Sp D (Tree.node (⟨.inr .detach, a⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  SafeD.fold (safeDF_detach hs hj he h)

/-- `newlock[R]` is safe if its clause holds. -/
theorem safeD_newlock {Rf : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .newlock, Rf⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .newlock, Rf⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hP : Precise sem Rf) {pR p₀ : Part 𝔸 W Fml} (hm : pR ∈ sem Rf) (hj : Join pR p₀ p)
    (h : ∀ ℓ ∉ D, ∀ p', Join p₀ (cell W ℓ (LCell.full false Rf)) p' →
      M.SafeD sem Q Sp (insert ℓ D) (κ ℓ) p') :
    M.SafeD sem Q Sp D (Tree.node (⟨.inr .newlock, Rf⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  SafeD.fold (safeDF_newlock hs hP hm hj h)

/-- `acquire ℓ` is safe if its clause holds. -/
theorem safeD_acquire {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .acquire, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    {cl : LCell Fml} {p₀ : Part 𝔸 W Fml} (hh : cl.held = false)
    (hj : Join p₀ (cell W ℓ cl) p)
    (h : ∀ pR ∈ sem cl.fml, ∀ p₁ p', Join p₀ (cell W ℓ (cl.setHeld true)) p₁ → Join p₁ pR p' →
      M.SafeD sem Q Sp (D ∪ supp pR) (κ PUnit.unit) p') :
    M.SafeD sem Q Sp D (Tree.node (⟨.inr .acquire, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  SafeD.fold (safeDF_acquire hs hh hj h)

/-- `release ℓ` is safe if its clause holds. -/
theorem safeD_release {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .release, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .release, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    {cl : LCell Fml} {p₀ pR p₁ : Part 𝔸 W Fml} (hh : cl.held = true)
    (hj : Join p₀ (cell W ℓ cl) p) (hm : pR ∈ sem cl.fml) (hj' : Join pR p₁ p₀)
    (h : ∀ p', Join p₁ (cell W ℓ (cl.setHeld false)) p' →
      M.SafeD sem Q Sp D (κ PUnit.unit) p') :
    M.SafeD sem Q Sp D (Tree.node (⟨.inr .release, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  SafeD.fold (safeDF_release hs hh hj hm hj' h)

/-- `destroy ℓ` is safe if its clause holds. -/
theorem safeD_destroy {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .destroy, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .destroy, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    {Rf : Fml} {p₀ : Part 𝔸 W Fml} (hj : Join p₀ (cell W ℓ (LCell.full false Rf)) p)
    (h : ∀ pR ∈ sem Rf, ∀ p', Join p₀ pR p' →
      M.SafeD sem Q Sp (D ∪ supp pR) (κ PUnit.unit) p') :
    M.SafeD sem Q Sp D (Tree.node (⟨.inr .destroy, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ) p :=
  SafeD.fold (safeDF_destroy hs hj h)

end Nodes

/-! ## A node with the same action and other subtrees -/

/-- One unfolding of a node, from one unfolding of a node with the same action.  The subtrees of
the first node are in `R₀`; those of the other node are asked to be in `R`: for the postconditions
of the node, and, for the child of a `fork`, for the postconditions of a child. -/
theorem SafeDF.node_map {R₀ : SafeRelD 𝔸 S W Fml X} {R : SafeRelD 𝔸 S W Fml Y}
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Q' : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)}
    {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {p : Part 𝔸 W Fml}
    {a : (thrSigF 𝔸 Fml S).Act} {κ : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R X}
    {κ' : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R Y}
    (hsup : Supports (↑D : Set 𝔸) (Tree.node a κ'))
    (hF : M.SafeDF sem R₀ Q Sp D (Tree.node a κ) p)
    (hstop : p ∈ Sp D → p ∈ Sp' D)
    (hmain : ∀ D' r p', D ⊆ D' → R₀ Q Sp D' (κ r) p' → R Q' Sp' D' (κ' r) p')
    (hchild : ∀ D' r p' (Qf : Fml), D ⊆ D' →
      R₀ (fun _ => ∅) (fun _ => sem Qf) D' (κ r) p' →
      R (fun _ => ∅) (fun _ => sem Qf) D' (κ' r) p') :
    M.SafeDF sem R Q' Sp' D (Tree.node a κ') p :=
  SafeDF.proof_node_map hsup hF hstop hmain hchild

/-! ## Weaker postconditions -/

/-- Weaker postconditions.  A child of a `fork` keeps its own. -/
theorem SafeD.conseq {Q Q' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hs : M.SafeD sem Q Sp D c p) (hQ : ∀ D, Q D ⊆ Q' D) (hS : ∀ D, Sp D ⊆ Sp' D) :
    M.SafeD sem Q' Sp' D c p :=
  SafeD.proof_conseq hs hQ hS

/-! ## Sequencing -/

/-- Sequencing.  The second tree is safe from each part of the postcondition of the first,
whatever names the first has shown.  The postcondition at `stop` is the same: `stop ; d` is `stop`.
A child of a `fork` of the first tree does not return, so nothing is asked of the second tree for
it. -/
theorem SafeD.bind {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {d : X → Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Q' : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    {sd : Finset 𝔸} (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D)
    (hc : M.SafeD sem Q Sp D c p)
    (hk : ∀ D' x p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) →
      (x, p') ∈ Q D' → M.SafeD sem Q' Sp D' (d x) p') :
    M.SafeD sem Q' Sp D (Tree.bind c d) p :=
  SafeD.proof_bind hd hsd hc hk

/-- One unfolding beside a frame.  The threads of `R` beside the frame are asked to be in `R'`,
for the postconditions beside the frame.  At `fork` the frame goes to the parent; the child keeps
its part and its postconditions.  The part in the meaning of the formula of a `fork` or of a
`newlock` is the same beside the frame. -/
theorem SafeDF.frame {R R' : SafeRelD 𝔸 S W Fml X} {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p f pf : Part 𝔸 W Fml} (hF : M.SafeDF sem R Q Sp D c p) (hj : Join p f pf)
    (hmain : ∀ D' c' p' pf', Join p' f pf' → R Q Sp D' c' p' →
      R' (framePostD Q f) (frameStopD Sp f) D' c' pf')
    (hchild : ∀ (Qf : Fml) D' c' p',
      R (fun _ => ∅) (fun _ => sem Qf) D' c' p' → R' (fun _ => ∅) (fun _ => sem Qf) D' c' p') :
    M.SafeDF sem R' (framePostD Q f) (frameStopD Sp f) D c pf :=
  SafeDF.proof_frame hF hj hmain hchild

/-- The frame rule: a part that the thread does not use is left as it is.  At `fork` the frame
goes to the parent; the child keeps its part and its postconditions. -/
theorem SafeD.frame {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p f pf : Part 𝔸 W Fml} (hs : M.SafeD sem Q Sp D c p) (hj : Join p f pf) :
    M.SafeD sem (framePostD Q f) (frameStopD Sp f) D c pf :=
  SafeD.proof_frame hs hj

/-! ## Loops -/

/-- The rule for loops: the body is safe from each part of the invariant, for the postcondition
of the loop or the invariant again.  A loop that does not end is safe.  A child of a `fork` of the
body runs the rest of the loop; it does not return, so nothing is asked of the loop for it. -/
theorem SafeD.dagger {c : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)} {sc : Finset 𝔸}
    (hcs : FunSupports (↑sc : Set 𝔸) c) {Q : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)}
    {J : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
    (hc : ∀ D x p, sc ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) →
      (x, p) ∈ J D → M.SafeD sem (fun D => sumPost (Q D) (J D)) Sp D (c x) p)
    {D : Finset 𝔸} {x : X} {p : Part 𝔸 W Fml} (hsc : sc ⊆ D)
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X)) (hm : (x, p) ∈ J D) :
    M.SafeD sem Q Sp D (Tree.dagger c x) p :=
  SafeD.proof_dagger hcs hc hsc hx hm

/-! ## The bridge from the safety of a tree of the model -/

/-- A tree of the model that is safe with nothing shared is safe as a thread tree with the split
determined, with any tokens.  The tokens are the same at the end. -/
theorem Safe.safeD {Q : Finset 𝔸 → Set (X × W)} {D : Finset 𝔸} {c : Tree S.R X}
    {h : W} (hs : M.Safe {emp} D c h Q) (τ : Tok 𝔸 Fml) (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) :
    M.SafeD sem (fun D' => {y | y.2.2 = τ ∧ (y.1, y.2.1) ∈ Q D'}) Sp D
      (Tree.thrF c) ((h, τ) : Part 𝔸 W Fml) :=
  Safe.proof_safeD hs τ Sp

end Machine

end SSA
