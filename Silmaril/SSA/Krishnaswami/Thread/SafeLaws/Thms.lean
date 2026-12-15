module

public import Silmaril.SSA.Krishnaswami.Thread.SafeLaws.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.SafeLaws

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/SafeLaws.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {tot : Prop} {Fml : Type u} [Nominal 𝔸 Fml]
  {sem : Fml → Set (Part 𝔸 W Fml)} {lvl : Fml → ℕ}
  {X : Type u} [Nominal 𝔸 X] {Y : Type u} [Nominal 𝔸 Y]

/-! ## One rule for each kind of node -/

section Nodes

variable {R : SafeRel 𝔸 S W Fml X} {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml}
  {D : Finset 𝔸} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}

/-- One unfolding of an action of the model. -/
theorem safeTF_base {k : S.Kind} {v : S.Arg k}
    {κ : (thrSig 𝔸 S).R ⟨.inl k, v⟩ → Tree (thrSig 𝔸 S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inl k, v⟩ : (thrSig 𝔸 S).Act) κ))
    (h : ∀ g w, Join p.1 g w → M.step ⟨k, v⟩ w ≠ none ∧ (tot → M.step ⟨k, v⟩ w ≠ some ∅) ∧
      ∀ B b w', M.ActStep ⟨k, v⟩ w B b w' → Disjoint B D →
        ∃ h', Join h' g w' ∧ R Q Sp (D ∪ supp w ∪ supp (b, w')) (κ b) (h', p.2) m O) :
    M.SafeTF tot sem lvl R Q Sp D (Tree.node (⟨.inl k, v⟩ : (thrSig 𝔸 S).Act) κ) p m O :=
  proof_safeTF_base hs h

/-- One unfolding of `stop`. -/
theorem safeTF_stop {κ : (thrSig 𝔸 S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSig 𝔸 S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .stop, PUnit.unit⟩ : (thrSig 𝔸 S).Act) κ))
    (hm : p ∈ Sp O D) :
    M.SafeTF tot sem lvl R Q Sp D
      (Tree.node (⟨.inr .stop, PUnit.unit⟩ : (thrSig 𝔸 S).Act) κ) p m O :=
  proof_safeTF_stop hs hm

/-- One unfolding of `fork`. -/
theorem safeTF_fork {κ : (thrSig 𝔸 S).R ⟨.inr .fork, PUnit.unit⟩ → Tree (thrSig 𝔸 S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .fork, PUnit.unit⟩ : (thrSig 𝔸 S).Act) κ))
    {Qf : Fml} {pc pp : Part 𝔸 W Fml} (hQ : supp Qf ⊆ D) (hj : Join pc pp p)
    (hn : tot → NoHeld pc)
    (h : ∀ a ∉ D,
      R (fun _ _ => ∅) (stopPost tot sem Qf) (insert a D) (κ (Sum.inr PUnit.unit)) pc (lvl Qf) ∅ ∧
      ∀ pp', Join pp (hdl W a Qf) pp' → R Q Sp (insert a D) (κ (Sum.inl a)) pp' m O) :
    M.SafeTF tot sem lvl R Q Sp D
      (Tree.node (⟨.inr .fork, PUnit.unit⟩ : (thrSig 𝔸 S).Act) κ) p m O :=
  proof_safeTF_fork hs hQ hj hn h

/-- One unfolding of `join a`. -/
theorem safeTF_join {a : 𝔸} {κ : (thrSig 𝔸 S).R ⟨.inr .join, a⟩ → Tree (thrSig 𝔸 S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .join, a⟩ : (thrSig 𝔸 S).Act) κ))
    {Qf : Fml} {p₀ : Part 𝔸 W Fml} (hj : Join p₀ (hdl W a Qf) p)
    (hb : tot → Below (lvl Qf) m O)
    (h : ∀ pq ∈ sem Qf, ∀ p', Join p₀ pq p' → R Q Sp (D ∪ supp pq) (κ PUnit.unit) p' m O) :
    M.SafeTF tot sem lvl R Q Sp D (Tree.node (⟨.inr .join, a⟩ : (thrSig 𝔸 S).Act) κ) p m O :=
  proof_safeTF_join hs hj hb h

/-- One unfolding of `detach a`. -/
theorem safeTF_detach {a : 𝔸} {κ : (thrSig 𝔸 S).R ⟨.inr .detach, a⟩ → Tree (thrSig 𝔸 S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .detach, a⟩ : (thrSig 𝔸 S).Act) κ))
    {Qf : Fml} {p₀ : Part 𝔸 W Fml} (hj : Join p₀ (hdl W a Qf) p)
    (he : ∀ pq ∈ sem Qf, pq = emp) (h : R Q Sp D (κ PUnit.unit) p₀ m O) :
    M.SafeTF tot sem lvl R Q Sp D (Tree.node (⟨.inr .detach, a⟩ : (thrSig 𝔸 S).Act) κ) p m O :=
  proof_safeTF_detach hs hj he h

/-- One unfolding of `newlock`. -/
theorem safeTF_newlock {κ : (thrSig 𝔸 S).R ⟨.inr .newlock, PUnit.unit⟩ → Tree (thrSig 𝔸 S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .newlock, PUnit.unit⟩ : (thrSig 𝔸 S).Act) κ))
    {Rf : Fml} {pR p₀ : Part 𝔸 W Fml} (hR : supp Rf ⊆ D) (hm : pR ∈ sem Rf)
    (hj : Join pR p₀ p) (hn : tot → NoHeld pR)
    (h : ∀ ℓ ∉ D, ∀ p', Join p₀ (cell W ℓ (LCell.full false Rf)) p' →
      R Q Sp (insert ℓ D) (κ ℓ) p' m O) :
    M.SafeTF tot sem lvl R Q Sp D
      (Tree.node (⟨.inr .newlock, PUnit.unit⟩ : (thrSig 𝔸 S).Act) κ) p m O :=
  proof_safeTF_newlock hs hR hm hj hn h

/-- One unfolding of `acquire ℓ`. -/
theorem safeTF_acquire {ℓ : 𝔸} {κ : (thrSig 𝔸 S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSig 𝔸 S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .acquire, ℓ⟩ : (thrSig 𝔸 S).Act) κ))
    {cl : LCell Fml} {p₀ : Part 𝔸 W Fml} (hh : cl.held = false)
    (hj : Join p₀ (cell W ℓ cl) p) (hb : tot → Below (lvl cl.fml) m O)
    (h : ∀ pR ∈ sem cl.fml, ∀ p₁ p', Join p₀ (cell W ℓ (cl.setHeld true)) p₁ → Join p₁ pR p' →
      R Q Sp (D ∪ supp pR) (κ PUnit.unit) p' m (insert (lvl cl.fml) O)) :
    M.SafeTF tot sem lvl R Q Sp D (Tree.node (⟨.inr .acquire, ℓ⟩ : (thrSig 𝔸 S).Act) κ) p m O :=
  proof_safeTF_acquire hs hh hj hb h

/-- One unfolding of `release ℓ`. -/
theorem safeTF_release {ℓ : 𝔸} {κ : (thrSig 𝔸 S).R ⟨.inr .release, ℓ⟩ → Tree (thrSig 𝔸 S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .release, ℓ⟩ : (thrSig 𝔸 S).Act) κ))
    {cl : LCell Fml} {p₀ pR p₁ : Part 𝔸 W Fml} (hh : cl.held = true)
    (hj : Join p₀ (cell W ℓ cl) p) (hm : pR ∈ sem cl.fml) (hj' : Join pR p₁ p₀)
    (hn : tot → NoHeld pR)
    (h : ∀ p', Join p₁ (cell W ℓ (cl.setHeld false)) p' →
      R Q Sp D (κ PUnit.unit) p' m (O.erase (lvl cl.fml))) :
    M.SafeTF tot sem lvl R Q Sp D (Tree.node (⟨.inr .release, ℓ⟩ : (thrSig 𝔸 S).Act) κ) p m O :=
  proof_safeTF_release hs hh hj hm hj' hn h

/-- One unfolding of `destroy ℓ`. -/
theorem safeTF_destroy {ℓ : 𝔸} {κ : (thrSig 𝔸 S).R ⟨.inr .destroy, ℓ⟩ → Tree (thrSig 𝔸 S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .destroy, ℓ⟩ : (thrSig 𝔸 S).Act) κ))
    {Rf : Fml} {p₀ : Part 𝔸 W Fml} (hj : Join p₀ (cell W ℓ (LCell.full false Rf)) p)
    (h : ∀ pR ∈ sem Rf, ∀ p', Join p₀ pR p' → R Q Sp (D ∪ supp pR) (κ PUnit.unit) p' m O) :
    M.SafeTF tot sem lvl R Q Sp D (Tree.node (⟨.inr .destroy, ℓ⟩ : (thrSig 𝔸 S).Act) κ) p m O :=
  proof_safeTF_destroy hs hj h

/-- An action of the model is safe if its clause holds. -/
theorem safeT_base {k : S.Kind} {v : S.Arg k}
    {κ : (thrSig 𝔸 S).R ⟨.inl k, v⟩ → Tree (thrSig 𝔸 S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inl k, v⟩ : (thrSig 𝔸 S).Act) κ))
    (h : ∀ g w, Join p.1 g w → M.step ⟨k, v⟩ w ≠ none ∧ (tot → M.step ⟨k, v⟩ w ≠ some ∅) ∧
      ∀ B b w', M.ActStep ⟨k, v⟩ w B b w' → Disjoint B D →
        ∃ h', Join h' g w' ∧
          M.SafeT tot sem lvl Q Sp (D ∪ supp w ∪ supp (b, w')) (κ b) (h', p.2) m O) :
    M.SafeT tot sem lvl Q Sp D (Tree.node (⟨.inl k, v⟩ : (thrSig 𝔸 S).Act) κ) p m O :=
  SafeT.fold (safeTF_base hs h)

/-- `stop` is safe if its clause holds. -/
theorem safeT_stop {κ : (thrSig 𝔸 S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSig 𝔸 S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .stop, PUnit.unit⟩ : (thrSig 𝔸 S).Act) κ))
    (hm : p ∈ Sp O D) :
    M.SafeT tot sem lvl Q Sp D (Tree.node (⟨.inr .stop, PUnit.unit⟩ : (thrSig 𝔸 S).Act) κ) p m O :=
  SafeT.fold (safeTF_stop hs hm)

/-- `fork` is safe if its clause holds. -/
theorem safeT_fork {κ : (thrSig 𝔸 S).R ⟨.inr .fork, PUnit.unit⟩ → Tree (thrSig 𝔸 S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .fork, PUnit.unit⟩ : (thrSig 𝔸 S).Act) κ))
    {Qf : Fml} {pc pp : Part 𝔸 W Fml} (hQ : supp Qf ⊆ D) (hj : Join pc pp p)
    (hn : tot → NoHeld pc)
    (h : ∀ a ∉ D,
      M.SafeT tot sem lvl (fun _ _ => ∅) (stopPost tot sem Qf) (insert a D)
        (κ (Sum.inr PUnit.unit)) pc (lvl Qf) ∅ ∧
      ∀ pp', Join pp (hdl W a Qf) pp' →
        M.SafeT tot sem lvl Q Sp (insert a D) (κ (Sum.inl a)) pp' m O) :
    M.SafeT tot sem lvl Q Sp D (Tree.node (⟨.inr .fork, PUnit.unit⟩ : (thrSig 𝔸 S).Act) κ) p m O :=
  SafeT.fold (safeTF_fork hs hQ hj hn h)

/-- `join a` is safe if its clause holds. -/
theorem safeT_join {a : 𝔸} {κ : (thrSig 𝔸 S).R ⟨.inr .join, a⟩ → Tree (thrSig 𝔸 S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .join, a⟩ : (thrSig 𝔸 S).Act) κ))
    {Qf : Fml} {p₀ : Part 𝔸 W Fml} (hj : Join p₀ (hdl W a Qf) p)
    (hb : tot → Below (lvl Qf) m O)
    (h : ∀ pq ∈ sem Qf, ∀ p', Join p₀ pq p' →
      M.SafeT tot sem lvl Q Sp (D ∪ supp pq) (κ PUnit.unit) p' m O) :
    M.SafeT tot sem lvl Q Sp D (Tree.node (⟨.inr .join, a⟩ : (thrSig 𝔸 S).Act) κ) p m O :=
  SafeT.fold (safeTF_join hs hj hb h)

/-- `detach a` is safe if its clause holds. -/
theorem safeT_detach {a : 𝔸} {κ : (thrSig 𝔸 S).R ⟨.inr .detach, a⟩ → Tree (thrSig 𝔸 S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .detach, a⟩ : (thrSig 𝔸 S).Act) κ))
    {Qf : Fml} {p₀ : Part 𝔸 W Fml} (hj : Join p₀ (hdl W a Qf) p)
    (he : ∀ pq ∈ sem Qf, pq = emp) (h : M.SafeT tot sem lvl Q Sp D (κ PUnit.unit) p₀ m O) :
    M.SafeT tot sem lvl Q Sp D (Tree.node (⟨.inr .detach, a⟩ : (thrSig 𝔸 S).Act) κ) p m O :=
  SafeT.fold (safeTF_detach hs hj he h)

/-- `newlock` is safe if its clause holds. -/
theorem safeT_newlock {κ : (thrSig 𝔸 S).R ⟨.inr .newlock, PUnit.unit⟩ → Tree (thrSig 𝔸 S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .newlock, PUnit.unit⟩ : (thrSig 𝔸 S).Act) κ))
    {Rf : Fml} {pR p₀ : Part 𝔸 W Fml} (hR : supp Rf ⊆ D) (hm : pR ∈ sem Rf)
    (hj : Join pR p₀ p) (hn : tot → NoHeld pR)
    (h : ∀ ℓ ∉ D, ∀ p', Join p₀ (cell W ℓ (LCell.full false Rf)) p' →
      M.SafeT tot sem lvl Q Sp (insert ℓ D) (κ ℓ) p' m O) :
    M.SafeT tot sem lvl Q Sp D
      (Tree.node (⟨.inr .newlock, PUnit.unit⟩ : (thrSig 𝔸 S).Act) κ) p m O :=
  SafeT.fold (safeTF_newlock hs hR hm hj hn h)

/-- `acquire ℓ` is safe if its clause holds. -/
theorem safeT_acquire {ℓ : 𝔸} {κ : (thrSig 𝔸 S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSig 𝔸 S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .acquire, ℓ⟩ : (thrSig 𝔸 S).Act) κ))
    {cl : LCell Fml} {p₀ : Part 𝔸 W Fml} (hh : cl.held = false)
    (hj : Join p₀ (cell W ℓ cl) p) (hb : tot → Below (lvl cl.fml) m O)
    (h : ∀ pR ∈ sem cl.fml, ∀ p₁ p', Join p₀ (cell W ℓ (cl.setHeld true)) p₁ → Join p₁ pR p' →
      M.SafeT tot sem lvl Q Sp (D ∪ supp pR) (κ PUnit.unit) p' m (insert (lvl cl.fml) O)) :
    M.SafeT tot sem lvl Q Sp D (Tree.node (⟨.inr .acquire, ℓ⟩ : (thrSig 𝔸 S).Act) κ) p m O :=
  SafeT.fold (safeTF_acquire hs hh hj hb h)

/-- `release ℓ` is safe if its clause holds. -/
theorem safeT_release {ℓ : 𝔸} {κ : (thrSig 𝔸 S).R ⟨.inr .release, ℓ⟩ → Tree (thrSig 𝔸 S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .release, ℓ⟩ : (thrSig 𝔸 S).Act) κ))
    {cl : LCell Fml} {p₀ pR p₁ : Part 𝔸 W Fml} (hh : cl.held = true)
    (hj : Join p₀ (cell W ℓ cl) p) (hm : pR ∈ sem cl.fml) (hj' : Join pR p₁ p₀)
    (hn : tot → NoHeld pR)
    (h : ∀ p', Join p₁ (cell W ℓ (cl.setHeld false)) p' →
      M.SafeT tot sem lvl Q Sp D (κ PUnit.unit) p' m (O.erase (lvl cl.fml))) :
    M.SafeT tot sem lvl Q Sp D (Tree.node (⟨.inr .release, ℓ⟩ : (thrSig 𝔸 S).Act) κ) p m O :=
  SafeT.fold (safeTF_release hs hh hj hm hj' hn h)

/-- `destroy ℓ` is safe if its clause holds. -/
theorem safeT_destroy {ℓ : 𝔸} {κ : (thrSig 𝔸 S).R ⟨.inr .destroy, ℓ⟩ → Tree (thrSig 𝔸 S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .destroy, ℓ⟩ : (thrSig 𝔸 S).Act) κ))
    {Rf : Fml} {p₀ : Part 𝔸 W Fml} (hj : Join p₀ (cell W ℓ (LCell.full false Rf)) p)
    (h : ∀ pR ∈ sem Rf, ∀ p', Join p₀ pR p' →
      M.SafeT tot sem lvl Q Sp (D ∪ supp pR) (κ PUnit.unit) p' m O) :
    M.SafeT tot sem lvl Q Sp D (Tree.node (⟨.inr .destroy, ℓ⟩ : (thrSig 𝔸 S).Act) κ) p m O :=
  SafeT.fold (safeTF_destroy hs hj h)

/-- An action of the model is safe with no infinite run if its clause holds. -/
theorem safeTot_base {k : S.Kind} {v : S.Arg k}
    {κ : (thrSig 𝔸 S).R ⟨.inl k, v⟩ → Tree (thrSig 𝔸 S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inl k, v⟩ : (thrSig 𝔸 S).Act) κ))
    (h : ∀ g w, Join p.1 g w → M.step ⟨k, v⟩ w ≠ none ∧ (tot → M.step ⟨k, v⟩ w ≠ some ∅) ∧
      ∀ B b w', M.ActStep ⟨k, v⟩ w B b w' → Disjoint B D →
        ∃ h', Join h' g w' ∧
          M.SafeTot tot sem lvl Q Sp (D ∪ supp w ∪ supp (b, w')) (κ b) (h', p.2) m O) :
    M.SafeTot tot sem lvl Q Sp D (Tree.node (⟨.inl k, v⟩ : (thrSig 𝔸 S).Act) κ) p m O :=
  SafeTot.fold (safeTF_base hs h)

/-- `stop` is safe with no infinite run if its clause holds. -/
theorem safeTot_stop {κ : (thrSig 𝔸 S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSig 𝔸 S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .stop, PUnit.unit⟩ : (thrSig 𝔸 S).Act) κ))
    (hm : p ∈ Sp O D) :
    M.SafeTot tot sem lvl Q Sp D
      (Tree.node (⟨.inr .stop, PUnit.unit⟩ : (thrSig 𝔸 S).Act) κ) p m O :=
  SafeTot.fold (safeTF_stop hs hm)

/-- `fork` is safe with no infinite run if its clause holds. -/
theorem safeTot_fork {κ : (thrSig 𝔸 S).R ⟨.inr .fork, PUnit.unit⟩ → Tree (thrSig 𝔸 S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .fork, PUnit.unit⟩ : (thrSig 𝔸 S).Act) κ))
    {Qf : Fml} {pc pp : Part 𝔸 W Fml} (hQ : supp Qf ⊆ D) (hj : Join pc pp p)
    (hn : tot → NoHeld pc)
    (h : ∀ a ∉ D,
      M.SafeTot tot sem lvl (fun _ _ => ∅) (stopPost tot sem Qf) (insert a D)
        (κ (Sum.inr PUnit.unit)) pc (lvl Qf) ∅ ∧
      ∀ pp', Join pp (hdl W a Qf) pp' →
        M.SafeTot tot sem lvl Q Sp (insert a D) (κ (Sum.inl a)) pp' m O) :
    M.SafeTot tot sem lvl Q Sp D
      (Tree.node (⟨.inr .fork, PUnit.unit⟩ : (thrSig 𝔸 S).Act) κ) p m O :=
  SafeTot.fold (safeTF_fork hs hQ hj hn h)

/-- `join a` is safe with no infinite run if its clause holds. -/
theorem safeTot_join {a : 𝔸} {κ : (thrSig 𝔸 S).R ⟨.inr .join, a⟩ → Tree (thrSig 𝔸 S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .join, a⟩ : (thrSig 𝔸 S).Act) κ))
    {Qf : Fml} {p₀ : Part 𝔸 W Fml} (hj : Join p₀ (hdl W a Qf) p)
    (hb : tot → Below (lvl Qf) m O)
    (h : ∀ pq ∈ sem Qf, ∀ p', Join p₀ pq p' →
      M.SafeTot tot sem lvl Q Sp (D ∪ supp pq) (κ PUnit.unit) p' m O) :
    M.SafeTot tot sem lvl Q Sp D (Tree.node (⟨.inr .join, a⟩ : (thrSig 𝔸 S).Act) κ) p m O :=
  SafeTot.fold (safeTF_join hs hj hb h)

/-- `detach a` is safe with no infinite run if its clause holds. -/
theorem safeTot_detach {a : 𝔸} {κ : (thrSig 𝔸 S).R ⟨.inr .detach, a⟩ → Tree (thrSig 𝔸 S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .detach, a⟩ : (thrSig 𝔸 S).Act) κ))
    {Qf : Fml} {p₀ : Part 𝔸 W Fml} (hj : Join p₀ (hdl W a Qf) p)
    (he : ∀ pq ∈ sem Qf, pq = emp) (h : M.SafeTot tot sem lvl Q Sp D (κ PUnit.unit) p₀ m O) :
    M.SafeTot tot sem lvl Q Sp D (Tree.node (⟨.inr .detach, a⟩ : (thrSig 𝔸 S).Act) κ) p m O :=
  SafeTot.fold (safeTF_detach hs hj he h)

/-- `newlock` is safe with no infinite run if its clause holds. -/
theorem safeTot_newlock {κ : (thrSig 𝔸 S).R ⟨.inr .newlock, PUnit.unit⟩ → Tree (thrSig 𝔸 S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .newlock, PUnit.unit⟩ : (thrSig 𝔸 S).Act) κ))
    {Rf : Fml} {pR p₀ : Part 𝔸 W Fml} (hR : supp Rf ⊆ D) (hm : pR ∈ sem Rf)
    (hj : Join pR p₀ p) (hn : tot → NoHeld pR)
    (h : ∀ ℓ ∉ D, ∀ p', Join p₀ (cell W ℓ (LCell.full false Rf)) p' →
      M.SafeTot tot sem lvl Q Sp (insert ℓ D) (κ ℓ) p' m O) :
    M.SafeTot tot sem lvl Q Sp D
      (Tree.node (⟨.inr .newlock, PUnit.unit⟩ : (thrSig 𝔸 S).Act) κ) p m O :=
  SafeTot.fold (safeTF_newlock hs hR hm hj hn h)

/-- `acquire ℓ` is safe with no infinite run if its clause holds. -/
theorem safeTot_acquire {ℓ : 𝔸} {κ : (thrSig 𝔸 S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSig 𝔸 S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .acquire, ℓ⟩ : (thrSig 𝔸 S).Act) κ))
    {cl : LCell Fml} {p₀ : Part 𝔸 W Fml} (hh : cl.held = false)
    (hj : Join p₀ (cell W ℓ cl) p) (hb : tot → Below (lvl cl.fml) m O)
    (h : ∀ pR ∈ sem cl.fml, ∀ p₁ p', Join p₀ (cell W ℓ (cl.setHeld true)) p₁ → Join p₁ pR p' →
      M.SafeTot tot sem lvl Q Sp (D ∪ supp pR) (κ PUnit.unit) p' m (insert (lvl cl.fml) O)) :
    M.SafeTot tot sem lvl Q Sp D (Tree.node (⟨.inr .acquire, ℓ⟩ : (thrSig 𝔸 S).Act) κ) p m O :=
  SafeTot.fold (safeTF_acquire hs hh hj hb h)

/-- `release ℓ` is safe with no infinite run if its clause holds. -/
theorem safeTot_release {ℓ : 𝔸} {κ : (thrSig 𝔸 S).R ⟨.inr .release, ℓ⟩ → Tree (thrSig 𝔸 S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .release, ℓ⟩ : (thrSig 𝔸 S).Act) κ))
    {cl : LCell Fml} {p₀ pR p₁ : Part 𝔸 W Fml} (hh : cl.held = true)
    (hj : Join p₀ (cell W ℓ cl) p) (hm : pR ∈ sem cl.fml) (hj' : Join pR p₁ p₀)
    (hn : tot → NoHeld pR)
    (h : ∀ p', Join p₁ (cell W ℓ (cl.setHeld false)) p' →
      M.SafeTot tot sem lvl Q Sp D (κ PUnit.unit) p' m (O.erase (lvl cl.fml))) :
    M.SafeTot tot sem lvl Q Sp D (Tree.node (⟨.inr .release, ℓ⟩ : (thrSig 𝔸 S).Act) κ) p m O :=
  SafeTot.fold (safeTF_release hs hh hj hm hj' hn h)

/-- `destroy ℓ` is safe with no infinite run if its clause holds. -/
theorem safeTot_destroy {ℓ : 𝔸} {κ : (thrSig 𝔸 S).R ⟨.inr .destroy, ℓ⟩ → Tree (thrSig 𝔸 S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .destroy, ℓ⟩ : (thrSig 𝔸 S).Act) κ))
    {Rf : Fml} {p₀ : Part 𝔸 W Fml} (hj : Join p₀ (cell W ℓ (LCell.full false Rf)) p)
    (h : ∀ pR ∈ sem Rf, ∀ p', Join p₀ pR p' →
      M.SafeTot tot sem lvl Q Sp (D ∪ supp pR) (κ PUnit.unit) p' m O) :
    M.SafeTot tot sem lvl Q Sp D (Tree.node (⟨.inr .destroy, ℓ⟩ : (thrSig 𝔸 S).Act) κ) p m O :=
  SafeTot.fold (safeTF_destroy hs hj h)

end Nodes

/-! ## A node with the same action and other subtrees -/

/-- One unfolding of a node, from one unfolding of a node with the same action.  The subtrees of
the first node are in `R₀`; those of the other node are asked to be in `R`: for the postconditions
of the node, at its level, and, for the child of a `fork`, for the postconditions of a child, at
the level of its formula and with no lock. -/
theorem SafeTF.node_map {R₀ : SafeRel 𝔸 S W Fml X} {R : SafeRel 𝔸 S W Fml Y}
    {Q : PostT 𝔸 W Fml X} {Q' : PostT 𝔸 W Fml Y} {Sp Sp' : PostP 𝔸 W Fml} {D : Finset 𝔸}
    {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    {a : (thrSig 𝔸 S).Act} {κ : (thrSig 𝔸 S).R a → Tree (thrSig 𝔸 S).R X}
    {κ' : (thrSig 𝔸 S).R a → Tree (thrSig 𝔸 S).R Y}
    (hsup : Supports (↑D : Set 𝔸) (Tree.node a κ'))
    (hF : M.SafeTF tot sem lvl R₀ Q Sp D (Tree.node a κ) p m O)
    (hstop : p ∈ Sp O D → p ∈ Sp' O D)
    (hmain : ∀ D' r p' O', D ⊆ D' → R₀ Q Sp D' (κ r) p' m O' → R Q' Sp' D' (κ' r) p' m O')
    (hchild : ∀ D' r p' (Qf : Fml), D ⊆ D' →
      R₀ (fun _ _ => ∅) (stopPost tot sem Qf) D' (κ r) p' (lvl Qf) ∅ →
      R (fun _ _ => ∅) (stopPost tot sem Qf) D' (κ' r) p' (lvl Qf) ∅) :
    M.SafeTF tot sem lvl R Q' Sp' D (Tree.node a κ') p m O :=
  SafeTF.proof_node_map hsup hF hstop hmain hchild

/-! ## Weaker postconditions -/

/-- Weaker postconditions.  A child of a `fork` keeps its own. -/
theorem SafeT.conseq {Q Q' : PostT 𝔸 W Fml X} {Sp Sp' : PostP 𝔸 W Fml} {D : Finset 𝔸}
    {c : Tree (thrSig 𝔸 S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hs : M.SafeT tot sem lvl Q Sp D c p m O) (hQ : ∀ O D, Q O D ⊆ Q' O D)
    (hS : ∀ O D, Sp O D ⊆ Sp' O D) : M.SafeT tot sem lvl Q' Sp' D c p m O :=
  SafeT.proof_conseq hs hQ hS

/-- Weaker postconditions, for the least relation. -/
theorem SafeTot.conseq {Q Q' : PostT 𝔸 W Fml X} {Sp Sp' : PostP 𝔸 W Fml} {D : Finset 𝔸}
    {c : Tree (thrSig 𝔸 S).R X} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hs : M.SafeTot tot sem lvl Q Sp D c p m O) (hQ : ∀ O D, Q O D ⊆ Q' O D)
    (hS : ∀ O D, Sp O D ⊆ Sp' O D) : M.SafeTot tot sem lvl Q' Sp' D c p m O :=
  SafeTot.proof_conseq hs hQ hS

/-! ## Sequencing -/

/-- Sequencing.  The second tree is safe from each part of the postcondition of the first,
whatever names the first has shown, at the level of the first and with the lockset at which the
first ended.  The postcondition at `stop` is the same: `stop ; d` is `stop`.  A child of a `fork`
of the first tree does not return, so nothing is asked of the second tree for it. -/
theorem SafeT.bind {D : Finset 𝔸} {c : Tree (thrSig 𝔸 S).R X} {d : X → Tree (thrSig 𝔸 S).R Y}
    {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ} {Q : PostT 𝔸 W Fml X}
    {Q' : PostT 𝔸 W Fml Y} {Sp : PostP 𝔸 W Fml}
    {sd : Finset 𝔸} (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D)
    (hc : M.SafeT tot sem lvl Q Sp D c p m O)
    (hk : ∀ O' D' x p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret x : Tree (thrSig 𝔸 S).R X) →
      (x, p') ∈ Q O' D' → M.SafeT tot sem lvl Q' Sp D' (d x) p' m O') :
    M.SafeT tot sem lvl Q' Sp D (Tree.bind c d) p m O :=
  SafeT.proof_bind hd hsd hc hk

/-- Sequencing, for the least relation: no run of the two trees in sequence is infinite. -/
theorem SafeTot.bind {D : Finset 𝔸} {c : Tree (thrSig 𝔸 S).R X}
    {d : X → Tree (thrSig 𝔸 S).R Y} {p : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    {Q : PostT 𝔸 W Fml X} {Q' : PostT 𝔸 W Fml Y} {Sp : PostP 𝔸 W Fml}
    {sd : Finset 𝔸} (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D)
    (hc : M.SafeTot tot sem lvl Q Sp D c p m O)
    (hk : ∀ O' D' x p', D ⊆ D' →
      Supports (↑D' : Set 𝔸) (Tree.ret x : Tree (thrSig 𝔸 S).R X) →
      (x, p') ∈ Q O' D' → M.SafeTot tot sem lvl Q' Sp D' (d x) p' m O') :
    M.SafeTot tot sem lvl Q' Sp D (Tree.bind c d) p m O :=
  SafeTot.proof_bind hd hsd hc hk

/-- One unfolding beside a frame.  The threads of `R` beside the frame are asked to be in `R'`,
for the postconditions beside the frame.  At `fork` the frame goes to the parent; the child keeps
its part and its postconditions.  The parts that are asked to have no held cell are not beside the
frame, so nothing is asked of the frame. -/
theorem SafeTF.frame {R R' : SafeRel 𝔸 S W Fml X} {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml}
    {D : Finset 𝔸} {c : Tree (thrSig 𝔸 S).R X} {p f pf : Part 𝔸 W Fml} {m : WithTop ℕ}
    {O : Finset ℕ} (hF : M.SafeTF tot sem lvl R Q Sp D c p m O) (hj : Join p f pf)
    (hmain : ∀ D' c' p' pf' O', Join p' f pf' → R Q Sp D' c' p' m O' →
      R' (framePostT Q f) (frameStop Sp f) D' c' pf' m O')
    (hchild : ∀ (Qf : Fml) D' c' p',
      R (fun _ _ => ∅) (stopPost tot sem Qf) D' c' p' (lvl Qf) ∅ →
      R' (fun _ _ => ∅) (stopPost tot sem Qf) D' c' p' (lvl Qf) ∅) :
    M.SafeTF tot sem lvl R' (framePostT Q f) (frameStop Sp f) D c pf m O :=
  SafeTF.proof_frame hF hj hmain hchild

/-- The frame rule: a part that the thread does not use is left as it is.  At `fork` the frame
goes to the parent; the child keeps its part and its postconditions. -/
theorem SafeT.frame {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml} {D : Finset 𝔸}
    {c : Tree (thrSig 𝔸 S).R X} {p f pf : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hs : M.SafeT tot sem lvl Q Sp D c p m O) (hj : Join p f pf) :
    M.SafeT tot sem lvl (framePostT Q f) (frameStop Sp f) D c pf m O :=
  SafeT.proof_frame hs hj

/-- The frame rule, for the least relation. -/
theorem SafeTot.frame {Q : PostT 𝔸 W Fml X} {Sp : PostP 𝔸 W Fml} {D : Finset 𝔸}
    {c : Tree (thrSig 𝔸 S).R X} {p f pf : Part 𝔸 W Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hs : M.SafeTot tot sem lvl Q Sp D c p m O) (hj : Join p f pf) :
    M.SafeTot tot sem lvl (framePostT Q f) (frameStop Sp f) D c pf m O :=
  SafeTot.proof_frame hs hj

/-! ## Loops -/

/-- The rule for loops: the body is safe from each part of the invariant, for the postcondition
of the loop or the invariant again.  The invariant depends on the lockset, as a postcondition
does.  A loop that does not end is safe.  In the total mode `⊥` is not safe, so the loop is asked
not to be `⊥` from a state of the invariant: its rounds that perform no action are finitely many.
A child of a `fork` of the body runs the rest of the loop; it does not return, so nothing is asked
of the loop for it. -/
theorem SafeT.dagger {c : X → Tree (thrSig 𝔸 S).R (Y ⊕ X)} {sc : Finset 𝔸}
    (hcs : FunSupports (↑sc : Set 𝔸) c) {Q : PostT 𝔸 W Fml Y} {J : PostT 𝔸 W Fml X}
    {Sp : PostP 𝔸 W Fml} {m : WithTop ℕ}
    (hbot : tot → ∀ O D x p, sc ⊆ D →
      Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSig 𝔸 S).R X) → (x, p) ∈ J O D →
      Tree.dagger c x ≠ ⊥)
    (hc : ∀ O D x p, sc ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSig 𝔸 S).R X) →
      (x, p) ∈ J O D →
      M.SafeT tot sem lvl (fun O D => sumPost (Q O D) (J O D)) Sp D (c x) p m O)
    {D : Finset 𝔸} {x : X} {p : Part 𝔸 W Fml} {O : Finset ℕ} (hsc : sc ⊆ D)
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSig 𝔸 S).R X)) (hm : (x, p) ∈ J O D) :
    M.SafeT tot sem lvl Q Sp D (Tree.dagger c x) p m O :=
  SafeT.proof_dagger hcs hbot hc hsc hx hm

/-- The rule for loops with a variant: the body is safe with no infinite run from each part of
the invariant at `n`, for the postcondition of the loop or the invariant at some `n'` below `n`.
The order is well founded, so the loop ends: it is safe with no infinite run. -/
theorem SafeTot.dagger {ι : Type*} {r : ι → ι → Prop} (hr : WellFounded r)
    {c : X → Tree (thrSig 𝔸 S).R (Y ⊕ X)} {sc : Finset 𝔸}
    (hcs : FunSupports (↑sc : Set 𝔸) c) {Q : PostT 𝔸 W Fml Y} {J : ι → PostT 𝔸 W Fml X}
    {Sp : PostP 𝔸 W Fml} {m : WithTop ℕ}
    (hc : ∀ n O D x p, sc ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSig 𝔸 S).R X) →
      (x, p) ∈ J n O D →
      M.SafeTot tot sem lvl (fun O D => sumPost (Q O D) {y | ∃ n', r n' n ∧ y ∈ J n' O D}) Sp D
        (c x) p m O)
    {n : ι} {D : Finset 𝔸} {x : X} {p : Part 𝔸 W Fml} {O : Finset ℕ} (hsc : sc ⊆ D)
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSig 𝔸 S).R X)) (hm : (x, p) ∈ J n O D) :
    M.SafeTot tot sem lvl Q Sp D (Tree.dagger c x) p m O :=
  SafeTot.proof_dagger hr hcs hc hsc hx hm

end Machine

end SSA
