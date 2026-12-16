module

public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolFault.Defs
import Silmaril.Proofs.SSA.KrishnaswamiBridge.Thread.PoolFault

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolFault.lean
   Revision e62cbca451533ba53a47f62ce5b214cf3ce59a7f. See docs/ssa/ssa-v2/krishnaswami-bridge.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {D D' : Finset 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} {o : Option Fml}
  {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- Knowing more, there are fewer faults: fewer outcomes have new names apart from the names
known. -/
theorem ThrFault.mono (hD : D ⊆ D') (h : ThrFault M sem D' c p o) : ThrFault M sem D c p o :=
  ThrFault.proof_mono hD h

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem LFault.mono (hD : D ⊆ D') (h : LFault M sem D' σ) : LFault M sem D σ := by
  obtain ⟨t, c, p, ht, hf⟩ := h
  exact ⟨t, c, p, ht, hf.mono hD⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- **A fault of the pool is a fault of one of its threads.**  For an action that faults from the
whole, the frame is the rest of the pool. -/
theorem Fault.lfault (h : Fault M sem σ g) : LFault M sem D σ :=
  Fault.proof_lfault h

/-! ## What a thread with no fault has -/

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- At an action, a thread with no fault has the first half of the clause `base` of safety: with
any frame, the action does not fault, and each outcome whose new names avoid the names known
keeps the frame. -/
theorem not_thrFault_act {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (h : ¬ ThrFault M sem D (Tree.node ⟨.inl k, v⟩ κ) p o) {g w : W} (hj : Join p.1 g w) :
    M.step ⟨k, v⟩ w ≠ none ∧
      ∀ B b w', M.ActStep ⟨k, v⟩ w B b w' → Disjoint B D → ∃ h', Join h' g w' := by
  refine ⟨fun hn => h (.act rfl hj hn), fun B b w' hst hd => ?_⟩
  by_contra hn
  exact h (.frame rfl hj hst hd fun h' hj' => hn ⟨h', hj'⟩)

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- An action that faults from the part of the thread alone is a fault. -/
theorem ThrFault.of_step_none {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (h : M.step ⟨k, v⟩ p.1 = none) : ThrFault M sem D (Tree.node ⟨.inl k, v⟩ κ) p o :=
  ThrFault.proof_of_step_none h

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- At an action, a thread with no fault does not fault from its part alone. -/
theorem not_thrFault_step {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (h : ¬ ThrFault M sem D (Tree.node ⟨.inl k, v⟩ κ) p o) : M.step ⟨k, v⟩ p.1 ≠ none :=
  proof_not_thrFault_step h

omit [Nominal 𝔸 X] in
/-- For an action with the frame property whose names are known, there is no more: the thread
has no fault exactly if the action does not fault from its part alone. -/
theorem not_thrFault_iff_step {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hM : M.PersAct ⟨k, v⟩) (hv : supp v ⊆ D) :
    ¬ ThrFault M sem D (Tree.node ⟨.inl k, v⟩ κ) p o ↔ M.step ⟨k, v⟩ p.1 ≠ none :=
  proof_not_thrFault_iff_step hM hv

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem not_thrFault_fork {P Q : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Q)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (h : ¬ ThrFault M sem D (Tree.node ⟨.inr .fork, (P, Q)⟩ κ) p o) :
    Precise sem P ∧ ∃ pc pp : Part 𝔸 W Fml, pc ∈ sem P ∧ Join pc pp p := by
  by_contra hn
  exact h (.fork rfl hn)

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem not_thrFault_stop
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (h : ¬ ThrFault M sem D (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ) p o) :
    ∃ Q, o = some Q ∧ p ∈ sem Q := by
  by_contra hn
  exact h (.stop rfl fun Q hQ hp => hn ⟨Q, hQ, hp⟩)

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem not_thrFault_join {a : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .join, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (h : ¬ ThrFault M sem D (Tree.node ⟨.inr .join, a⟩ κ) p o) :
    ∃ (Q : Fml) (p₀ : Part 𝔸 W Fml), Join p₀ (hdl W a Q) p := by
  by_contra hn
  exact h (.join rfl hn)

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem not_thrFault_detach {a : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .detach, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (h : ¬ ThrFault M sem D (Tree.node ⟨.inr .detach, a⟩ κ) p o) :
    ∃ (Q : Fml) (p₀ : Part 𝔸 W Fml), Join p₀ (hdl W a Q) p ∧ ∀ pq ∈ sem Q, pq = emp := by
  by_contra hn
  exact h (.detach rfl hn)

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem not_thrFault_newlock {R : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .newlock, R⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (h : ¬ ThrFault M sem D (Tree.node ⟨.inr .newlock, R⟩ κ) p o) :
    Precise sem R ∧ ∃ pR p₀ : Part 𝔸 W Fml, pR ∈ sem R ∧ Join pR p₀ p := by
  by_contra hn
  exact h (.newlock rfl hn)

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem not_thrFault_acquire {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (h : ¬ ThrFault M sem D (Tree.node ⟨.inr .acquire, ℓ⟩ κ) p o) :
    ∃ (cl : LCell Fml) (p₀ : Part 𝔸 W Fml), cl.held = false ∧ Join p₀ (cell W ℓ cl) p := by
  by_contra hn
  exact h (.acquire rfl hn)

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem not_thrFault_release {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .release, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (h : ¬ ThrFault M sem D (Tree.node ⟨.inr .release, ℓ⟩ κ) p o) :
    ∃ (cl : LCell Fml) (p₀ pR p₁ : Part 𝔸 W Fml), cl.held = true ∧
      Join p₀ (cell W ℓ cl) p ∧ pR ∈ sem cl.fml ∧ Join pR p₁ p₀ := by
  by_contra hn
  exact h (.release rfl hn)

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem not_thrFault_destroy {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .destroy, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (h : ¬ ThrFault M sem D (Tree.node ⟨.inr .destroy, ℓ⟩ κ) p o) :
    ∃ (R : Fml) (p₀ : Part 𝔸 W Fml), Join p₀ (cell W ℓ (LCell.full false R)) p := by
  by_contra hn
  exact h (.destroy rfl hn)

/-! ## Safety gives no fault -/

/-- **A safe thread does not fault**, if a part that it may stop with is in the formula of its
run token. -/
theorem _root_.SSA.Machine.SafeDRev.not_thrFault {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} (hs : M.SafeDRev sem Q Sp D c p)
    (ho : ∀ p' ∈ Sp D, ∃ Qf, o = some Qf ∧ p' ∈ sem Qf) : ¬ ThrFault M sem D c p o :=
  _root_.SSA.Machine.SafeDRev.proof_not_thrFault hs ho

variable {Qr : 𝔸 → Finset 𝔸 → Set (X × Part 𝔸 W Fml)}

/-- **No thread of a good pool faults.**  This is `GoodQRev.not_fault` for the fault of a thread. -/
theorem GoodQRev.not_lfault (hG : GoodQRev M sem Qr D σ g) : ¬ LFault M sem D σ := by
  rintro ⟨t, c, p, ht, hf⟩
  exact (hG.safe t c p ht).not_thrFault (fun _ h => h) hf

/-- No run of a good pool, along any trace, comes to a fault of a thread. -/
theorem GoodRev.run_not_lfault {e : List (MvLbl 𝔸 W Fml X × Part 𝔸 W Fml)} (hG : GoodRev M sem D σ g)
    (hr : Run M sem D σ g e D' σ' g') : ¬ LFault M sem D' σ' :=
  GoodQRev.not_lfault (GoodRev.run hr hG)

end Pool

end SSA
