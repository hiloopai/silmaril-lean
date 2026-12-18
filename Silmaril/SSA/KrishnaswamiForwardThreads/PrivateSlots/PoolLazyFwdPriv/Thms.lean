module

public import Silmaril.SSA.KrishnaswamiForwardThreads.PrivateSlots.PoolLazyFwdPriv.Defs
import Silmaril.Proofs.SSA.KrishnaswamiForwardThreads.PrivateSlots.PoolLazyFwdPriv

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdPriv.lean
   Revision 3d458426bf8193e9c250397f91c85c21fafa2091. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V3d458426.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.SC.Pool (LibSt tk)

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

/-- `PrivOk` for fewer threads of the rest. -/
theorem PrivOk.anti {T : Tbl 𝔸 W Fml} {A P P' : Finset 𝔸} (h : PrivOk sem T A P)
    (hP : P' ⊆ P) : PrivOk sem T A P' :=
  PrivOk.proof_anti h hP

/-- By (F⁺): if one part of a formula has its tokens among those of a part with no token in `A`, no
part of the formula has one. -/
theorem fwdp_tokSame (hS : SSA.SC.Pool.TokSame sem) {φ : Fml} {pq p : Part 𝔸 W Fml} {A : Finset 𝔸}
    (hq : pq ∈ sem φ) (hsub : tk pq ⊆ tk p) (hp : Disjoint (tkn p) A) :
    ∀ r ∈ sem φ, Disjoint (tkn r) A :=
  proof_fwdp_tokSame hS hq hsub hp

/-- `PrivOk` after a line of `TAct` done with a part that has no token in `A`. -/
theorem fwdp_tact (hS : SSA.SC.Pool.TokSame sem) {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml}
    {l : SSA.Pool.Lbl 𝔸 W Fml} {A P : Finset 𝔸} (h : TAct sem T p l T' p') (hT : PrivOk sem T A P)
    (hp : Disjoint (tkn p) A) (hf : ∀ a Q, l = .fork a Q → a ∉ P) : PrivOk sem T' A P :=
  proof_fwdp_tact hS h hT hp hf

/-- `PrivOk` after a line of `EAct` done with a part that has no token in `A`. -/
theorem fwdp_eact (hS : SSA.SC.Pool.TokSame sem) {T T' : Tbl 𝔸 W Fml} {g g' : Part 𝔸 W Fml}
    {l : SSA.Pool.Lbl 𝔸 W Fml} {A P : Finset 𝔸} (h : EAct sem T g l T' g') (hT : PrivOk sem T A P)
    (hg : Disjoint (tkn g) A) (hf : ∀ a Q, l = .fork a Q → a ∉ P) : PrivOk sem T' A P :=
  proof_fwdp_eact hS h hT hg hf

/-- The clause `cpHeld` after the locks of the table of the lazy pool change: each lock after was
there with the same formula, or is of `B`, which has no lock of the own table. -/
theorem fwdp_cpHeld {O T T' : Tbl 𝔸 W Fml} {A B : Finset 𝔸}
    (h : ∀ (ℓ : 𝔸) (R : Fml), O.lk.val ℓ = some (R, .held) → ℓ ∉ A →
      ∀ (R' : Fml) (e : LockE (Part 𝔸 W Fml)), T.lk.val ℓ = some (R', e) → R' = R)
    (hT : ∀ (n : 𝔸) (φ : Fml) (e : LockE (Part 𝔸 W Fml)), T'.lk.val n = some (φ, e) →
      (∃ e₀, T.lk.val n = some (φ, e₀)) ∨ n ∈ B)
    (hB : Disjoint B O.lk.dom) :
    ∀ (ℓ : 𝔸) (R : Fml), O.lk.val ℓ = some (R, .held) → ℓ ∉ A →
      ∀ (R' : Fml) (e : LockE (Part 𝔸 W Fml)), T'.lk.val ℓ = some (R', e) → R' = R :=
  proof_fwdp_cpHeld h hT hB

/-- The tokens of a slot of a pool whose names are known are known. -/
theorem fwdp_slot_known [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml X} {q : E.Q} (hK : Known E D σ q) {i : Slot 𝔸} (hi : i ∈ σ.slots) :
    tkn (σ.part (E.part q) i) ⊆ D :=
  proof_fwdp_slot_known hK hi

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

/-- **`PrivOk` after a step**, if no slot before has a token in `A` and the step makes no id of
`P`. -/
theorem fwdp_step (hS : SSA.SC.Pool.TokSame sem) {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸}
    {B N A P : Finset 𝔸} (h : Step M sem σ g t B N σ') (hT : PrivOk sem σ.toTbl A P)
    (hs : ∀ i ∈ σ.slots, Disjoint (tkn (σ.part g i)) A) (hBP : Disjoint B P) :
    PrivOk sem σ'.toTbl A P :=
  proof_fwdp_step hS h hT hs hBP

/-- **`PrivOk` after a move**, if the part of the environment has no token in `A` and the move makes
no id of `P`. -/
theorem fwdp_move (hS : SSA.SC.Pool.TokSame sem) {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml}
    {l : MvLbl 𝔸 W Fml X} {A P : Finset 𝔸} (h : Move sem σ g l σ' g')
    (hT : PrivOk sem σ.toTbl A P) (hg : Disjoint (tkn g) A) (hm : Disjoint l.made P) :
    PrivOk sem σ'.toTbl A P :=
  proof_fwdp_move hS h hT hg hm

/-- A lock after a step was there with the same formula, or the step made it. -/
theorem fwdp_step_lk {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g t B N σ') {n : 𝔸} {φ : Fml} {e : LockE (Part 𝔸 W Fml)}
    (hl : σ'.lk.val n = some (φ, e)) : (∃ e₀, σ.lk.val n = some (φ, e₀)) ∨ n ∈ B :=
  proof_fwdp_step_lk h hl

/-- A lock after a move was there with the same formula, or the move made it. -/
theorem fwdp_move_lk {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (h : Move sem σ g l σ' g') {n : 𝔸} {φ : Fml} {e : LockE (Part 𝔸 W Fml)}
    (hl : σ'.lk.val n = some (φ, e)) : (∃ e₀, σ.lk.val n = some (φ, e₀)) ∨ n ∈ l.made :=
  proof_fwdp_move_lk h hl

/-- A lock held after a step was held before with the same formula, or free before with it (an
`acquire`), or the step made it. -/
theorem fwdp_step_held {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g t B N σ') {n : 𝔸} {R : Fml} (hl : σ'.lk.val n = some (R, .held)) :
    σ.lk.val n = some (R, .held) ∨ n ∈ B ∨ ∃ r, σ.lk.val n = some (R, .free r) :=
  proof_fwdp_step_held h hl

/-- A step of a thread at a `release ℓ` leaves the lock `ℓ` not held. -/
theorem fwdp_release_free {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t ℓ : 𝔸}
    {B N : Finset 𝔸} (h : Step M sem σ g t B N σ')
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .release, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (h3 : σ.pool.val t = some (Tree.node ⟨.inr .release, ℓ⟩ κ, p)) (R : Fml) :
    σ'.lk.val ℓ ≠ some (R, .held) :=
  proof_fwdp_release_free h h3 R

/-- **A lock held after a step in the own table** (`LzThr.own`) was held before with the same
formula, or free before with it (an `acquire`), or the step made it.  A deferred `release` leaves its
lock free. -/
theorem fwdp_own_held {σ₂ σ₂' : Cfg 𝔸 S W Fml X} {P : Finset 𝔸} {s : 𝔸} {T₁ : Tbl 𝔸 W Fml}
    {k₀ g : Part 𝔸 W Fml} {B N : Finset 𝔸} (hk : OwnKind σ₂ P s T₁ k₀)
    (hst : Step M sem (σ₂.withTbl T₁) g s B N σ₂') {n : 𝔸} {R : Fml}
    (hl : σ₂'.lk.val n = some (R, .held)) :
    σ₂.lk.val n = some (R, .held) ∨ n ∈ B ∨ ∃ r, σ₂.lk.val n = some (R, .free r) :=
  proof_fwdp_own_held hk hst hl

omit [Nominal 𝔸 X] in
/-- The threads of a pool after a step are those before and the names that the step makes. -/
theorem fwdp_step_pool {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g t B N σ') : σ'.pool.dom ⊆ σ.pool.dom ∪ B :=
  proof_fwdp_step_pool h

omit [Nominal 𝔸 X] in
/-- The threads of the rest after a step beside a table that makes no entry are among those
before. -/
theorem fwdp_bstep_pool {σ σ' : Cfg 𝔸 S W Fml X} {t : 𝔸} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}
    (h : BStep M sem σ t B N l σ') (hm : l.made = ∅) : σ'.pool.dom ⊆ σ.pool.dom :=
  proof_fwdp_bstep_pool h hm

omit [Nominal 𝔸 X] in
/-- The locks of the rest after a step beside a table are those before. -/
theorem fwdp_bstep_lk {σ σ' : Cfg 𝔸 S W Fml X} {t : 𝔸} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}
    (h : BStep M sem σ t B N l σ') : σ'.lk = σ.lk :=
  proof_fwdp_bstep_lk h

end

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

variable [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Zr]

/-- The entries that the rest made, the threads of the rest and its locks are known on the lazy
side. -/
theorem FwdAt.lz_known {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x r l) :
    x.priv ⊆ l.1 ∧ x.pool.pool.dom ⊆ l.1 ∧ x.pool.lk.dom ⊆ l.1 :=
  FwdAt.proof_lz_known hat

/-- **No key of the lazy pool is an entry that the rest made**: before the result of the round is
taken the rest made none; after it, `BackInv.privApart` and `BackInv.privThr`, and the lazy pool has no
result. -/
theorem FwdAt.priv_keys {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {own : W → Finset 𝔸}
    {G : Finset 𝔸} {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
    {F : E.Q → Prop} {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {θ : FinPerm 𝔸}
    {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸} {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
    {r : Finset 𝔸 × Cfg 𝔸 S W Fml Zr × (Env.goOn M sem E F d).Q}
    {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}
    (hat : FwdAt M sem E own G Rs F τz d θ pre gh x r l) :
    Disjoint (l.2.1.pool.dom ∪ l.2.1.out.dom ∪ l.2.1.lk.dom ∪ l.2.1.th.dom) x.priv :=
  FwdAt.proof_priv_keys hat

end

end SSA.V3d458426.SC.Pool
