module

public import Silmaril.SSA.Krishnaswami.Model.RAMachine.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Model.RAMachine

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/RAMachine.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

open RA

variable {𝔸 𝕍 : Type} [DecidableEq 𝔸] [Nominal 𝔸 𝕍]

namespace RA

/-! ### They are equivariant -/

theorem readF_smul (π : FinPerm 𝔸) (x : 𝔸) (c₁ c₂ : Cell 𝔸 𝕍) (b : 𝕍) (c₁' : Cell 𝔸 𝕍)
    (o₂ : Option (Cell 𝔸 𝕍)) (h : readF x c₁ c₂ b c₁' o₂) :
    readF (π x) (π • c₁) (π • c₂) (π • b) (π • c₁') (π • o₂) :=
  proof_readF_smul π x c₁ c₂ b c₁' o₂ h

theorem writeF_smul (π : FinPerm 𝔸) (x : 𝔸) (v : 𝕍) (c₁ c₂ : Cell 𝔸 𝕍) (b : Unit)
    (c₁' : Cell 𝔸 𝕍) (o₂ : Option (Cell 𝔸 𝕍)) (h : writeF x v c₁ c₂ b c₁' o₂) :
    writeF (π x) (π • v) (π • c₁) (π • c₂) (π • b) (π • c₁') (π • o₂) :=
  proof_writeF_smul π x v c₁ c₂ b c₁' o₂ h

theorem casF_smul (π : FinPerm 𝔸) (x : 𝔸) (v v' : 𝕍) (c₁ c₂ : Cell 𝔸 𝕍) (b : Bool)
    (c₁' : Cell 𝔸 𝕍) (o₂ : Option (Cell 𝔸 𝕍)) (h : casF x v v' c₁ c₂ b c₁' o₂) :
    casF (π x) (π • v) (π • v') (π • c₁) (π • c₂) (π • b) (π • c₁') (π • o₂) :=
  proof_casF_smul π x v v' c₁ c₂ b c₁' o₂ h

theorem joinF_smul (π : FinPerm 𝔸) (c₁ c₂ : Cell 𝔸 𝕍) (b : Unit) (c₁' : Cell 𝔸 𝕍)
    (o₂ : Option (Cell 𝔸 𝕍)) (h : joinF c₁ c₂ b c₁' o₂) :
    joinF (π • c₁) (π • c₂) (π • b) (π • c₁') (π • o₂) :=
  proof_joinF_smul π c₁ c₂ b c₁' o₂ h

omit [DecidableEq 𝔸] in
theorem allocF_smul (π : FinPerm 𝔸) (v : 𝕍) (c : Cell 𝔸 𝕍) :
    allocF (π • v) (π • c) = π • allocF v c :=
  proof_allocF_smul π v c

omit [DecidableEq 𝔸] in
theorem forkF_smul (π : FinPerm 𝔸) (c : Cell 𝔸 𝕍) :
    forkF (π • c) = π • forkF c :=
  proof_forkF_smul π c

/-! ### The cells after are functions of the cells before -/

theorem readF_fix {π : FinPerm 𝔸} {x : 𝔸} {c₁ c₂ : Cell 𝔸 𝕍} {b : 𝕍} {c₁' : Cell 𝔸 𝕍}
    {o₂ : Option (Cell 𝔸 𝕍)} (h : readF x c₁ c₂ b c₁' o₂) (h₁ : π • c₁ = c₁) (h₂ : π • c₂ = c₂) :
    π • b = b ∧ π • c₁' = c₁' ∧ π • o₂ = o₂ :=
  proof_readF_fix h h₁ h₂

theorem writeF_fix {π : FinPerm 𝔸} {x : 𝔸} {v : 𝕍} {c₁ c₂ : Cell 𝔸 𝕍} {b : Unit}
    {c₁' : Cell 𝔸 𝕍} {o₂ : Option (Cell 𝔸 𝕍)} (h : writeF x v c₁ c₂ b c₁' o₂) (hx : π x = x)
    (hv : π • v = v) (h₁ : π • c₁ = c₁) (h₂ : π • c₂ = c₂) :
    π • b = b ∧ π • c₁' = c₁' ∧ π • o₂ = o₂ :=
  proof_writeF_fix h hx hv h₁ h₂

theorem casF_fix {π : FinPerm 𝔸} {x : 𝔸} {v v' : 𝕍} {c₁ c₂ : Cell 𝔸 𝕍} {b : Bool}
    {c₁' : Cell 𝔸 𝕍} {o₂ : Option (Cell 𝔸 𝕍)} (h : casF x v v' c₁ c₂ b c₁' o₂) (hx : π x = x)
    (hv' : π • v' = v') (h₁ : π • c₁ = c₁) (h₂ : π • c₂ = c₂) :
    π • b = b ∧ π • c₁' = c₁' ∧ π • o₂ = o₂ :=
  proof_casF_fix h hx hv' h₁ h₂

theorem joinF_fix {π : FinPerm 𝔸} {c₁ c₂ : Cell 𝔸 𝕍} {b : Unit} {c₁' : Cell 𝔸 𝕍}
    {o₂ : Option (Cell 𝔸 𝕍)} (h : joinF c₁ c₂ b c₁' o₂) (h₁ : π • c₁ = c₁) (h₂ : π • c₂ = c₂) :
    π • b = b ∧ π • c₁' = c₁' ∧ π • o₂ = o₂ :=
  proof_joinF_fix h h₁ h₂

omit [DecidableEq 𝔸] in
theorem allocF_fix {v : 𝕍} {c c' : Cell 𝔸 𝕍} {π : FinPerm 𝔸} (h : allocF v c = some c')
    (hc : π • c = c) (hv : π • v = v) : π • c' = c' :=
  proof_allocF_fix h hc hv

omit [DecidableEq 𝔸] in
theorem forkF_fix {c c' : Cell 𝔸 𝕍} {π : FinPerm 𝔸} (h : forkF c = some c') (hc : π • c = c) :
    π • c' = c' :=
  proof_forkF_fix h hc

end RA

variable [Infinite 𝔸]

/-! ## The steps -/

theorem RA.step_read (τ x : 𝔸) (w : Store 𝔸 𝕍) :
    (raMachine 𝔸 𝕍).step ⟨RKind.read, (τ, x)⟩ w = relStep (B := 𝕍) (Out τ x (readF x)) w :=
  RA.proof_step_read τ x w

theorem RA.step_write (τ x : 𝔸) (v : 𝕍) (w : Store 𝔸 𝕍) :
    (raMachine 𝔸 𝕍).step ⟨RKind.write, (τ, x, v)⟩ w =
      relStep (B := Unit) (Out τ x (writeF x v)) w :=
  RA.proof_step_write τ x v w

theorem RA.step_cas (τ x : 𝔸) (v v' : 𝕍) (w : Store 𝔸 𝕍) :
    (raMachine 𝔸 𝕍).step ⟨RKind.cas, (τ, x, v, v')⟩ w =
      relStep (B := Bool) (Out τ x (casF x v v')) w :=
  RA.proof_step_cas τ x v v' w

theorem RA.step_alloc (τ : 𝔸) (v : 𝕍) (w : Store 𝔸 𝕍) :
    (raMachine 𝔸 𝕍).step ⟨RKind.alloc, (τ, v)⟩ w = newStep τ (supp v) (allocF v) w :=
  RA.proof_step_alloc τ v w

theorem RA.step_fork (τ : 𝔸) (w : Store 𝔸 𝕍) :
    (raMachine 𝔸 𝕍).step ⟨RKind.fork, τ⟩ w = newStep τ ∅ forkF w :=
  RA.proof_step_fork τ w

theorem RA.step_join (τ τ' : 𝔸) (w : Store 𝔸 𝕍) :
    (raMachine 𝔸 𝕍).step ⟨RKind.join, (τ, τ')⟩ w = relStep (B := Unit) (Out τ τ' joinF) w :=
  RA.proof_step_join τ τ' w

theorem RA.step_ch (t : Unit) (w : Store 𝔸 𝕍) :
    (raMachine 𝔸 𝕍).step ⟨RKind.ch, t⟩ w =
      some ({o | o = Res.mk ∅ (true, w) ∨ o = Res.mk ∅ (false, w)} :
        Set (Res 𝔸 (Bool × Store 𝔸 𝕍))) :=
  RA.proof_step_ch t w

/-! ## Equivariance -/

/-- The release/acquire machine is equivariant. -/
theorem ra_equivariant : (raMachine 𝔸 𝕍).Equivariant :=
  proof_ra_equivariant

/-! ## Names: (I8) -/

theorem RA.supp_bool (b : Bool) : supp (𝔸 := 𝔸) b = ∅ :=
  RA.proof_supp_bool b

/-- A permutation that fixes the names of an action fixes its argument. -/
theorem RA.act_arg_fix {k : RKind} {arg : RArg 𝔸 𝕍 k} {π : FinPerm 𝔸}
    (hπ : ∀ n ∈ supp (𝔸 := 𝔸) (⟨k, arg⟩ : (raSig 𝔸 𝕍).Act), π n = n) : π • arg = arg :=
  RA.proof_act_arg_fix hπ

theorem RA.supp_val_subset_alloc (τ : 𝔸) (v : 𝕍) :
    supp (𝔸 := 𝔸) v ⊆ supp (𝔸 := 𝔸) (⟨RKind.alloc, (τ, v)⟩ : (raSig 𝔸 𝕍).Act) :=
  RA.proof_supp_val_subset_alloc τ v

/-- The release/acquire machine invents no name: (I8). -/
theorem ra_noInvent : (raMachine 𝔸 𝕍).NoInvent :=
  proof_ra_noInvent

/-! ## Every action is local: (I9) -/

/-- Every action of the release/acquire machine is local: (I9). -/
theorem ra_localAct : ∀ a : (raSig 𝔸 𝕍).Act, (raMachine 𝔸 𝕍).LocalAct a :=
  proof_ra_localAct

/-! ## Faults, and no blocking: (I0) -/

/-- No action of the release/acquire machine is blocked. -/
theorem ra_not_blocked (a : (raSig 𝔸 𝕍).Act) (w : Store 𝔸 𝕍) :
    (raMachine 𝔸 𝕍).step a w ≠ some ∅ :=
  proof_ra_not_blocked a w

/-- A `read` faults unless the thread has a view, the location has a history, and the history
has a message that the view has not passed. -/
theorem RA.read_ne_none_iff {τ x : 𝔸} {w : Store 𝔸 𝕍} :
    (raMachine 𝔸 𝕍).step ⟨RKind.read, (τ, x)⟩ w ≠ none ↔
      ∃ V H t m, w.val τ = some (.view V) ∧ w.val x = some (.hist H) ∧ V.ts x ≤ t ∧
        H.msg t = some m :=
  RA.proof_read_ne_none_iff

/-- A `write` faults only if the thread has no view or the location has no history: there is
always a timestamp to choose. -/
theorem RA.write_ne_none_iff {τ x : 𝔸} {v : 𝕍} {w : Store 𝔸 𝕍} :
    (raMachine 𝔸 𝕍).step ⟨RKind.write, (τ, x, v)⟩ w ≠ none ↔
      ∃ V H, w.val τ = some (.view V) ∧ w.val x = some (.hist H) :=
  RA.proof_write_ne_none_iff

/-- A `cas` faults where a `read` does: if a message can be read, the last message can be, and
the timestamp after it is free. -/
theorem RA.cas_ne_none_iff {τ x : 𝔸} {v v' : 𝕍} {w : Store 𝔸 𝕍} :
    (raMachine 𝔸 𝕍).step ⟨RKind.cas, (τ, x, v, v')⟩ w ≠ none ↔
      ∃ V H t m, w.val τ = some (.view V) ∧ w.val x = some (.hist H) ∧ V.ts x ≤ t ∧
        H.msg t = some m :=
  RA.proof_cas_ne_none_iff

/-- A `join` faults unless the two names are distinct and each has a view. -/
theorem RA.join_ne_none_iff {τ τ' : 𝔸} {w : Store 𝔸 𝕍} :
    (raMachine 𝔸 𝕍).step ⟨RKind.join, (τ, τ')⟩ w ≠ none ↔
      τ ≠ τ' ∧ ∃ V V', w.val τ = some (.view V) ∧ w.val τ' = some (.view V') :=
  RA.proof_join_ne_none_iff

/-- An `alloc` faults unless the thread has a view. -/
theorem RA.alloc_ne_none_iff {τ : 𝔸} {v : 𝕍} {w : Store 𝔸 𝕍} :
    (raMachine 𝔸 𝕍).step ⟨RKind.alloc, (τ, v)⟩ w ≠ none ↔ ∃ V, w.val τ = some (.view V) :=
  RA.proof_alloc_ne_none_iff

/-- A `fork` faults unless the thread has a view. -/
theorem RA.fork_ne_none_iff {τ : 𝔸} {w : Store 𝔸 𝕍} :
    (raMachine 𝔸 𝕍).step ⟨RKind.fork, τ⟩ w ≠ none ↔ ∃ V, w.val τ = some (.view V) :=
  RA.proof_fork_ne_none_iff

omit [Infinite 𝔸] [Nominal 𝔸 𝕍] in
/-- The two outcomes of `read(τ, x)` from that store: the thread reads either message. -/
theorem RA.twoMsg_out {τ x : 𝔸} (hne : τ ≠ x) (v : 𝕍) {t : ℕ} {Vm : View 𝔸}
    (hm : ((Hist.empty.add 0 (v, View.zero)).add 1 (v, View.zero.set x 1) : Hist 𝔸 𝕍).msg t =
      some (v, Vm)) :
    ∃ w', Out τ x (readF x) (twoMsg τ x v) v w' ∧
      w'.val τ = some (.view (View.zero ⊔ Vm)) :=
  RA.proof_twoMsg_out hne v hm

/-- From one state a `read` has two outcomes: it is not deterministic. -/
theorem RA.read_not_det {τ x : 𝔸} (hne : τ ≠ x) (v : 𝕍) :
    ∃ (w : Store 𝔸 𝕍) (O : Set (Res 𝔸 (𝕍 × Store 𝔸 𝕍))) (o₁ o₂ : Res 𝔸 (𝕍 × Store 𝔸 𝕍)),
      (raMachine 𝔸 𝕍).step ⟨RKind.read, (τ, x)⟩ w = some O ∧ o₁ ∈ O ∧ o₂ ∈ O ∧ o₁ ≠ o₂ :=
  RA.proof_read_not_det hne v

/-- A `read` changes the state: it is not read-only. -/
theorem RA.read_not_ro {τ x : 𝔸} (hne : τ ≠ x) (v : 𝕍) :
    ∃ (w : Store 𝔸 𝕍) (O : Set (Res 𝔸 (𝕍 × Store 𝔸 𝕍))) (w' : Store 𝔸 𝕍),
      (raMachine 𝔸 𝕍).step ⟨RKind.read, (τ, x)⟩ w = some O ∧ Res.mk ∅ (v, w') ∈ O ∧ w' ≠ w :=
  RA.proof_read_not_ro hne v

/-! ## The rule of `par` -/

/-- The rule of `par` for the release/acquire machine: no hypothesis is left on the machine. -/
theorem ra_par {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] {c₁ : Tree (raSig 𝔸 𝕍).R X}
    {c₂ : Tree (raSig 𝔸 𝕍).R Y} {P₁ P₂ : Set (Store 𝔸 𝕍)} {Q₁ : Set (X × Store 𝔸 𝕍)}
    {Q₂ : Set (Y × Store 𝔸 𝕍)} (t₁ : (raMachine 𝔸 𝕍).Thread (fun _ => True) c₁ P₁ Q₁)
    (t₂ : (raMachine 𝔸 𝕍).Thread (fun _ => True) c₂ P₂ Q₂) :
    (raMachine 𝔸 𝕍).Thread (fun _ => True) (raSched.inter c₁ c₂) (star P₁ P₂)
      (Machine.parPost 𝔸 Q₁ Q₂) :=
  Machine.Thread.inter raSched ra_equivariant Store.w1
    (fun a _ => (ra_localAct a).persAct) trivial t₁ t₂

section Ghost

variable {Srt : Type} {El : Srt → Type} [∀ s, Nominal 𝔸 (El s)]

/-- The rule of `par` for the release/acquire machine with ghost steps.  The actions of a
thread are those of a typed term, and the choice. -/
theorem ra_par_ghost {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y]
    {c₁ : Tree (ghostSig 𝔸 (raSig 𝔸 𝕍) El (Store 𝔸 𝕍)).R X}
    {c₂ : Tree (ghostSig 𝔸 (raSig 𝔸 𝕍) El (Store 𝔸 𝕍)).R Y} {P₁ P₂ : Set (Store 𝔸 𝕍)}
    {Q₁ : Set (X × Store 𝔸 𝕍)} {Q₂ : Set (Y × Store 𝔸 𝕍)}
    (t₁ : ((raMachine 𝔸 𝕍).withGhost El).Thread
      (fun a => Machine.GAct El (raMachine 𝔸 𝕍) a ∨ a = (raSched.ghost El).ch) c₁ P₁ Q₁)
    (t₂ : ((raMachine 𝔸 𝕍).withGhost El).Thread
      (fun a => Machine.GAct El (raMachine 𝔸 𝕍) a ∨ a = (raSched.ghost El).ch) c₂ P₂ Q₂) :
    ((raMachine 𝔸 𝕍).withGhost El).Thread
      (fun a => Machine.GAct El (raMachine 𝔸 𝕍) a ∨ a = (raSched.ghost El).ch)
      ((raSched.ghost El).inter c₁ c₂) (star P₁ P₂) (Machine.parPost 𝔸 Q₁ Q₂) :=
  Machine.Thread.inter (raSched.ghost El) (Machine.withGhost_equivariant ra_equivariant)
    Store.w1
    (fun a h => (raSched.ghost El).ghost_persAct Store.w1 a h) (Or.inr rfl) t₁ t₂

end Ghost

end SSA
