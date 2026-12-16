module

public import Silmaril.SSA.Krishnaswami.Model.RAModel.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Model.RAModel.Part1

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/RAModel.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace RA

variable {𝔸 𝕍 : Type} [DecidableEq 𝔸] [Nominal 𝔸 𝕍]

/-! ## Well-formed stores are an invariant that parts inherit -/

omit [DecidableEq 𝔸] in
theorem Cell.hasView_of_smul {π : FinPerm 𝔸} {c : Cell 𝔸 𝕍} {V : View 𝔸}
    (h : (π • c).HasView V) : c.HasView (π⁻¹ • V) :=
  Cell.proof_hasView_of_smul h

omit [DecidableEq 𝔸] in
/-- A permutation of a well-formed store is well formed. -/
theorem WF.smul (π : FinPerm 𝔸) {w : Store 𝔸 𝕍} (hw : WF w) : WF (π • w) :=
  WF.proof_smul π hw

/-- A part of a well-formed store is well formed. -/
theorem WF.down {h g w : Store 𝔸 𝕍} (hw : WF w) (hj : Join h g w) : WF h :=
  fun a c V ea hv y H ey => hw a c V (Store.join_val hj ea) hv y H (Store.join_val hj ey)

omit [DecidableEq 𝔸] [Nominal 𝔸 𝕍] in
theorem WF.empty : WF (Store.empty : Store 𝔸 𝕍) := fun a c V ea => by cases ea

variable (𝔸 𝕍) in
/-- The well-formed stores. -/
def wfInv : StInv 𝔸 (Store 𝔸 𝕍) where
  carrier := {w | WF w}
  emp_mem := WF.empty
  down := fun hj hw => WF.down hw hj
  smul_mem := fun π _ hw => WF.smul π hw

variable (𝔸 𝕍) in
/-- The well-formed stores, as states. -/
abbrev WStore : Type := (wfInv 𝔸 𝕍).St

theorem WStore.wf (x : WStore 𝔸 𝕍) : WF x.1 := x.2

omit [Nominal 𝔸 𝕍] in
theorem upd_self (σ : 𝔸 → Option 𝕍) (x : 𝔸) (o : Option 𝕍) : upd σ x o x = o :=
  proof_upd_self σ x o

omit [Nominal 𝔸 𝕍] in
theorem upd_ne (σ : 𝔸 → Option 𝕍) {x y : 𝔸} (o : Option 𝕍) (h : y ≠ x) : upd σ x o y = σ y :=
  proof_upd_ne σ o h

omit [Nominal 𝔸 𝕍] in
theorem upd_apply (σ : 𝔸 → Option 𝕍) (x : 𝔸) (o : Option 𝕍) (y : 𝔸) :
    upd σ x o y = if y = x then o else σ y := rfl

omit [DecidableEq 𝔸] [Nominal 𝔸 𝕍] in
theorem hunion_apply (σ₁ σ₂ : 𝔸 → Option 𝕍) (y : 𝔸) : hunion σ₁ σ₂ y = (σ₁ y).or (σ₂ y) :=
  proof_hunion_apply σ₁ σ₂ y

omit [DecidableEq 𝔸] [Nominal 𝔸 𝕍] in
/-- A store that is a heap for `τ` has the view of `τ` current. -/
theorem SC.current {w : Store 𝔸 𝕍} {τ : 𝔸} {σ : 𝔸 → Option 𝕍} (h : SC w τ σ) : Current w τ :=
  SC.proof_current h

omit [DecidableEq 𝔸] in
theorem Hist.last_smul {π : FinPerm 𝔸} {H : Hist 𝔸 𝕍} {T : ℕ} (h : H.Last T) :
    (π • H).Last T :=
  Hist.proof_last_smul h

omit [DecidableEq 𝔸] in
/-- A permutation of a store that is a heap. -/
theorem SC.smul (π : FinPerm 𝔸) {w : Store 𝔸 𝕍} {τ : 𝔸} {σ : 𝔸 → Option 𝕍} (h : SC w τ σ) :
    SC (π • w) (π τ) (fun y => π • σ (π⁻¹ y)) :=
  SC.proof_smul π h

/-- A permutation that fixes a support of the heap: the same heap, for the name it gives. -/
theorem SC.smul_fix {π : FinPerm 𝔸} {s : Finset 𝔸} {w : Store 𝔸 𝕍} {τ : 𝔸}
    {σ : 𝔸 → Option 𝕍} (hσ : FunSupports (↑s : Set 𝔸) σ) (hπ : ∀ a ∈ (↑s : Set 𝔸), π a = a)
    (h : SC w τ σ) : SC (π • w) (π τ) σ :=
  SC.proof_smul_fix hσ hπ h

omit [Nominal 𝔸 𝕍] in
/-- A view of a message of a well-formed store is behind a view that is at the last message. -/
theorem sup_ts_of_last {w : Store 𝔸 𝕍} (hw : WF w) {a : 𝔸} {c : Cell 𝔸 𝕍} {U V : View 𝔸}
    (ea : w.val a = some c) (hU : c.HasView U) {y : 𝔸} {H : Hist 𝔸 𝕍}
    (ey : w.val y = some (.hist H)) (hl : H.Last (V.ts y)) : (V ⊔ U).ts y = V.ts y :=
  proof_sup_ts_of_last hw ea hU ey hl

omit [Nominal 𝔸 𝕍] in
/-- `read`: the value of the heap, and the store is the same heap. -/
theorem SC.read {τ x : 𝔸} {w w' : Store 𝔸 𝕍} {b : 𝕍} {σ : 𝔸 → Option 𝕍} (hw : WF w)
    (hc : SC w τ σ) (h : Out τ x (readF x) w b w') : σ x = some b ∧ SC w' τ σ :=
  SC.proof_read hw hc h

omit [Nominal 𝔸 𝕍] in
/-- `write`: the store is the heap with the new value. -/
theorem SC.write {τ x : 𝔸} {v : 𝕍} {w w' : Store 𝔸 𝕍} {b : Unit} {σ : 𝔸 → Option 𝕍}
    (hc : SC w τ σ) (h : Out τ x (writeF x v) w b w') : SC w' τ (upd σ x (some v)) :=
  SC.proof_write hc h

omit [Nominal 𝔸 𝕍] in
/-- `cas`: it compares with the value of the heap, and writes as a heap does. -/
theorem SC.cas {τ x : 𝔸} {v v' : 𝕍} {w w' : Store 𝔸 𝕍} {b : Bool} {σ : 𝔸 → Option 𝕍}
    (hw : WF w) (hc : SC w τ σ) (h : Out τ x (casF x v v') w b w') :
    ∃ u, σ x = some u ∧ ((b = false ∧ u ≠ v ∧ SC w' τ σ) ∨
      (b = true ∧ u = v ∧ SC w' τ (upd σ x (some v')))) :=
  SC.proof_cas hw hc h

omit [Nominal 𝔸 𝕍] in
/-- `join(λ, τ)`, from a heap for `τ` beside a heap for `λ`: both heaps, for `λ`. -/
theorem SC.sync {τ l : 𝔸} {h p w w' : Store 𝔸 𝕍} {b : Unit} {σ₁ σ₂ : 𝔸 → Option 𝕍}
    (hw : WF w) (hj : Store.IsJoin h p w) (h₁ : SC h τ σ₁) (h₂ : SC p l σ₂)
    (ho : Out l τ joinF w b w') : SC w' l (hunion σ₁ σ₂) :=
  SC.proof_sync hw hj h₁ h₂ ho

end RA

open RA

variable {𝔸 𝕍 : Type} [DecidableEq 𝔸] [Nominal 𝔸 𝕍] [Infinite 𝔸]

/-! ## The machine on well-formed stores -/

variable (𝔸 𝕍) in
/-- The release/acquire machine on the well-formed stores. -/
noncomputable def raW : Machine 𝔸 (raSig 𝔸 𝕍) (WStore 𝔸 𝕍) := (raMachine 𝔸 𝕍).sub (wfInv 𝔸 𝕍)

/-- Every step keeps a store well formed. -/
theorem ra_keeps : (raMachine 𝔸 𝕍).Keeps (wfInv 𝔸 𝕍) :=
  fun _ _ _ _ _ _ hw hstep hmem hsub hda hdw => ra_wf_step hw hstep hmem hsub hda hdw

theorem raW_equivariant : (raW 𝔸 𝕍).Equivariant := Machine.sub_equivariant ra_equivariant

/-- (W1) for the well-formed stores. -/
theorem RA.WStore.w1 : NomSepAlg.W1 𝔸 (WStore 𝔸 𝕍) := (wfInv 𝔸 𝕍).w1 Store.w1

/-- (I9): every action is local on the well-formed stores. -/
theorem raW_localAct (a : (raSig 𝔸 𝕍).Act) : (raW 𝔸 𝕍).LocalAct a :=
  Machine.LocalAct.sub Store.w1 ra_keeps (ra_localAct a)

/-- The machine on the well-formed stores has a scheduler. -/
noncomputable def raWSched : (raW 𝔸 𝕍).Sched := Machine.Sched.sub raSched (wfInv 𝔸 𝕍)

/-- A `read` by a thread that has a view, of a location that has a history, does not fault. -/
theorem raW_read_ne_none {τ x : 𝔸} {w : WStore 𝔸 𝕍} {V : View 𝔸} {H : Hist 𝔸 𝕍}
    (e₁ : w.1.val τ = some (.view V)) (e₂ : w.1.val x = some (.hist H)) :
    (raW 𝔸 𝕍).step ⟨RKind.read, (τ, x)⟩ w ≠ none :=
  Machine.sub_step_ne_none.2 (read_ne_none_of_wf w.2 e₁ e₂)

/-- The rule of `par` for the memory on well-formed stores. -/
theorem raW_par {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] {c₁ : Tree (raSig 𝔸 𝕍).R X}
    {c₂ : Tree (raSig 𝔸 𝕍).R Y} {P₁ P₂ : Set (WStore 𝔸 𝕍)} {Q₁ : Set (X × WStore 𝔸 𝕍)}
    {Q₂ : Set (Y × WStore 𝔸 𝕍)} (t₁ : (raW 𝔸 𝕍).Thread (fun _ => True) c₁ P₁ Q₁)
    (t₂ : (raW 𝔸 𝕍).Thread (fun _ => True) c₂ P₂ Q₂) :
    (raW 𝔸 𝕍).Thread (fun _ => True) (raWSched.inter c₁ c₂) (star P₁ P₂)
      (Machine.parPost 𝔸 Q₁ Q₂) :=
  Machine.Thread.inter raWSched raW_equivariant RA.WStore.w1
    (fun a _ => (raW_localAct a).persAct) trivial t₁ t₂

/-- (I0): no action is blocked. -/
theorem raW_not_blocked (a : (raSig 𝔸 𝕍).Act) (x : WStore 𝔸 𝕍) :
    (raW 𝔸 𝕍).step a x ≠ some ∅ :=
  Machine.sub_step_ne_empty ra_keeps (ra_not_blocked a x.1)

namespace RA

omit [DecidableEq 𝔸] [Nominal 𝔸 𝕍] [Infinite 𝔸] in
theorem hunion_none {σ₁ σ₂ : 𝔸 → Option 𝕍} {y : 𝔸} (h : hunion σ₁ σ₂ y = none) :
    σ₁ y = none ∧ σ₂ y = none :=
  proof_hunion_none h

omit [DecidableEq 𝔸] [Nominal 𝔸 𝕍] [Infinite 𝔸] in
theorem hunion_left {σ₁ σ₂ : 𝔸 → Option 𝕍} {y : 𝔸} (h : σ₂ y = none) :
    hunion σ₁ σ₂ y = σ₁ y :=
  proof_hunion_left h

omit [DecidableEq 𝔸] [Nominal 𝔸 𝕍] [Infinite 𝔸] in
theorem hunion_right {σ₁ σ₂ : 𝔸 → Option 𝕍} {y : 𝔸} (h : σ₁ y = none) :
    hunion σ₁ σ₂ y = σ₂ y :=
  proof_hunion_right h

/-- The well-formed stores that are the heap `σ` for `τ`. -/
def scA (τ : 𝔸) (σ : 𝔸 → Option 𝕍) : Set (WStore 𝔸 𝕍) := {x | SC x.1 τ σ}

/-- The locations of the heap are names of the store. -/
theorem SC.dom {w : Store 𝔸 𝕍} {τ : 𝔸} {σ : 𝔸 → Option 𝕍} (h : SC w τ σ) {y : 𝔸}
    (hy : σ y ≠ none) : y ∈ supp (𝔸 := 𝔸) w :=
  SC.proof_dom h hy

/-- A heap with finitely many locations has finite support. -/
theorem funSupports_of_dom {σ : 𝔸 → Option 𝕍} {D : Finset 𝔸} (hD : ∀ y, σ y ≠ none → y ∈ D) :
    FunSupports (↑(D ∪ D.biUnion fun y => supp (σ y)) : Set 𝔸) σ :=
  proof_funSupports_of_dom hD

theorem SC.exists_funSupports {w : Store 𝔸 𝕍} {τ : 𝔸} {σ : 𝔸 → Option 𝕍} (h : SC w τ σ) :
    ∃ s : Finset 𝔸, FunSupports (↑s : Set 𝔸) σ :=
  ⟨_, funSupports_of_dom fun _ hy => h.dom hy⟩

theorem funSupports_upd {s : Finset 𝔸} {σ : 𝔸 → Option 𝕍} (hσ : FunSupports (↑s : Set 𝔸) σ)
    (x : 𝔸) (v : 𝕍) : FunSupports (↑(s ∪ {x} ∪ supp v) : Set 𝔸) (upd σ x (some v)) :=
  proof_funSupports_upd hσ x v

omit [Infinite 𝔸] in
theorem funSupports_hunion {s₁ s₂ : Finset 𝔸} {σ₁ σ₂ : 𝔸 → Option 𝕍}
    (h₁ : FunSupports (↑s₁ : Set 𝔸) σ₁) (h₂ : FunSupports (↑s₂ : Set 𝔸) σ₂) :
    FunSupports (↑(s₁ ∪ s₂) : Set 𝔸) (hunion σ₁ σ₂) :=
  proof_funSupports_hunion h₁ h₂

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 𝕍] in
theorem supports_snd_mem {B W : Type*} [MulAction (FinPerm 𝔸) B] [MulAction (FinPerm 𝔸) W]
    {s : Set 𝔸} {A : Set W} (hA : Supports s A) : Supports s {q : B × W | q.2 ∈ A} :=
  supports_set fun _ hπ _ hq => Supports.smul_mem hA hπ hq

omit [Nominal 𝔸 𝕍] in
theorem supports_eq_and {B W : Type*} [Nominal 𝔸 B] [MulAction (FinPerm 𝔸) W] {s : Finset 𝔸}
    {A : Set W} (hA : Supports (↑s : Set 𝔸) A) (v : B) :
    Supports (↑(s ∪ supp v) : Set 𝔸) {q : B × W | q.1 = v ∧ q.2 ∈ A} :=
  proof_supports_eq_and hA v

open Classical in
omit [DecidableEq 𝔸] [Nominal 𝔸 𝕍] [Infinite 𝔸] in
theorem Store.filter_pos {w : Store 𝔸 𝕍} {p : 𝔸 → Prop} {a : 𝔸} (h : p a) :
    (w.filter p).val a = w.val a :=
  Store.proof_filter_pos h

open Classical in
omit [DecidableEq 𝔸] [Nominal 𝔸 𝕍] [Infinite 𝔸] in
theorem Store.filter_neg {w : Store 𝔸 𝕍} {p : 𝔸 → Prop} {a : 𝔸} (h : ¬ p a) :
    (w.filter p).val a = none :=
  Store.proof_filter_neg h

omit [Nominal 𝔸 𝕍] [Infinite 𝔸] in
theorem Store.filter_join (w : Store 𝔸 𝕍) (p : 𝔸 → Prop) :
    Store.IsJoin (w.filter p) (w.filter fun a => ¬ p a) w :=
  Store.proof_filter_join w p

omit [Nominal 𝔸 𝕍] [Infinite 𝔸] in
/-- A store that is two heaps for `l`, and a new view cell `n` with the view of `l`: a store that
is the first heap for `n`, beside one that is the second for `l`. -/
theorem SC.split {w : Store 𝔸 𝕍} {l n : 𝔸} {V : View 𝔸} {σ₁ σ₂ : 𝔸 → Option 𝕍}
    (hsep : ∀ y, σ₁ y = none ∨ σ₂ y = none) (hc : SC w l (hunion σ₁ σ₂))
    (hV : w.val l = some (.view V)) (hn : w.val n = none) :
    ∃ h p, Store.IsJoin h p (w.put n (some (.view V))) ∧ SC h n σ₁ ∧ SC p l σ₂ :=
  SC.proof_split hsep hc hV hn

end RA

end SSA
