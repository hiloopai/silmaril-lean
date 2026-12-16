module

public import Silmaril.SSA.Krishnaswami.Par.Lock.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Par.Lock.Part1

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Lock.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

section BigStar

variable {W : Type*} [SepAlg W] {ι : Type*} [DecidableEq ι]

/-- Take the heap of one lock off. -/
theorem BigStar.erase {R : ι → Set W} {F : Finset ι} {ρ : W} (h : BigStar R F ρ) {i : ι}
    (hi : i ∈ F) : ∃ r ρ', r ∈ R i ∧ BigStar R (F.erase i) ρ' ∧ Join r ρ' ρ :=
  BigStar.proof_erase h hi

end BigStar

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] {ι : Type u}

variable {M}

/-- A step whose outcome has no private name. -/
theorem step_node_empty {a : S.Act} {κ : S.R a → Tree S.R X} {s : Finset 𝔸}
    (hs : Supports (↑s : Set 𝔸) (Tree.node a κ)) {h h' : W}
    {O : Set (Res 𝔸 (S.Ret a.kind × W))} {b : S.R a} (hstep : M.step a h = some O)
    (hmem : Res.mk ∅ (b, h') ∈ O) : M.Step (Tree.node a κ) h ∅ (κ b) h' :=
  proof_step_node_empty hs hstep hmem

omit [Infinite 𝔸] in
/-- The join with a part that has no lock. -/
theorem lock_join_none {h : W} {s hs : W × Free ι} :
    Join ((h, (Free.none : Free ι)) : W × Free ι) s hs ↔ Join h s.1 hs.1 ∧ hs.2 = s.2 :=
  proof_lock_join_none

omit [Infinite 𝔸] in
/-- The join with a part that has the locks. -/
theorem lock_join_some {h : W} {F : Finset ι} {g w : W × Free ι} :
    Join ((h, (Free.some F : Free ι)) : W × Free ι) g w ↔
      Join h g.1 w.1 ∧ g.2 = (Free.none : Free ι) ∧ w.2 = (Free.some F : Free ι) :=
  proof_lock_join_some

theorem supp_free (F : Free ι) : supp (𝔸 := 𝔸) F = ∅ :=
  proof_supp_free F

theorem supp_lockState (w : W) (F : Free ι) : supp (𝔸 := 𝔸) (w, F) = supp w :=
  proof_supp_lockState w F

theorem supp_res_lockState {A : Type*} [Nominal 𝔸 A] (b : A) (w : W) (F : Free ι) :
    supp (𝔸 := 𝔸) (b, (w, F)) = supp (b, w) :=
  proof_supp_res_lockState b w F

/-- An outcome with the locks is an outcome without them. -/
theorem res_lockState {A : Type*} [Nominal 𝔸 A] {B B₀ : Finset 𝔸} {b b₀ : A} {w w₀ : W}
    {F F₀ : Free ι} (h : Res.mk B (b, (w, F)) = Res.mk B₀ (b₀, (w₀, F₀))) :
    F = F₀ ∧ Res.mk B (b, w) = Res.mk B₀ (b₀, w₀) :=
  proof_res_lockState h

/-- An outcome without the locks is an outcome with them. -/
theorem res_lockState' {A : Type*} [Nominal 𝔸 A] {B B₀ : Finset 𝔸} {b b₀ : A} {w w₀ : W}
    (F : Free ι) (h : Res.mk B (b, w) = Res.mk B₀ (b₀, w₀)) :
    Res.mk B (b, (w, F)) = Res.mk B₀ (b₀, (w₀, F)) :=
  proof_res_lockState' F h

variable [DecidableEq ι]

omit [Infinite 𝔸] [DecidableEq ι] in
theorem supports_upPost {s : Set 𝔸} {Q : Set (X × W)} (hQ : Supports s Q) :
    Supports s (upPost ι Q) :=
  proof_supports_upPost hQ

/-- A step of the machine with the locks, from a state that has the locks. -/
theorem StepN.lock_cases {ℒ : M.Locks ι} {a : S.Act} {κ : S.R a → Tree S.R X} {w : W}
    {F : Finset ι} {B N : Finset 𝔸} {c' : Tree S.R X} {x' : W × Free ι}
    (h : (lockMachine ℒ).StepN (Tree.node a κ) (w, (Free.some F : Free ι)) B N c' x') :
    (∃ i b, ℒ.op a = some (.acq i) ∧ i ∈ F ∧ ℒ.ok a b ∧ c' = κ b ∧
        x' = (w, (Free.some (F.erase i) : Free ι)) ∧ B = ∅) ∨
      (∃ i b, ℒ.op a = some (.rel i) ∧ ℒ.ok a b ∧ c' = κ b ∧
        x' = (w, (Free.some (insert i F) : Free ι)) ∧ B = ∅) ∨
      (ℒ.op a = none ∧ ∃ w', x' = (w', (Free.some F : Free ι)) ∧
        M.StepN (Tree.node a κ) w B N c' w') :=
  StepN.proof_lock_cases h

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] in
/-- The machine with the locks does not fault where the machine does not. -/
theorem lockMachine_step_ne_none {ℒ : M.Locks ι} {a : S.Act} {w : W} {F : Free ι}
    (h : ℒ.op a = none → M.step a w ≠ none) : (lockMachine ℒ).step a (w, F) ≠ none :=
  proof_lockMachine_step_ne_none h

/-! ## A thread of the machine is safe in the machine with the locks -/

/-- par 8.4.  A thread with the invariant of `Par/Local.lean` in the machine, as it reads the
actions of the locks, is safe in the machine with the locks.  The threads share `LockInv ℒ`. -/
theorem PersInv.lockSafe (ℒ : M.Locks ι) {J : Tree S.R X → W → Prop} (hJ : M.PersInv J)
    {Q : Set (X × W)} {D : Finset 𝔸} {c : Tree S.R X} {h : W} (hc : J c h)
    (hs : Supports (↑D : Set 𝔸) c)
    (hex : ∀ B x h', M.Exits c h B x h' → Disjoint B D → (x, h') ∈ Q) :
    (lockMachine ℒ).Safe (LockInv ℒ) D c (h, (Free.none : Free ι)) (fun _ => upPost ι Q) :=
  PersInv.proof_lockSafe ℒ hJ hc hs hex

/-- par 8.4, for a thread with a triple. -/
theorem Triple.lockSafe (ℒ : M.Locks ι) {J : Tree S.R X → W → Prop} (hJ : M.PersInv J)
    {c : Tree S.R X} {P : Set W} {Q : Set (X × W)} (hT : M.Triple c P Q) {sQ : Finset 𝔸}
    (hQ : Supports (↑sQ : Set 𝔸) Q) {D : Finset 𝔸} (hs : Supports (↑D : Set 𝔸) c)
    (hsQ : sQ ⊆ D) {h : W} (hh : h ∈ P) (hc : J c h) :
    (lockMachine ℒ).Safe (LockInv ℒ) D c (h, (Free.none : Free ι)) (fun _ => upPost ι Q) :=
  Triple.proof_lockSafe ℒ hJ hT hQ hs hsQ hh hc

/-- par 8.4, for a tree with a triple whose actions may be moved to another frame. -/
theorem Locks.safe (ℒ : M.Locks ι) (hW : NomSepAlg.W1 𝔸 W) {𝒜 : S.Act → Prop}
    (h𝒜 : ∀ a, 𝒜 a → M.PersAct a) {c : Tree S.R X} (hA : Acts 𝒜 c) {P : Set W}
    {Q : Set (X × W)} (hT : M.Triple c P Q) {sQ : Finset 𝔸} (hQ : Supports (↑sQ : Set 𝔸) Q)
    {D : Finset 𝔸} (hs : Supports (↑D : Set 𝔸) c) (hsQ : sQ ⊆ D) {h : W} (hh : h ∈ P) :
    (lockMachine ℒ).Safe (LockInv ℒ) D c (h, (Free.none : Free ι)) (fun _ => upPost ι Q) :=
  hT.lockSafe ℒ (persInv_acts hW h𝒜) hQ hs hsQ hh ⟨hA, (hT h hh _ _ (join_emp h)).1⟩

/-! ## The machine with the locks is equivariant -/

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem _root_.SSA.BigStar.smul {R : ι → Set W} (hR : ∀ (π : FinPerm 𝔸) (i : ι) (r : W), r ∈ R i → π • r ∈ R i)
    {F : Finset ι} {ρ : W} (h : BigStar R F ρ) (π : FinPerm 𝔸) : BigStar R F (π • ρ) :=
  _root_.SSA.BigStar.proof_smul hR h π

/-- The shared part has no names, if the locks have none. -/
theorem supports_lockInv {ℒ : M.Locks ι} (hcl : ℒ.Closed) :
    Supports (↑(∅ : Finset 𝔸) : Set 𝔸) (LockInv ℒ) :=
  proof_supports_lockInv hcl

/-- The machine with the locks is equivariant, if the machine is and the locks have no
names. -/
theorem lockMachine_equivariant {ℒ : M.Locks ι} (hE : M.Equivariant) (hcl : ℒ.Closed) :
    (lockMachine ℒ).Equivariant :=
  proof_lockMachine_equivariant hE hcl

/-- A scheduler of the machine is one of the machine with the locks, if its choice is not an
action of a lock. -/
def Sched.lock (𝒮 : M.Sched) (ℒ : M.Locks ι) (h : ℒ.op 𝒮.ch = none) : (lockMachine ℒ).Sched where
  ch := 𝒮.ch
  l := 𝒮.l
  r := 𝒮.r
  ne := 𝒮.ne
  fix_ch := 𝒮.fix_ch
  fix_res := 𝒮.fix_res
  step_eq := by exact Sched.proof_lock_step 𝒮 ℒ h

/-! ## The rule of `par` with locks -/

omit [Infinite 𝔸] [DecidableEq ι] [Nominal 𝔸 X] [Nominal 𝔸 Y] in
theorem parPost_upPost {Q₁ : Set (X × W)} {Q₂ : Set (Y × W)} :
    parPost 𝔸 (upPost ι Q₁) (upPost ι Q₂) ⊆ upPost ι (parPost 𝔸 Q₁ Q₂) :=
  proof_parPost_upPost

/-- The rule of `par` with locks, as a triple of `c₁ ∥ c₂` in the machine with the locks.  The
triples of the threads are in the machine, as it reads the actions of the locks.  The state
has, beside the parts of the threads, a heap of `R i` for each free lock. -/
theorem Locks.inter_triple (ℒ : M.Locks ι) (hcl : ℒ.Closed) (hE : M.Equivariant)
    (𝒮 : (lockMachine ℒ).Sched) {J : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop}
    (hJ : M.PersInv J) (hL : M.PersInv L) {c₁ : Tree S.R X} {c₂ : Tree S.R Y}
    {P₁ P₂ : Set W} {Q₁ : Set (X × W)} {Q₂ : Set (Y × W)} (hT₁ : M.Triple c₁ P₁ Q₁)
    (hT₂ : M.Triple c₂ P₂ Q₂) {sQ₁ sQ₂ : Finset 𝔸} (hQ₁ : Supports (↑sQ₁ : Set 𝔸) Q₁)
    (hQ₂ : Supports (↑sQ₂ : Set 𝔸) Q₂) {s₁ s₂ : Finset 𝔸} (hs₁ : Supports (↑s₁ : Set 𝔸) c₁)
    (hs₂ : Supports (↑s₂ : Set 𝔸) c₂) (hJ₁ : ∀ h ∈ P₁, J c₁ h) (hL₂ : ∀ h ∈ P₂, L c₂ h) :
    (lockMachine ℒ).Triple (𝒮.inter c₁ c₂) (star (up ι (star P₁ P₂)) (LockInv ℒ))
      (starPost (upPost ι (parPost 𝔸 Q₁ Q₂)) (LockInv ℒ)) :=
  Locks.proof_inter_triple ℒ hcl hE 𝒮 hJ hL hT₁ hT₂ hQ₁ hQ₂ hs₁ hs₂ hJ₁ hL₂

/-- The rule of `par` with locks, for trees whose actions may be moved to another frame. -/
theorem Locks.inter_triple_acts (ℒ : M.Locks ι) (hcl : ℒ.Closed) (hE : M.Equivariant)
    (𝒮 : (lockMachine ℒ).Sched) (hW : NomSepAlg.W1 𝔸 W) {𝒜 : S.Act → Prop}
    (h𝒜 : ∀ a, 𝒜 a → M.PersAct a) {c₁ : Tree S.R X} {c₂ : Tree S.R Y} (hA₁ : Acts 𝒜 c₁)
    (hA₂ : Acts 𝒜 c₂) {P₁ P₂ : Set W} {Q₁ : Set (X × W)} {Q₂ : Set (Y × W)}
    (hT₁ : M.Triple c₁ P₁ Q₁) (hT₂ : M.Triple c₂ P₂ Q₂) {sQ₁ sQ₂ : Finset 𝔸}
    (hQ₁ : Supports (↑sQ₁ : Set 𝔸) Q₁) (hQ₂ : Supports (↑sQ₂ : Set 𝔸) Q₂) {s₁ s₂ : Finset 𝔸}
    (hs₁ : Supports (↑s₁ : Set 𝔸) c₁) (hs₂ : Supports (↑s₂ : Set 𝔸) c₂) :
    (lockMachine ℒ).Triple (𝒮.inter c₁ c₂) (star (up ι (star P₁ P₂)) (LockInv ℒ))
      (starPost (upPost ι (parPost 𝔸 Q₁ Q₂)) (LockInv ℒ)) :=
  ℒ.inter_triple hcl hE 𝒮 (persInv_acts hW h𝒜) (persInv_acts hW h𝒜) hT₁ hT₂ hQ₁ hQ₂ hs₁ hs₂
    (fun h hh => ⟨hA₁, (hT₁ h hh _ _ (join_emp h)).1⟩)
    (fun h hh => ⟨hA₂, (hT₂ h hh _ _ (join_emp h)).1⟩)

section Family

omit [DecidableEq ι] in
theorem famOp_acq {acq rel : ι → S.Act} (hi : Function.Injective acq) {a : S.Act} {i : ι} :
    famOp acq rel a = some (.acq i) ↔ a = acq i :=
  proof_famOp_acq hi

omit [DecidableEq ι] in
theorem famOp_rel {acq rel : ι → S.Act} (hr : Function.Injective rel)
    (hne : ∀ i j, acq i ≠ rel j) {a : S.Act} {i : ι} :
    famOp acq rel a = some (.rel i) ↔ a = rel i :=
  proof_famOp_rel hr hne

omit [DecidableEq ι] in
theorem famOp_none {acq rel : ι → S.Act} {a : S.Act} :
    famOp acq rel a = none ↔ (∀ i, a ≠ acq i) ∧ ∀ i, a ≠ rel i :=
  proof_famOp_none

omit [DecidableEq ι] in
theorem famOk_acq {acq rel : ι → S.Act} {okA : ∀ i, S.R (acq i) → Prop}
    {okR : ∀ i, S.R (rel i) → Prop} (hi : Function.Injective acq) (hne : ∀ i j, acq i ≠ rel j)
    {i : ι} {b : S.R (acq i)} : famOk acq rel okA okR (acq i) b ↔ okA i b :=
  proof_famOk_acq hi hne

omit [DecidableEq ι] in
theorem famOk_rel {acq rel : ι → S.Act} {okA : ∀ i, S.R (acq i) → Prop}
    {okR : ∀ i, S.R (rel i) → Prop} (hr : Function.Injective rel) (hne : ∀ i j, acq i ≠ rel j)
    {i : ι} {b : S.R (rel i)} : famOk acq rel okA okR (rel i) b ↔ okR i b :=
  proof_famOk_rel hr hne

variable (M) in
/-- Locks from a family: `acq i` and `rel i` are the two actions of the lock `i`. -/
noncomputable def Locks.ofFamily (acq rel : ι → S.Act) (okA : ∀ i, S.R (acq i) → Prop)
    (okR : ∀ i, S.R (rel i) → Prop) (R : ι → Set W) (hi : Function.Injective acq)
    (hr : Function.Injective rel) (hne : ∀ i j, acq i ≠ rel j)
    (hacq : ∀ i b, okA i b → ∀ h r h', r ∈ R i → Join h r h' →
      ∃ O, M.step (acq i) h = some O ∧ Res.mk ∅ (b, h') ∈ O)
    (hrel : ∀ i h, M.step (rel i) h ≠ none → ∃ r h'', r ∈ R i ∧ Join h'' r h ∧
      ∀ b, okR i b → ∃ O, M.step (rel i) h = some O ∧ Res.mk ∅ (b, h'') ∈ O) : M.Locks ι where
  op := famOp acq rel
  ok := famOk acq rel okA okR
  R := R
  hacq := by
    intro a i hop b hok
    obtain rfl := (famOp_acq hi).1 hop
    exact hacq i b ((famOk_acq hi hne).1 hok)
  hrel := fun a i hop h h0 => by
    obtain rfl := (famOp_rel hr hne).1 hop
    obtain ⟨r, h'', hr', hj, hall⟩ := hrel i h h0
    exact ⟨r, h'', hr', hj, fun b hok => hall b ((famOk_rel hr hne).1 hok)⟩

end Family

/-! ## Locks of the machine with ghost steps -/

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- A heap of a family that a permutation fixes, at an index that it fixes. -/
theorem _root_.SSA.Fam.smul_mem_sat {A : Type*} [MulAction (FinPerm 𝔸) A] {𝓟 : Fam 𝔸 A W}
    {π : FinPerm 𝔸} (h𝓟 : π • 𝓟 = 𝓟) {e : A} (he : π • e = e) {r : W} (hr : r ∈ 𝓟.sat e) :
    π • r ∈ 𝓟.sat e :=
  _root_.SSA.Fam.proof_smul_mem_sat h𝓟 he hr

section Ghost

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}
  {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] {ι : Type u}

variable (M₀) in
/-- The locks of the machine with ghost steps whose `acquire i` is `inhale (𝓟 i)` and whose
`release i` is `exhale (𝓟 i)`.  Each family is determinate, has one index `e i`, and its heaps
have no name beyond those of the family (par 8.4). -/
noncomputable def ghostLocks (hW1 : NomSepAlg.W1 𝔸 W) {s : ι → Srt}
    (𝓟 : ∀ i, Fam 𝔸 (El (s i)) W) (e : ∀ i, El (s i)) (hdet : ∀ i, (𝓟 i).Determinate)
    (hone : ∀ i a p, p ∈ (𝓟 i).sat a → a = e i)
    (he : ∀ i, supp (𝔸 := 𝔸) (e i) ⊆ supp (𝓟 i))
    (hnames : ∀ i, ∀ p ∈ (𝓟 i).sat (e i), supp (𝔸 := 𝔸) p ⊆ supp (𝓟 i))
    (hinj : Function.Injective fun i => (⟨s i, 𝓟 i⟩ : Σ s, Fam 𝔸 (El s) W)) :
    (M₀.withGhost El).Locks ι :=
  Locks.ofFamily (M₀.withGhost El)
    (fun i => ActSig.Act.mk (S := ghostSig 𝔸 S₀ El W) (.inr (.inhale (s i))) (𝓟 i))
    (fun i => ActSig.Act.mk (S := ghostSig 𝔸 S₀ El W) (.inr (.exhale (s i))) (𝓟 i))
    (fun i b => (b : El (s i)) = e i) (fun i b => (b : El (s i)) = e i)
    (fun i => (𝓟 i).sat (e i))
    (fun i j h => by
      obtain ⟨hk, harg⟩ := ActSig.Act.mk.inj h
      exact hinj (Sigma.ext (GKind.inhale.inj (Sum.inr.inj hk)) harg))
    (fun i j h => by
      obtain ⟨hk, harg⟩ := ActSig.Act.mk.inj h
      exact hinj (Sigma.ext (GKind.exhale.inj (Sum.inr.inj hk)) harg))
    (fun i j h => by
      have := Sum.inr.inj (ActSig.Act.mk.inj h).1
      cases this)
    (fun i b hb h r h' hr hj => by
      exact ⟨inhaleSet (A := El (s i)) (𝓟 i) h, rfl, proof_inhale_lock (he i) (hnames i r hr) hb hr hj⟩)
    (fun i h h0 => by exact proof_exhale_lock hW1 (hdet i) (hone i) h h0)

end Ghost

end Machine

end SSA
