module

public import Silmaril.SSA.Krishnaswami.Par.Safe.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Par.Safe

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Safe.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

section Alg

variable {W : Type*} [SepAlg W]

/-- Regroup `(h₁ · h₂) · s · g` as `(h₁ · s) · (h₂ · g)`. -/
theorem SepAlg.join_part {h₁ h₂ k s ks g w : W} (hj : Join h₁ h₂ k) (hs : Join k s ks)
    (hg : Join ks g w) : ∃ hs₁ g₁, Join h₁ s hs₁ ∧ Join h₂ g g₁ ∧ Join hs₁ g₁ w :=
  SepAlg.proof_join_part hj hs hg

/-- Regroup `(h₁ · s) · (h₂ · g)` as `(h₁ · h₂) · s · g`. -/
theorem SepAlg.join_unpart {h₁ h₂ s hs₁ g g₁ w : W} (hs : Join h₁ s hs₁) (hg : Join h₂ g g₁)
    (hw : Join hs₁ g₁ w) : ∃ k ks, Join h₁ h₂ k ∧ Join k s ks ∧ Join ks g w :=
  SepAlg.proof_join_unpart hs hg hw

end Alg

/-- A larger set supports what a smaller one does. -/
theorem supports_mono {𝔸 : Type*} {α : Type*} [MulAction (FinPerm 𝔸) α] {s t : Finset 𝔸}
    (h : s ⊆ t) {x : α} (hs : Supports (↑s : Set 𝔸) x) : Supports (↑t : Set 𝔸) x :=
  proof_supports_mono h hs

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

variable {M}

section Basic

variable {I : Set W} {Q Q' : Finset 𝔸 → Set (X × W)} {D D' : Finset 𝔸} {c : Tree S.R X} {h : W}

theorem SafeF.mono {R R' : Finset 𝔸 → Tree S.R X → W → Prop}
    (hR : ∀ D c h, R D c h → R' D c h) (hF : M.SafeF I Q R D c h) : M.SafeF I Q R' D c h :=
  SafeF.proof_mono hR hF

theorem Safe.unfold (hs : M.Safe I D c h Q) :
    M.SafeF I Q (fun D c h => M.Safe I D c h Q) D c h :=
  Safe.proof_unfold hs

theorem Safe.supports (hs : M.Safe I D c h Q) : Supports (↑D : Set 𝔸) c :=
  Safe.proof_supports hs

theorem Safe.ret_mem {x : X} (hs : M.Safe I D (Tree.ret x) h Q) : (x, h) ∈ Q D :=
  Safe.proof_ret_mem hs

/-- A thread that knows more names is safe. -/
theorem Safe.mono (hQ : Monotone Q) (hs : M.Safe I D c h Q) (hD : D ⊆ D') :
    M.Safe I D' c h Q :=
  Safe.proof_mono hQ hs hD

/-- A weaker postcondition. -/
theorem Safe.conseq (hs : M.Safe I D c h Q) (hQ : ∀ D, Q D ⊆ Q' D) : M.Safe I D c h Q' := by
  refine ⟨fun D c h => M.Safe I D c h Q, hs, fun D c h hs => ?_⟩
  obtain ⟨hsup, hret, hstep⟩ := hs.unfold
  exact ⟨hsup, fun x e => hQ D (hret x e), hstep⟩

theorem safeF_bot (I : Set W) (Q : Finset 𝔸 → Set (X × W)) (R : Finset 𝔸 → Tree S.R X → W → Prop)
    (D : Finset 𝔸) (h : W) : M.SafeF I Q R D (⊥ : Tree S.R X) h :=
  proof_safeF_bot I Q R D h

theorem safeF_ret {R : Finset 𝔸 → Tree S.R X → W → Prop} {x : X}
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree S.R X)) (hm : (x, h) ∈ Q D) :
    M.SafeF I Q R D (Tree.ret x) h :=
  proof_safeF_ret hx hm

/-- `ret x` is safe with a part of the postcondition. -/
theorem safe_ret {x : X} (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree S.R X))
    (hm : (x, h) ∈ Q D) : M.Safe I D (Tree.ret x) h Q :=
  proof_safe_ret hx hm

/-- `⊥` is safe. -/
theorem safe_bot (I : Set W) (D : Finset 𝔸) (h : W) (Q : Finset 𝔸 → Set (X × W)) :
    M.Safe I D (⊥ : Tree S.R X) h Q :=
  ⟨fun _ c _ => c = ⊥, rfl, fun D _ h e => by subst e; exact safeF_bot I Q _ D h⟩

end Basic

/-! ## Runs of a safe tree -/

section Runs

variable {I : Set W} {Q : Set (X × W)}

/-- A run of a safe tree that exits, with names apart: it exits in the postcondition. -/
theorem Safe.exitsAv {D : Finset 𝔸} {c : Tree S.R X} {w w' : W} {B : Finset 𝔸} {x : X}
    (hex : M.ExitsAv D c w B x w') :
    ∀ {h s hs g : W}, M.Safe I D c h (fun _ => Q) → s ∈ I → Join h s hs → Join hs g w →
      ∃ h' s' hs', s' ∈ I ∧ Join h' s' hs' ∧ Join hs' g w' ∧ (x, h') ∈ Q :=
  @Safe.proof_exitsAv 𝔸 _ _ S W _ _ _ M X _ I Q D c w w' B x hex

/-- A configuration that a safe tree reaches, with names apart: it is safe. -/
theorem Safe.reachesAv {Q : Finset 𝔸 → Set (X × W)} {D : Finset 𝔸} {c c' : Tree S.R X}
    {w w' : W} (hr : M.ReachesAv D c w c' w') :
    ∀ {h s hs g : W}, M.Safe I D c h Q → s ∈ I → Join h s hs → Join hs g w →
      ∃ D' h' s' hs', s' ∈ I ∧ Join h' s' hs' ∧ Join hs' g w' ∧ M.Safe I D' c' h' Q :=
  @Safe.proof_reachesAv 𝔸 _ _ S W _ _ _ M X _ I Q D c c' w w' hr

/-- A safe tree does not fault. -/
theorem Safe.not_faults (hE : M.Equivariant) {Q : Finset 𝔸 → Set (X × W)} {D : Finset 𝔸}
    {c : Tree S.R X} {h s hs g w : W}
    (hsafe : M.Safe I D c h Q) (hsI : s ∈ I) (hj : Join h s hs) (hg : Join hs g w) :
    ¬ M.Faults c w :=
  Safe.proof_not_faults hE hsafe hsI hj hg

/-- A safe tree has a triple: the shared part is in the precondition and in the
postcondition. -/
theorem Safe.triple (hE : M.Equivariant) {sI sQ : Finset 𝔸} (hI : Supports (↑sI : Set 𝔸) I)
    (hQ : Supports (↑sQ : Set 𝔸) Q) {P : Set W} {c : Tree S.R X}
    (H : ∀ h ∈ P, ∃ D, M.Safe I D c h (fun _ => Q)) : M.Triple c (star P I) (starPost Q I) :=
  Safe.proof_triple hE hI hQ H

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem supports_emp : Supports (↑(∅ : Finset 𝔸) : Set 𝔸) ({emp} : Set W) :=
  proof_supports_emp

/-- A tree that is safe with nothing shared has a triple. -/
theorem Safe.triple₀ (hE : M.Equivariant) {sQ : Finset 𝔸} (hQ : Supports (↑sQ : Set 𝔸) Q)
    {P : Set W} {c : Tree S.R X} (H : ∀ h ∈ P, ∃ D, M.Safe {emp} D c h (fun _ => Q)) :
    M.Triple c P Q :=
  Safe.proof_triple₀ hE hQ H

end Runs

/-! ## A tree with a triple is safe -/

section Bridge

variable {Q : Set (X × W)}

/-- A thread with the invariant of `Par/Local.lean` is safe, with nothing shared, for the exits
of its runs from its part alone. -/
theorem PersInv.toSafe {J : Tree S.R X → W → Prop} (hJ : M.PersInv J) {D : Finset 𝔸}
    {c : Tree S.R X} {h : W} (hc : J c h) (hs : Supports (↑D : Set 𝔸) c)
    (hex : ∀ B x h', M.Exits c h B x h' → Disjoint B D → (x, h') ∈ Q) :
    M.Safe {emp} D c h (fun _ => Q) :=
  PersInv.proof_toSafe hJ hc hs hex

/-- A thread with a triple and the invariant of `Par/Local.lean` is safe. -/
theorem Triple.safe_of_persInv {J : Tree S.R X → W → Prop} (hJ : M.PersInv J)
    {c : Tree S.R X} {P : Set W} (hT : M.Triple c P Q) {sQ : Finset 𝔸}
    (hQ : Supports (↑sQ : Set 𝔸) Q) {D : Finset 𝔸} (hs : Supports (↑D : Set 𝔸) c)
    (hsQ : sQ ⊆ D) {h : W} (hh : h ∈ P) (hc : J c h) : M.Safe {emp} D c h (fun _ => Q) :=
  Triple.proof_safe_of_persInv hJ hT hQ hs hsQ hh hc

/-- A tree with a triple, whose actions may be moved to another frame, is safe. -/
theorem Triple.safe (hW : NomSepAlg.W1 𝔸 W) {𝒜 : S.Act → Prop}
    (h𝒜 : ∀ a, 𝒜 a → M.PersAct a) {c : Tree S.R X} (hA : Acts 𝒜 c) {P : Set W}
    (hT : M.Triple c P Q) {sQ : Finset 𝔸} (hQ : Supports (↑sQ : Set 𝔸) Q) {D : Finset 𝔸}
    (hs : Supports (↑D : Set 𝔸) c) (hsQ : sQ ⊆ D) {h : W} (hh : h ∈ P) :
    M.Safe {emp} D c h (fun _ => Q) :=
  hT.safe_of_persInv (persInv_acts hW h𝒜) hQ hs hsQ hh ⟨hA, (hT h hh _ _ (join_emp h)).1⟩

end Bridge

/-! ## Sequencing -/

/-- Sequencing.  The second tree is safe from each state of the postcondition of the first,
whatever names the first has shown. -/
theorem Safe.bind {I : Set W} {D : Finset 𝔸} {c : Tree S.R X} {d : X → Tree S.R Y} {h : W}
    {Q : Finset 𝔸 → Set (X × W)} {Q' : Finset 𝔸 → Set (Y × W)} {sd : Finset 𝔸}
    (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ D) (hc : M.Safe I D c h Q)
    (hk : ∀ D' x h', D ⊆ D' → Supports (↑D' : Set 𝔸) (Tree.ret x : Tree S.R X) →
      (x, h') ∈ Q D' → M.Safe I D' (d x) h' Q') : M.Safe I D (Tree.bind c d) h Q' :=
  Safe.proof_bind hd hsd hc hk

/-! ## Loops -/

section Loop

omit [Infinite 𝔸] in
theorem supports_ret_inr {D : Finset 𝔸} {x : X} :
    Supports (↑D : Set 𝔸) (Tree.ret (Sum.inr x) : Tree S.R (Y ⊕ X)) ↔
      Supports (↑D : Set 𝔸) (Tree.ret x : Tree S.R X) :=
  proof_supports_ret_inr

omit [Infinite 𝔸] in
theorem supports_ret_inl {D : Finset 𝔸} {y : Y} :
    Supports (↑D : Set 𝔸) (Tree.ret (Sum.inl y) : Tree S.R (Y ⊕ X)) ↔
      Supports (↑D : Set 𝔸) (Tree.ret y : Tree S.R Y) :=
  proof_supports_ret_inl

/-- The rule for loops: the body is safe from each state of the invariant, for the
postcondition of the loop or the invariant again.  A loop that does not end is safe. -/
theorem Safe.dagger {I : Set W} {c : X → Tree S.R (Y ⊕ X)} {sc : Finset 𝔸}
    (hcs : FunSupports (↑sc : Set 𝔸) c) {Q : Finset 𝔸 → Set (Y × W)}
    {J : Finset 𝔸 → Set (X × W)}
    (hc : ∀ D x h, sc ⊆ D → Supports (↑D : Set 𝔸) (Tree.ret x : Tree S.R X) → (x, h) ∈ J D →
      M.Safe I D (c x) h fun D => sumPost (Q D) (J D))
    {D : Finset 𝔸} {x : X} {h : W} (hsc : sc ⊆ D)
    (hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree S.R X)) (hm : (x, h) ∈ J D) :
    M.Safe I D (Tree.dagger c x) h Q :=
  Safe.proof_dagger hcs hc hsc hx hm

end Loop

/-! ## The rule of `par` -/

/-- An outcome of the choice: no name, and the state as it was. -/
theorem Sched.mem_inv (𝒮 : M.Sched) {w w' : W} {O : Set (Res 𝔸 (S.Ret 𝒮.ch.kind × W))}
    {B : Finset 𝔸} {b : S.Ret 𝒮.ch.kind} (hstep : M.step 𝒮.ch w = some O)
    (hmem : Res.mk B (b, w') ∈ O) (hsub : B ⊆ supp (b, w')) :
    B = ∅ ∧ w' = w ∧ (b = 𝒮.l ∨ b = 𝒮.r) :=
  Sched.proof_mem_inv 𝒮 hstep hmem hsub

/-- A step of a node is a step of any node with the same action that the names avoid. -/
theorem StepN.change {Z : Type u} [Nominal 𝔸 Z] {a : S.Act} {κ : S.R a → Tree S.R X}
    {κ' : S.R a → Tree S.R Z} {w w' : W} {B N : Finset 𝔸} {c' : Tree S.R X}
    (h : M.StepN (Tree.node a κ) w B N c' w') (hav : Avoids B (Tree.node a κ')) :
    ∃ b, c' = κ b ∧ M.StepN (Tree.node a κ') w B N (κ' b) w' :=
  StepN.proof_change h hav

section Side

variable {I : Set W} {V : Type u} [Nominal 𝔸 V] {f : X → Y → V}
  {k : Tree S.R X → Tree S.R Y → Tree S.R V} {Q₁ : Finset 𝔸 → Set (X × W)}
  {Q₂ : Finset 𝔸 → Set (Y × W)} {QV : Finset 𝔸 → Set (V × W)}
  {R : Finset 𝔸 → Tree S.R V → W → Prop}

/-- One side of an interleaving, at an action: its step is a step of that thread, with the
other thread in the frame. -/
theorem safeF_side_node (hQ₂ : Monotone Q₂)
    (hk : ∀ D t u h₁ h₂ kk, Join h₁ h₂ kk → M.Safe I D t h₁ Q₁ → M.Safe I D u h₂ Q₂ →
      R D (k t u) kk)
    {D : Finset 𝔸} {a : S.Act} {κ : S.R a → Tree S.R X} {c₂ : Tree S.R Y} {h₁ h₂ kk : W}
    (hsup : Supports (↑D : Set 𝔸) (Tree.side f k (Tree.node a κ) c₂))
    (s₁ : M.Safe I D (Tree.node a κ) h₁ Q₁) (s₂ : M.Safe I D c₂ h₂ Q₂) (hj : Join h₁ h₂ kk) :
    M.SafeF I QV R D (Tree.side f k (Tree.node a κ) c₂) kk :=
  proof_safeF_side_node hQ₂ hk hsup s₁ s₂ hj

/-- One side of an interleaving, at its end: the other thread runs to its end. -/
theorem safeF_side_ret (hQ₁ : Monotone Q₁) {x : X}
    (hself : ∀ D u h₁ h₂ kk, Join h₁ h₂ kk → M.Safe I D (Tree.ret x) h₁ Q₁ →
      M.Safe I D u h₂ Q₂ → R D (Tree.side f k (Tree.ret x) u) kk)
    (hQ : ∀ D y h₁ h₂ kk, Join h₁ h₂ kk → M.Safe I D (Tree.ret x) h₁ Q₁ →
      M.Safe I D (Tree.ret y) h₂ Q₂ → (f x y, kk) ∈ QV D)
    {D : Finset 𝔸} {c₂ : Tree S.R Y} {h₁ h₂ kk : W}
    (hsup : Supports (↑D : Set 𝔸) (Tree.side f k (Tree.ret x) c₂))
    (s₁ : M.Safe I D (Tree.ret x) h₁ Q₁) (s₂ : M.Safe I D c₂ h₂ Q₂) (hj : Join h₁ h₂ kk) :
    M.SafeF I QV R D (Tree.side f k (Tree.ret x) c₂) kk :=
  proof_safeF_side_ret hQ₁ hself hQ hsup s₁ s₂ hj

/-- One side of an interleaving of two safe trees. -/
theorem safeF_side (hQ₁ : Monotone Q₁) (hQ₂ : Monotone Q₂)
    (hk : ∀ D t u h₁ h₂ kk, Join h₁ h₂ kk → M.Safe I D t h₁ Q₁ → M.Safe I D u h₂ Q₂ →
      R D (k t u) kk)
    (hself : ∀ D x u h₁ h₂ kk, Join h₁ h₂ kk → M.Safe I D (Tree.ret x) h₁ Q₁ →
      M.Safe I D u h₂ Q₂ → R D (Tree.side f k (Tree.ret x) u) kk)
    (hQ : ∀ D x y h₁ h₂ kk, Join h₁ h₂ kk → M.Safe I D (Tree.ret x) h₁ Q₁ →
      M.Safe I D (Tree.ret y) h₂ Q₂ → (f x y, kk) ∈ QV D)
    {D : Finset 𝔸} {c₁ : Tree S.R X} {c₂ : Tree S.R Y} {h₁ h₂ kk : W}
    (hsup : Supports (↑D : Set 𝔸) (Tree.side f k c₁ c₂))
    (s₁ : M.Safe I D c₁ h₁ Q₁) (s₂ : M.Safe I D c₂ h₂ Q₂) (hj : Join h₁ h₂ kk) :
    M.SafeF I QV R D (Tree.side f k c₁ c₂) kk :=
  proof_safeF_side hQ₁ hQ₂ hk hself hQ hsup s₁ s₂ hj

end Side

/-- The rule of `par`: the interleaving of two safe trees is safe with the two parts.  The
threads share `I`. -/
theorem Safe.inter (𝒮 : M.Sched) {I : Set W} {D : Finset 𝔸} {c₁ : Tree S.R X}
    {c₂ : Tree S.R Y} {h₁ h₂ k : W} {Q₁ : Finset 𝔸 → Set (X × W)}
    {Q₂ : Finset 𝔸 → Set (Y × W)} (hQ₁ : Monotone Q₁) (hQ₂ : Monotone Q₂)
    (s₁ : M.Safe I D c₁ h₁ Q₁) (s₂ : M.Safe I D c₂ h₂ Q₂) (hj : Join h₁ h₂ k) :
    M.Safe I D (𝒮.inter c₁ c₂) k (fun D => parPost 𝔸 (Q₁ D) (Q₂ D)) :=
  Safe.proof_inter 𝒮 hQ₁ hQ₂ s₁ s₂ hj

/-- The rule of `par`, as a triple of the interleaving.  The machine need not satisfy (I8). -/
theorem Sched.inter_triple (𝒮 : M.Sched) (hE : M.Equivariant)
    {J : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop}
    (hJ : M.PersInv J) (hL : M.PersInv L) {c₁ : Tree S.R X} {c₂ : Tree S.R Y}
    {P₁ P₂ : Set W} {Q₁ : Set (X × W)} {Q₂ : Set (Y × W)} (hT₁ : M.Triple c₁ P₁ Q₁)
    (hT₂ : M.Triple c₂ P₂ Q₂) {sQ₁ sQ₂ : Finset 𝔸} (hQ₁ : Supports (↑sQ₁ : Set 𝔸) Q₁)
    (hQ₂ : Supports (↑sQ₂ : Set 𝔸) Q₂) {s₁ s₂ : Finset 𝔸} (hs₁ : Supports (↑s₁ : Set 𝔸) c₁)
    (hs₂ : Supports (↑s₂ : Set 𝔸) c₂) (hJ₁ : ∀ h ∈ P₁, J c₁ h) (hL₂ : ∀ h ∈ P₂, L c₂ h) :
    M.Triple (𝒮.inter c₁ c₂) (star P₁ P₂) (parPost 𝔸 Q₁ Q₂) :=
  Sched.proof_inter_triple 𝒮 hE hJ hL hT₁ hT₂ hQ₁ hQ₂ hs₁ hs₂ hJ₁ hL₂

section Ghost

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}
  {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-- The rule of `par` as a triple of the interleaving, in the machine with ghost steps, for
trees whose actions are those of typed terms. -/
theorem Sched.inter_triple_ghost (𝒮 : (M₀.withGhost El).Sched) (hE₀ : M₀.Equivariant)
    (hW1 : NomSepAlg.W1 𝔸 W)
    {c₁ : Tree (ghostSig 𝔸 S₀ El W).R X} {c₂ : Tree (ghostSig 𝔸 S₀ El W).R Y}
    (hA₁ : Acts (GAct El M₀) c₁) (hA₂ : Acts (GAct El M₀) c₂)
    {P₁ P₂ : Set W} {Q₁ : Set (X × W)} {Q₂ : Set (Y × W)}
    (hT₁ : (M₀.withGhost El).Triple c₁ P₁ Q₁) (hT₂ : (M₀.withGhost El).Triple c₂ P₂ Q₂)
    {sQ₁ sQ₂ : Finset 𝔸} (hQ₁ : Supports (↑sQ₁ : Set 𝔸) Q₁) (hQ₂ : Supports (↑sQ₂ : Set 𝔸) Q₂)
    {s₁ s₂ : Finset 𝔸} (hs₁ : Supports (↑s₁ : Set 𝔸) c₁) (hs₂ : Supports (↑s₂ : Set 𝔸) c₂) :
    (M₀.withGhost El).Triple (𝒮.inter c₁ c₂) (star P₁ P₂) (parPost 𝔸 Q₁ Q₂) :=
  Sched.proof_inter_triple_ghost 𝒮 hE₀ hW1 hA₁ hA₂ hT₁ hT₂ hQ₁ hQ₂ hs₁ hs₂

end Ghost

end Machine

end SSA
