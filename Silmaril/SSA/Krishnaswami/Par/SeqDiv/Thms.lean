module

public import Silmaril.SSA.Krishnaswami.Par.SeqDiv.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Par.SeqDiv

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/SeqDiv.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

variable {M}

/-! ## A thread that is never blocked -/

/-- A node whose step has an outcome has a step. -/
theorem exists_step {a : S.Act} {κ : S.R a → Tree S.R X} {w : W} {s : Finset 𝔸}
    {O : Set (Res 𝔸 (S.Ret a.kind × W))} (hs : Supports (↑s : Set 𝔸) (Tree.node a κ))
    (hstep : M.step a w = some O) (hne : O.Nonempty) :
    ∃ B c' w', M.Step (Tree.node a κ) w B c' w' :=
  proof_exists_step hs hstep hne

/-- A local thread that is never blocked has a run that exits or one that diverges. -/
theorem LocalInv.exits_or_diverges (hI : M.NoInvent) {L : Tree S.R X → W → Prop}
    (hL : M.LocalInv L) (hnb : M.Unblocked L) {c : Tree S.R X} {h g w : W} {s : Finset 𝔸}
    (hc : L c h) (hj : Join h g w) (hs : Supports (↑s : Set 𝔸) c) :
    (∃ B x w', M.Exits c w B x w') ∨ M.Diverges c w :=
  LocalInv.proof_exits_or_diverges hI hL hnb hc hj hs

/-! ## More room -/

/-- More room.  Let a local thread run from `h₂ · (h₁ · u)` to its end, in the state `v₂`.  A
thread that may inhale and that diverges from `h₁ · (h₂ · u)` diverges from `v₂`: a part of it
that fits the frame in which the local thread starts fits the one in which it ends. -/
theorem PersInv.diverges_after (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {J : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop} (hJ : M.PersInv J)
    (hL : M.LocalInv L) {c₁ : Tree S.R X} {e₂ : Tree S.R Y} {h₁ h₂ u r₁ v v₂ : W}
    (hc₁ : J c₁ h₁) (hc₂ : L e₂ h₂) (hu : Join h₂ u r₁) (hv : Join h₁ r₁ v)
    {s₁ D B₂ : Finset 𝔸} (hs₁ : Supports (↑s₁ : Set 𝔸) c₁) (hD : s₁ ∪ supp v ⊆ D) {y : Y}
    (he : M.ExitsD D e₂ v B₂ y v₂) (hdiv : M.Diverges c₁ v) : M.Diverges c₁ v₂ :=
  PersInv.proof_diverges_after hE hI hW hJ hL hc₁ hc₂ hu hv hs₁ hD he hdiv

/-! ## The pool and its sequential image -/

/-- A run of `c` to `c'`, with names apart, and then a run of `c' ; d` that diverges. -/
theorem ReachesD.diverges_bind {sd : Finset 𝔸} {d : X → Tree S.R Y}
    (hd : FunSupports (↑sd : Set 𝔸) d) {D : Finset 𝔸} {c c' : Tree S.R X} {w w' : W}
    {B : Finset 𝔸} (h : M.ReachesD D c w B c' w') :
    sd ⊆ D → M.Diverges (Tree.bind c' d) w' → M.Diverges (Tree.bind c d) w :=
  ReachesD.proof_diverges_bind hd h

theorem ExitsD.reachesD {D : Finset 𝔸} {c : Tree S.R X} {w w' : W} {B : Finset 𝔸} {x : X}
    (h : M.ExitsD D c w B x w') : M.ReachesD D c w B (Tree.ret x) w' :=
  ExitsD.proof_reachesD h

theorem not_divD_ret {D : Finset 𝔸} {x : X} {w : W} :
    ¬ M.DivD D (Tree.ret x : Tree S.R X) w :=
  proof_not_divD_ret

/-- The last step of a sequential image: pair the results. -/
theorem funSupports_pairRet (y : Y) :
    FunSupports (↑(supp (𝔸 := 𝔸) y) : Set 𝔸)
      fun x : X => (Tree.ret (x, y) : Tree S.R (X × Y)) :=
  proof_funSupports_pairRet y

/-- The last step of a sequential image, for the other order. -/
theorem funSupports_retPair (x : X) :
    FunSupports (↑(supp (𝔸 := 𝔸) x) : Set 𝔸)
      fun y : Y => (Tree.ret (x, y) : Tree S.R (X × Y)) :=
  proof_funSupports_retPair x

omit [Infinite 𝔸] in
/-- What follows the local thread, when it is the first. -/
theorem funSupports_seqImage' {D : Finset 𝔸} {c₂ : Tree S.R Y}
    (hs : Supports (↑D : Set 𝔸) c₂) :
    FunSupports (↑D : Set 𝔸)
      fun x : X => c₂.bind fun y => (Tree.ret (x, y) : Tree S.R (X × Y)) :=
  proof_funSupports_seqImage' hs

omit [Infinite 𝔸] in
/-- What follows the local thread in a sequential image. -/
theorem funSupports_seqImage {D : Finset 𝔸} {c₁ : Tree S.R X}
    (hs : Supports (↑D : Set 𝔸) c₁) :
    FunSupports (↑D : Set 𝔸)
      fun y : Y => c₁.bind fun x => (Tree.ret (x, y) : Tree S.R (X × Y)) :=
  proof_funSupports_seqImage hs

/-- A pool that diverges: so does the local thread followed by `k`, if the local thread is
never blocked and `k y` diverges wherever the other thread does. -/
theorem PDiv.seq_of (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {J : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop} (hJ : M.PersInv J)
    (hL : M.LocalInv L) (hnb : M.Unblocked L) {D : Finset 𝔸} {c₁ : Tree S.R X}
    {c₂ : Tree S.R Y} {Z : Type u} [Nominal 𝔸 Z] {k : Y → Tree S.R Z}
    (hk : FunSupports (↑D : Set 𝔸) k) (hkd : ∀ y v, M.Diverges c₁ v → M.Diverges (k y) v)
    {w h₁ h₂ u r₁ : W} (hc₁ : J c₁ h₁) (hc₂ : L c₂ h₂) (hu : Join h₂ u r₁)
    (hw : Join h₁ r₁ w) (hs₁ : Supports (↑D : Set 𝔸) c₁) (hs₂ : Supports (↑D : Set 𝔸) c₂)
    (hsw : supp w ⊆ D) (hdiv : M.PDiv D c₁ c₂ w) : M.Diverges (c₂.bind k) w :=
  PDiv.proof_seq_of hE hI hW hJ hL hnb hk hkd hc₁ hc₂ hu hw hs₁ hs₂ hsw hdiv

/-- A pool that diverges: its sequential image does, if the local thread is never blocked. -/
theorem PDiv.seq (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {J : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop} (hJ : M.PersInv J)
    (hL : M.LocalInv L) (hnb : M.Unblocked L) {D : Finset 𝔸} {c₁ : Tree S.R X}
    {c₂ : Tree S.R Y} {w h₁ h₂ u r₁ : W} (hc₁ : J c₁ h₁) (hc₂ : L c₂ h₂) (hu : Join h₂ u r₁)
    (hw : Join h₁ r₁ w) (hs₁ : Supports (↑D : Set 𝔸) c₁) (hs₂ : Supports (↑D : Set 𝔸) c₂)
    (hsw : supp w ⊆ D) (hdiv : M.PDiv D c₁ c₂ w) :
    M.Diverges (c₂.bind fun y => c₁.bind fun x => Tree.ret (x, y)) w :=
  PDiv.proof_seq hE hI hW hJ hL hnb hc₁ hc₂ hu hw hs₁ hs₂ hsw hdiv

/-- The local thread followed by `k` diverges: the pool does, if the other thread diverges
wherever `k y` does.  This is a schedule. -/
theorem DivD.pDiv_of_seq_of (hI : M.NoInvent) {D : Finset 𝔸} {c₁ : Tree S.R X}
    {c₂ : Tree S.R Y} {Z : Type u} [Nominal 𝔸 Z] {k : Y → Tree S.R Z}
    (hkd : ∀ (y : Y) (D' : Finset 𝔸) (v : W), Supports (↑D' : Set 𝔸) c₁ → supp v ⊆ D' →
      M.DivD D' (k y) v → M.DivD D' c₁ v)
    {w : W} (hs₁ : Supports (↑D : Set 𝔸) c₁) (hs₂ : Supports (↑D : Set 𝔸) c₂)
    (hsw : supp w ⊆ D) (h : M.DivD D (c₂.bind k) w) : M.PDiv D c₁ c₂ w :=
  DivD.proof_pDiv_of_seq_of hI hkd hs₁ hs₂ hsw h

/-- A sequential image that diverges: the pool does. -/
theorem DivD.pDiv_of_seq (hI : M.NoInvent) {D : Finset 𝔸} {c₁ : Tree S.R X} {c₂ : Tree S.R Y}
    {w : W} (hs₁ : Supports (↑D : Set 𝔸) c₁) (hs₂ : Supports (↑D : Set 𝔸) c₂)
    (hsw : supp w ⊆ D)
    (h : M.DivD D (c₂.bind fun y => c₁.bind fun x => Tree.ret (x, y)) w) :
    M.PDiv D c₁ c₂ w :=
  DivD.proof_pDiv_of_seq hI hs₁ hs₂ hsw h

/-! ## A pool is symmetric -/

theorem PStep.swap {c₁ c₁' : Tree S.R X} {c₂ c₂' : Tree S.R Y} {w w' : W} {B : Finset 𝔸}
    (h : M.PStep c₁ c₂ w B c₁' c₂' w') : M.PStep c₂ c₁ w B c₂' c₁' w' :=
  PStep.proof_swap h

theorem PExits.swap {D : Finset 𝔸} {c₁ : Tree S.R X} {c₂ : Tree S.R Y} {w w' : W}
    {B : Finset 𝔸} {x : X} {y : Y} (h : M.PExits D c₁ c₂ w B x y w') :
    M.PExits D c₂ c₁ w B y x w' :=
  PExits.proof_swap h

theorem PReaches.swap {D : Finset 𝔸} {c₁ e₁ : Tree S.R X} {c₂ e₂ : Tree S.R Y} {w w' : W}
    (h : M.PReaches D c₁ c₂ w e₁ e₂ w') : M.PReaches D c₂ c₁ w e₂ e₁ w' := by
  induction h with
  | refl D c₁ c₂ w => exact PReaches.refl D c₂ c₁ w
  | step hs hd _ ih => exact PReaches.step hs.swap hd ih

theorem PDiv.swap {D : Finset 𝔸} {c₁ : Tree S.R X} {c₂ : Tree S.R Y} {w : W}
    (h : M.PDiv D c₁ c₂ w) : M.PDiv D c₂ c₁ w :=
  PDiv.proof_swap h

namespace Sched

variable (𝒮 : M.Sched)

/-- Beside a local thread that is never blocked, an interleaving diverges exactly when its
sequential image does. -/
theorem diverges_inter_seq (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {J : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop} (hJ : M.PersInv J)
    (hL : M.LocalInv L) (hnb : M.Unblocked L) {D : Finset 𝔸} {c₁ : Tree S.R X}
    {c₂ : Tree S.R Y} {w h₁ h₂ u r₁ : W} (hc₁ : J c₁ h₁) (hc₂ : L c₂ h₂) (hu : Join h₂ u r₁)
    (hw : Join h₁ r₁ w) (g : Known D c₁ c₂ w) :
    M.Diverges (𝒮.inter c₁ c₂) w ↔
      M.Diverges (c₂.bind fun y => c₁.bind fun x => Tree.ret (x, y)) w :=
  proof_diverges_inter_seq 𝒮 hE hI hW hJ hL hnb hc₁ hc₂ hu hw g

/-- Beside a local thread that is never blocked, an interleaving has the `out` of its
sequential image. -/
theorem out_inter_seq (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {J : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop} (hJ : M.PersInv J)
    (hL : M.LocalInv L) (hnb : M.Unblocked L) {D : Finset 𝔸} {c₁ : Tree S.R X}
    {c₂ : Tree S.R Y} {w h₁ h₂ u r₁ : W} (hc₁ : J c₁ h₁) (hc₂ : L c₂ h₂) (hu : Join h₂ u r₁)
    (hw : Join h₁ r₁ w) (g : Known D c₁ c₂ w) :
    M.out (𝒮.inter c₁ c₂) w =
      M.out (c₂.bind fun y => c₁.bind fun x => Tree.ret (x, y)) w :=
  proof_out_inter_seq 𝒮 hE hI hW hJ hL hnb hc₁ hc₂ hu hw g

/-! ### The local thread on the left -/

/-- Beside a local thread on the left, the runs of an interleaving that exit are the runs in
which that thread runs first. -/
theorem exitsD_inter_seq_left (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {L : Tree S.R X → W → Prop} {J : Tree S.R Y → W → Prop} (hL : M.LocalInv L)
    (hJ : M.PersInv J) {D : Finset 𝔸} {c₁ : Tree S.R X} {c₂ : Tree S.R Y} {w w' : W}
    {B : Finset 𝔸} {x : X} {y : Y} {h₁ h₂ u r₁ : W} (hc₁ : L c₁ h₁) (hc₂ : J c₂ h₂)
    (hu : Join h₂ u r₁) (hw : Join h₁ r₁ w) (g : Known D c₁ c₂ w) :
    M.ExitsD D (𝒮.inter c₁ c₂) w B (x, y) w' ↔
      M.ExitsD D (c₁.bind fun x => c₂.bind fun y => Tree.ret (x, y)) w B (x, y) w' :=
  proof_exitsD_inter_seq_left 𝒮 hI hW hL hJ hc₁ hc₂ hu hw g

/-- Beside a local thread on the left that is never blocked, an interleaving has the `out`
of "that thread, then the other". -/
theorem out_inter_seq_left (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {L : Tree S.R X → W → Prop} {J : Tree S.R Y → W → Prop} (hL : M.LocalInv L)
    (hJ : M.PersInv J) (hnb : M.Unblocked L) {D : Finset 𝔸} {c₁ : Tree S.R X}
    {c₂ : Tree S.R Y} {w h₁ h₂ u r₁ : W} (hc₁ : L c₁ h₁) (hc₂ : J c₂ h₂) (hu : Join h₂ u r₁)
    (hw : Join h₁ r₁ w) (g : Known D c₁ c₂ w) :
    M.out (𝒮.inter c₁ c₂) w =
      M.out (c₁.bind fun x => c₂.bind fun y => Tree.ret (x, y)) w :=
  proof_out_inter_seq_left 𝒮 hE hI hW hL hJ hnb hc₁ hc₂ hu hw g

/-- The same, for trees given by their actions.  Let the actions of `c₁` be ones that may
inhale, and those of `c₂` be local and never blocked; let neither tree fault from its part
alone.  Then `c₁ ∥ c₂` and its sequential image agree on `P₁ ∗ P₂`. -/
theorem agree_inter_seq (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {𝒜₁ 𝒜₂ : S.Act → Prop} (h𝒜₁ : ∀ a, 𝒜₁ a → M.PersAct a) (h𝒜₂ : ∀ a, 𝒜₂ a → M.LocalAct a)
    (hnb : ∀ a, 𝒜₂ a → ∀ (w : W) O, M.step a w = some O → O.Nonempty)
    {c₁ : Tree S.R X} {c₂ : Tree S.R Y} {s₁ s₂ : Finset 𝔸}
    (hs₁ : Supports (↑s₁ : Set 𝔸) c₁) (hs₂ : Supports (↑s₂ : Set 𝔸) c₂)
    (hA₁ : Acts 𝒜₁ c₁) (hA₂ : Acts 𝒜₂ c₂) {P₁ P₂ : Set W}
    (hf₁ : ∀ h ∈ P₁, ¬ M.Faults c₁ h) (hf₂ : ∀ h ∈ P₂, ¬ M.Faults c₂ h) :
    M.Agree (𝒮.inter c₁ c₂) (c₂.bind fun y => c₁.bind fun x => Tree.ret (x, y))
      (star P₁ P₂) :=
  proof_agree_inter_seq 𝒮 hE hI hW h𝒜₁ h𝒜₂ hnb hs₁ hs₂ hA₁ hA₂ hf₁ hf₂

/-- The same with the local thread on the left: `c₁ ∥ c₂` agrees with "`c₁`, then `c₂`". -/
theorem agree_inter_seq_left (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {𝒜₁ 𝒜₂ : S.Act → Prop} (h𝒜₁ : ∀ a, 𝒜₁ a → M.LocalAct a) (h𝒜₂ : ∀ a, 𝒜₂ a → M.PersAct a)
    (hnb : ∀ a, 𝒜₁ a → ∀ (w : W) O, M.step a w = some O → O.Nonempty)
    {c₁ : Tree S.R X} {c₂ : Tree S.R Y} {s₁ s₂ : Finset 𝔸}
    (hs₁ : Supports (↑s₁ : Set 𝔸) c₁) (hs₂ : Supports (↑s₂ : Set 𝔸) c₂)
    (hA₁ : Acts 𝒜₁ c₁) (hA₂ : Acts 𝒜₂ c₂) {P₁ P₂ : Set W}
    (hf₁ : ∀ h ∈ P₁, ¬ M.Faults c₁ h) (hf₂ : ∀ h ∈ P₂, ¬ M.Faults c₂ h) :
    M.Agree (𝒮.inter c₁ c₂) (c₁.bind fun x => c₂.bind fun y => Tree.ret (x, y))
      (star P₁ P₂) :=
  proof_agree_inter_seq_left 𝒮 hE hI hW h𝒜₁ h𝒜₂ hnb hs₁ hs₂ hA₁ hA₂ hf₁ hf₂

/-! ### The total mode -/

/-- The rule of `par` in the total mode, beside a local thread.  If `c₁` and `c₂` are total and
never blocked, then `c₁ ∥ c₂` does not diverge and is not blocked: every run of it exits,
whatever the schedule. -/
theorem inter_tripleTotal (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {J : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop} (hJ : M.PersInv J)
    (hL : M.LocalInv L) (hnbJ : M.Unblocked J) (hnbL : M.Unblocked L) {c₁ : Tree S.R X}
    {c₂ : Tree S.R Y} {P₁ P₂ : Set W} {Q₁ : Set (X × W)} {Q₂ : Set (Y × W)}
    (hT₁ : M.TripleTotal c₁ P₁ Q₁) (hT₂ : M.TripleTotal c₂ P₂ Q₂) {sQ₁ sQ₂ : Finset 𝔸}
    (hQ₁ : Supports (↑sQ₁ : Set 𝔸) Q₁) (hQ₂ : Supports (↑sQ₂ : Set 𝔸) Q₂) {s₁ s₂ : Finset 𝔸}
    (hs₁ : Supports (↑s₁ : Set 𝔸) c₁) (hs₂ : Supports (↑s₂ : Set 𝔸) c₂)
    (hJ₁ : ∀ h ∈ P₁, J c₁ h) (hL₂ : ∀ h ∈ P₂, L c₂ h) :
    M.TripleTotal (𝒮.inter c₁ c₂) (star P₁ P₂) (parPost 𝔸 Q₁ Q₂) :=
  proof_inter_tripleTotal 𝒮 hE hI hW hJ hL hnbJ hnbL hT₁ hT₂ hQ₁ hQ₂ hs₁ hs₂ hJ₁ hL₂

/-- The same, for trees given by their actions. -/
theorem inter_tripleTotal_acts (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {𝒜₁ 𝒜₂ : S.Act → Prop} (h𝒜₁ : ∀ a, 𝒜₁ a → M.PersAct a) (h𝒜₂ : ∀ a, 𝒜₂ a → M.LocalAct a)
    (hnb₁ : ∀ a, 𝒜₁ a → ∀ (w : W) O, M.step a w = some O → O.Nonempty)
    (hnb₂ : ∀ a, 𝒜₂ a → ∀ (w : W) O, M.step a w = some O → O.Nonempty)
    {c₁ : Tree S.R X} {c₂ : Tree S.R Y} (hA₁ : Acts 𝒜₁ c₁) (hA₂ : Acts 𝒜₂ c₂)
    {P₁ P₂ : Set W} {Q₁ : Set (X × W)} {Q₂ : Set (Y × W)}
    (hT₁ : M.TripleTotal c₁ P₁ Q₁) (hT₂ : M.TripleTotal c₂ P₂ Q₂) {sQ₁ sQ₂ : Finset 𝔸}
    (hQ₁ : Supports (↑sQ₁ : Set 𝔸) Q₁) (hQ₂ : Supports (↑sQ₂ : Set 𝔸) Q₂) {s₁ s₂ : Finset 𝔸}
    (hs₁ : Supports (↑s₁ : Set 𝔸) c₁) (hs₂ : Supports (↑s₂ : Set 𝔸) c₂) :
    M.TripleTotal (𝒮.inter c₁ c₂) (star P₁ P₂) (parPost 𝔸 Q₁ Q₂) :=
  proof_inter_tripleTotal_acts 𝒮 hE hI hW h𝒜₁ h𝒜₂ hnb₁ hnb₂ hA₁ hA₂ hT₁ hT₂ hQ₁ hQ₂ hs₁ hs₂

end Sched

section Ghost

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}
  {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-- A local action of a typed term has an outcome when it does not fault, if the actions of
the machine have. -/
theorem GLocal.nonempty
    (hnb₀ : ∀ (a : S₀.Act) (w : W) O, M₀.step a w = some O → O.Nonempty)
    {a : (ghostSig 𝔸 S₀ El W).Act} (h : GLocal El M₀ a) (w : W)
    (O : Set (Res 𝔸 ((ghostSig 𝔸 S₀ El W).Ret a.kind × W)))
    (hst : (M₀.withGhost El).step a w = some O) : O.Nonempty :=
  GLocal.proof_nonempty hnb₀ h w O hst

/-- The sequential image, in the machine with ghost steps.  Let `c₁` have the actions of a
typed term, and `c₂` those of a typed term without `inhale`; either may have the choice of the
scheduler, so either may be an interleaving.  If both have triples, and no action of the
machine is blocked, then `c₁ ∥ c₂` and `c₂ ; (y ↦ c₁ ; (x ↦ ret (x, y)))` agree on `P₁ ∗ P₂`. -/
theorem Sched.agree_inter_seq_ghost (𝒮 : (M₀.withGhost El).Sched) (hE₀ : M₀.Equivariant)
    (hI₀ : M₀.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hnb₀ : ∀ (a : S₀.Act) (w : W) O, M₀.step a w = some O → O.Nonempty)
    {c₁ : Tree (ghostSig 𝔸 S₀ El W).R X} {c₂ : Tree (ghostSig 𝔸 S₀ El W).R Y}
    (hA₁ : Acts (fun a => GAct El M₀ a ∨ a = 𝒮.ch) c₁)
    (hA₂ : Acts (fun a => GLocal El M₀ a ∨ a = 𝒮.ch) c₂)
    {P₁ P₂ : Set W} {Q₁ : Set (X × W)} {Q₂ : Set (Y × W)}
    (hT₁ : (M₀.withGhost El).Triple c₁ P₁ Q₁) (hT₂ : (M₀.withGhost El).Triple c₂ P₂ Q₂)
    {s₁ s₂ : Finset 𝔸} (hs₁ : Supports (↑s₁ : Set 𝔸) c₁) (hs₂ : Supports (↑s₂ : Set 𝔸) c₂) :
    (M₀.withGhost El).Agree (𝒮.inter c₁ c₂)
      (c₂.bind fun y => c₁.bind fun x => Tree.ret (x, y)) (star P₁ P₂) :=
  Sched.proof_agree_inter_seq_ghost 𝒮 hE₀ hI₀ hW1 hnb₀ hA₁ hA₂ hT₁ hT₂ hs₁ hs₂

/-- The same with the term without `inhale` on the left: it runs first. -/
theorem Sched.agree_inter_seq_left_ghost (𝒮 : (M₀.withGhost El).Sched) (hE₀ : M₀.Equivariant)
    (hI₀ : M₀.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hnb₀ : ∀ (a : S₀.Act) (w : W) O, M₀.step a w = some O → O.Nonempty)
    {c₁ : Tree (ghostSig 𝔸 S₀ El W).R X} {c₂ : Tree (ghostSig 𝔸 S₀ El W).R Y}
    (hA₁ : Acts (fun a => GLocal El M₀ a ∨ a = 𝒮.ch) c₁)
    (hA₂ : Acts (fun a => GAct El M₀ a ∨ a = 𝒮.ch) c₂)
    {P₁ P₂ : Set W} {Q₁ : Set (X × W)} {Q₂ : Set (Y × W)}
    (hT₁ : (M₀.withGhost El).Triple c₁ P₁ Q₁) (hT₂ : (M₀.withGhost El).Triple c₂ P₂ Q₂)
    {s₁ s₂ : Finset 𝔸} (hs₁ : Supports (↑s₁ : Set 𝔸) c₁) (hs₂ : Supports (↑s₂ : Set 𝔸) c₂) :
    (M₀.withGhost El).Agree (𝒮.inter c₁ c₂)
      (c₁.bind fun x => c₂.bind fun y => Tree.ret (x, y)) (star P₁ P₂) :=
  Sched.proof_agree_inter_seq_left_ghost 𝒮 hE₀ hI₀ hW1 hnb₀ hA₁ hA₂ hT₁ hT₂ hs₁ hs₂

/-- The rule of `par` in the total mode, in the machine with ghost steps, for trees of
typed terms without `inhale`. -/
theorem Sched.inter_tripleTotal_ghost (𝒮 : (M₀.withGhost El).Sched) (hE₀ : M₀.Equivariant)
    (hI₀ : M₀.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    (hnb₀ : ∀ (a : S₀.Act) (w : W) O, M₀.step a w = some O → O.Nonempty)
    {c₁ : Tree (ghostSig 𝔸 S₀ El W).R X} {c₂ : Tree (ghostSig 𝔸 S₀ El W).R Y}
    (hA₁ : Acts (fun a => GLocal El M₀ a ∨ a = 𝒮.ch) c₁)
    (hA₂ : Acts (fun a => GLocal El M₀ a ∨ a = 𝒮.ch) c₂)
    {P₁ P₂ : Set W} {Q₁ : Set (X × W)} {Q₂ : Set (Y × W)}
    (hT₁ : (M₀.withGhost El).TripleTotal c₁ P₁ Q₁)
    (hT₂ : (M₀.withGhost El).TripleTotal c₂ P₂ Q₂) {sQ₁ sQ₂ : Finset 𝔸}
    (hQ₁ : Supports (↑sQ₁ : Set 𝔸) Q₁) (hQ₂ : Supports (↑sQ₂ : Set 𝔸) Q₂) {s₁ s₂ : Finset 𝔸}
    (hs₁ : Supports (↑s₁ : Set 𝔸) c₁) (hs₂ : Supports (↑s₂ : Set 𝔸) c₂) :
    (M₀.withGhost El).TripleTotal (𝒮.inter c₁ c₂) (star P₁ P₂) (parPost 𝔸 Q₁ Q₂) :=
  Sched.proof_inter_tripleTotal_ghost 𝒮 hE₀ hI₀ hW1 hnb₀ hA₁ hA₂ hT₁ hT₂ hQ₁ hQ₂ hs₁ hs₂

end Ghost

end Machine

end SSA
