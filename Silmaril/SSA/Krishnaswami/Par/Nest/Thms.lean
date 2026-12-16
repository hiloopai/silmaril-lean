module

public import Silmaril.SSA.Krishnaswami.Par.Nest.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Par.Nest

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Nest.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-- The choice of a scheduler is a local action. -/
theorem Sched.localAct (𝒮 : M.Sched) : M.LocalAct 𝒮.ch :=
  Sched.proof_localAct 𝒮

/-! ## The actions of a tree -/

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 X] in
theorem Acts.ret (𝒜 : S.Act → Prop) (x : X) : Acts 𝒜 (Tree.ret x : Tree S.R X) :=
  Acts.proof_ret 𝒜 x

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 X] in
theorem Acts.bot (𝒜 : S.Act → Prop) : Acts 𝒜 (⊥ : Tree S.R X) :=
  ⟨fun c => c = ⊥, rfl, fun _ a κ hc e => (Tree.bot_ne_node a κ (hc ▸ e)).elim⟩

/-- The actions of `c ; d`. -/
theorem Acts.bind {𝒜 : S.Act → Prop} {c : Tree S.R X} {d : X → Tree S.R Y} (hc : Acts 𝒜 c)
    (hd : ∀ x, Acts 𝒜 (d x)) : Acts 𝒜 (Tree.bind c d) :=
  Acts.proof_bind hc hd

omit [Nominal 𝔸 X] [Nominal 𝔸 Y] in
/-- The actions of `c₁ ∥ c₂`: the choice, and the actions of `c₁` and `c₂`. -/
theorem Acts.inter (𝒮 : M.Sched) {𝒜 : S.Act → Prop} (hch : 𝒜 𝒮.ch) {c₁ : Tree S.R X}
    {c₂ : Tree S.R Y} (h₁ : Acts 𝒜 c₁) (h₂ : Acts 𝒜 c₂) : Acts 𝒜 (𝒮.inter c₁ c₂) :=
  Acts.proof_inter 𝒮 hch h₁ h₂

namespace Thread

variable {𝒜 : S.Act → Prop}

/-- The rule of `par`, for threads that may be interleavings. -/
theorem inter (𝒮 : M.Sched) (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    (h𝒜 : ∀ a, 𝒜 a → M.PersAct a) (hch : 𝒜 𝒮.ch) {c₁ : Tree S.R X} {c₂ : Tree S.R Y}
    {P₁ P₂ : Set W} {Q₁ : Set (X × W)} {Q₂ : Set (Y × W)} (t₁ : M.Thread 𝒜 c₁ P₁ Q₁)
    (t₂ : M.Thread 𝒜 c₂ P₂ Q₂) :
    M.Thread 𝒜 (𝒮.inter c₁ c₂) (star P₁ P₂) (parPost 𝔸 Q₁ Q₂) :=
  proof_inter 𝒮 hE hW h𝒜 hch t₁ t₂

/-- Sequencing. -/
theorem bind (hE : M.Equivariant) {c : Tree S.R X} {d : X → Tree S.R Y}
    {P : Set W} {Q : Set (X × W)} {Q' : Set (Y × W)} (t : M.Thread 𝒜 c P Q)
    (hd : ∀ x, M.Thread 𝒜 (d x) {h | (x, h) ∈ Q} Q') {sd : Finset 𝔸}
    (hsd : FunSupports (↑sd : Set 𝔸) d) [Inhabited X] : M.Thread 𝒜 (Tree.bind c d) P Q' :=
  proof_bind hE t hd hsd

end Thread

section Ghost

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}

/-- In the machine with ghost steps: the actions of a typed term, and the choice. -/
theorem Sched.ghost_persAct (𝒮 : (M₀.withGhost El).Sched) (hW1 : NomSepAlg.W1 𝔸 W)
    (a : (ghostSig 𝔸 S₀ El W).Act) (h : GAct El M₀ a ∨ a = 𝒮.ch) :
    (M₀.withGhost El).PersAct a := by
  rcases h with h | rfl
  · exact h.persAct hW1
  · exact 𝒮.localAct.persAct

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [∀ k, Nominal 𝔸 (S₀.Ret k)] in
private theorem arg_fixed {π : FinPerm 𝔸} {a : S₀.Act} (h : π • a = a) : π • a.arg = a.arg := by
  obtain ⟨k, v⟩ := a
  have h' : (⟨k, π • v⟩ : S₀.Act) = ⟨k, v⟩ := h
  injection h' with _ h2

variable (El) in
/-- A scheduler of a machine is one of the machine with ghost steps. -/
def Sched.ghost (𝒮 : M₀.Sched) : (M₀.withGhost El).Sched where
  ch := ⟨.inl 𝒮.ch.kind, 𝒮.ch.arg⟩
  l := 𝒮.l
  r := 𝒮.r
  ne := 𝒮.ne
  fix_ch := fun π => by
    show (⟨.inl 𝒮.ch.kind, π • 𝒮.ch.arg⟩ : (ghostSig 𝔸 S₀ El W).Act) = _
    rw [arg_fixed (𝒮.fix_ch π)]
  fix_res := 𝒮.fix_res
  step_eq := 𝒮.step_eq

end Ghost

end Machine

end SSA
