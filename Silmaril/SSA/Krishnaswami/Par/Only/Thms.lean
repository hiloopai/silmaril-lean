module

public import Silmaril.SSA.Krishnaswami.Par.Only.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Par.Only

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Only.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {X : Type u} [Nominal 𝔸 X]

section Sub

variable {M' M : Machine 𝔸 S W}

theorem Sub.reaches_of (h : M'.Sub M) {c c' : Tree S.R X} {w w' : W}
    (hr : M.Reaches c w c' w') (hnf : ¬ M'.Faults c w) :
    M'.Reaches c w c' w' ∧ ¬ M'.Faults c' w' :=
  Sub.proof_reaches_of h hr hnf

theorem Sub.not_faults (h : M'.Sub M) {c : Tree S.R X} {w : W} (hnf : ¬ M'.Faults c w) :
    ¬ M.Faults c w :=
  Sub.proof_not_faults h hnf

theorem Sub.exits_of (h : M'.Sub M) {c : Tree S.R X} {w w' : W} {B : Finset 𝔸} {x : X}
    (hx : M.Exits c w B x w') (hnf : ¬ M'.Faults c w) : M'.Exits c w B x w' :=
  Sub.proof_exits_of h hx hnf

theorem Sub.diverges_of (h : M'.Sub M) {c : Tree S.R X} {w : W} (hd : M.Diverges c w)
    (hnf : ¬ M'.Faults c w) : M'.Diverges c w :=
  Sub.proof_diverges_of h hd hnf

theorem Sub.blocked_of (h : M'.Sub M) {c : Tree S.R X} {w : W} (hb : M.Blocked c w)
    (hnf : ¬ M'.Faults c w) : M'.Blocked c w :=
  Sub.proof_blocked_of h hb hnf

/-- A triple of `M'` is a triple of `M`. -/
theorem Sub.triple (h : M'.Sub M) {c : Tree S.R X} {P : Set W} {Q : Set (X × W)}
    (hT : M'.Triple c P Q) : M.Triple c P Q := fun p hp g w hj =>
  ⟨h.not_faults (hT p hp g w hj).1, fun B x w' hx =>
    (hT p hp g w hj).2 B x w' (h.exits_of hx (hT p hp g w hj).1)⟩

theorem Sub.tripleTotal (h : M'.Sub M) {c : Tree S.R X} {P : Set W} {Q : Set (X × W)}
    (hT : M'.TripleTotal c P Q) : M.TripleTotal c P Q :=
  ⟨h.triple hT.1, fun p hp g w hj =>
    ⟨fun hd => (hT.2 p hp g w hj).1 (h.diverges_of hd (hT.1 p hp g w hj).1),
      fun hb => (hT.2 p hp g w hj).2 (h.blocked_of hb (hT.1 p hp g w hj).1)⟩⟩

end Sub

section Only

variable {M : Machine 𝔸 S W} {𝒜 : S.Act → Prop}

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem only_step_of {a : S.Act} (h : 𝒜 a) (w : W) : (M.only 𝒜).step a w = M.step a w :=
  proof_only_step_of h w

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem only_step_not {a : S.Act} (h : ¬ 𝒜 a) (w : W) : (M.only 𝒜).step a w = none :=
  proof_only_step_not h w

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
/-- An action that does not fault in `M.only 𝒜` is in `𝒜`. -/
theorem only_mem {a : S.Act} {w : W} (h : (M.only 𝒜).step a w ≠ none) : 𝒜 a :=
  proof_only_mem h

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem only_sub (M : Machine 𝔸 S W) (𝒜 : S.Act → Prop) : (M.only 𝒜).Sub M :=
  proof_only_sub M 𝒜

/-- Every action of `M.only 𝒜` keeps the frame, if those of `𝒜` do in `M`. -/
theorem only_persAct (h : ∀ a, 𝒜 a → M.PersAct a) (a : S.Act) : (M.only 𝒜).PersAct a :=
  proof_only_persAct h a

/-- Every action of `M.only 𝒜` is local, if those of `𝒜` are in `M`. -/
theorem only_localAct (h : ∀ a, 𝒜 a → M.LocalAct a) (a : S.Act) : (M.only 𝒜).LocalAct a :=
  proof_only_localAct h a

theorem only_equivariant (hE : M.Equivariant) (h𝒜 : ∀ (π : FinPerm 𝔸) a, 𝒜 a → 𝒜 (π • a)) :
    (M.only 𝒜).Equivariant :=
  proof_only_equivariant hE h𝒜

theorem only_noInvent (hI : M.NoInvent) : (M.only 𝒜).NoInvent :=
  proof_only_noInvent hI

/-- A tree whose actions are in `𝒜`, safe in `M`, is safe in `M.only 𝒜`. -/
theorem Safe.only {I : Set W} {Q : Finset 𝔸 → Set (X × W)} {D : Finset 𝔸} {c : Tree S.R X}
    {h : W} (hA : Acts 𝒜 c) (hs : M.Safe I D c h Q) : (M.only 𝒜).Safe I D c h Q :=
  Safe.proof_only hA hs

end Only

end Machine

end SSA
