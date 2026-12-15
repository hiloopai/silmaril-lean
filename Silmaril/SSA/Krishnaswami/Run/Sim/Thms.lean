module

public import Silmaril.SSA.Krishnaswami.Run.Sim.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Run.Sim

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Sim.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom

open scoped Pointwise

namespace Nom.Res

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {α β : Type*} [Nominal 𝔸 α] [Nominal 𝔸 β]

/-- A change of representative under a binder: if `π` takes the representative `(C, p)` to
`(C', p')` and fixes `F`, and the names of `o` are among those of `p` and `F`, then
`νC'. (π · o) = νC. o`. -/
theorem nu_transport {C C' F : Finset 𝔸} {p : α} {π : FinPerm 𝔸}
    (hF : ∀ a ∈ F, π a = a) (hout : ∀ a ∈ supp p, a ∉ C → π a = a)
    (hiff : ∀ a ∈ supp p, (a ∈ C ↔ π a ∈ C')) (hC : Disjoint C F) (hC' : Disjoint C' F)
    (o : Res 𝔸 β) (ho : supp o ⊆ supp p ∪ F) : nu C' (π • o) = nu C o :=
  proof_nu_transport hF hout hiff hC hC' o ho

theorem supp_inl {γ : Type*} [Nominal 𝔸 γ] (y : α) : supp (𝔸 := 𝔸) (Sum.inl y : α ⊕ γ) = supp y :=
  proof_supp_inl y

theorem supp_inr {γ : Type*} [Nominal 𝔸 γ] (y : α) : supp (𝔸 := 𝔸) (Sum.inr y : γ ⊕ α) = supp y :=
  proof_supp_inr y

/-- An equation between outcomes at `inl` does not depend on the other summand. -/
theorem mk_inl_eq {γ γ' : Type*} [Nominal 𝔸 γ] [Nominal 𝔸 γ'] {B B' : Finset 𝔸} {y y' : α}
    {w w' : β} (h : mk B ((Sum.inl y : α ⊕ γ), w) = mk B' (Sum.inl y', w')) :
    mk B ((Sum.inl y : α ⊕ γ'), w) = mk B' (Sum.inl y', w') :=
  proof_mk_inl_eq h

end Nom.Res

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

/-- A tree with a finite support that does not fault, is not blocked and does not diverge
has an exit. -/
theorem exists_exit (hI : M.NoInvent) {c : Tree S.R X} {s : Finset 𝔸}
    (hs : Supports (↑s : Set 𝔸) c) {w : W} (hnf : ¬ M.Faults c w) (hnb : ¬ M.Blocked c w)
    (hnd : ¬ M.Diverges c w) : ∃ B x w', M.Exits c w B x w' :=
  proof_exists_exit hI hs hnf hnb hnd

section Sim

variable {c : X → Tree S.R (Y ⊕ X)} {d : Z → Tree S.R (Y ⊕ Z)} {m : X → Tree S.R Z}
  {Q : Set (Y × W)} {I : Set (X × W)} {J : Set (Z × W)} {D : Finset 𝔸} {g : W}

theorem SimGood.smul {sI : Finset 𝔸} (hI : Supports (↑sI : Set 𝔸) I) {π : FinPerm 𝔸}
    (hπ : ∀ a ∈ sI, π a = a) (hg : π • g = g) {x : X} {w : W} (h : M.SimGood I g x w) :
    M.SimGood I g (π • x) (π • w) :=
  SimGood.proof_smul hI hπ hg h

theorem fst_of_mk_eq {α β : Type*} [Nominal 𝔸 α] [Nominal 𝔸 β] {B B' : Finset 𝔸} {a a' : α}
    {w w' : β} (h : (Res.mk B (a, w) : Res 𝔸 (α × β)) = Res.mk B' (a', w')) :
    ∃ π : FinPerm 𝔸, π • a = a' :=
  proof_fst_of_mk_eq h

namespace SimHyp

variable (H : SimHyp M c d m Q I J g D)

include H

theorem hats : FunSupports (↑D : Set 𝔸) (hat (Y := Y) m) :=
  proof_hats H

omit H in
theorem unfold_right (x : X) : Tree.bind (m x) (Tree.dagger d) =
    Tree.bind (Tree.bind (m x) d) (Sum.elim Tree.ret (Tree.dagger d)) :=
  proof_unfold_right x

theorem triple_md (x : X) :
    M.Triple (Tree.bind (m x) d) {h | (x, h) ∈ I} (sumPost Q J) :=
  proof_triple_md H x

/-- The hypothesis, as a statement about exits and divergence. -/
theorem sim_iff {x : X} {w : W} (hg : M.SimGood I g x w) :
    ¬ M.Faults (Tree.bind (c x) (hat m)) w ∧
    (∀ o, M.ExitsTo (Tree.bind (c x) (hat m)) w o ↔ M.ExitsTo (Tree.bind (m x) d) w o) ∧
      (M.Diverges (Tree.bind (c x) (hat m)) w ↔ M.Diverges (Tree.bind (m x) d) w) :=
  proof_sim_iff H hg

/-- An exit of `c x` at `inr x'` whose names avoid `D` leaves a good state. -/
theorem good_next {x x' : X} {w w₁ : W} {B : Finset 𝔸} (hg : M.SimGood I g x w)
    (hex : M.Exits (c x) w B (Sum.inr x') w₁) (hB : Disjoint B D) : M.SimGood I g x' w₁ :=
  proof_good_next H hg hex hB

/-- An exit of `c x ; m̂` at `inl` is an exit of `c x`. -/
theorem hat_inl {x : X} {w w' : W} {B : Finset 𝔸} {y : Y}
    (h : M.ExitsTo (Tree.bind (c x) (hat m)) w (Res.mk B (Sum.inl y, w'))) :
    M.ExitsTo (c x) w (Res.mk B (Sum.inl y, w')) :=
  proof_hat_inl H h

/-- An exit of `c x ; m̂` at `inr` is an exit of `c x` at some `inr x'` and then an exit of
`m x'`. -/
theorem hat_inr {x : X} {w v : W} {B : Finset 𝔸} {z : Z}
    (h : M.ExitsTo (Tree.bind (c x) (hat m)) w (Res.mk B (Sum.inr z, v))) (D' : Finset 𝔸) :
    ∃ B₃ x' w₃ B₅ z₅ v₅, M.Exits (c x) w B₃ (Sum.inr x') w₃ ∧ M.Exits (m x') w₃ B₅ z₅ v₅ ∧
      Disjoint (B₃ ∪ B₅) D' ∧
      (Res.mk B (Sum.inr z, v) : Res 𝔸 ((Y ⊕ Z) × W)) = Res.mk (B₃ ∪ B₅) (Sum.inr z₅, v₅) :=
  proof_hat_inr H h D'

/-- A run of rounds of `c` that exits is an exit of `m x ; d†`. -/
theorem exits_right {e : Tree S.R (Y ⊕ X)} {w w' : W} {B : Finset 𝔸} {y : Y}
    (h : M.RExits c D e w B y w') :
    ∀ x, e = c x → M.SimGood I g x w →
      M.ExitsTo (Tree.bind (m x) (Tree.dagger d)) w (Res.mk B (y, w')) :=
  proof_exits_right H h

end SimHyp

end Sim

theorem ExitsTo.smul' (hE : M.Equivariant) {e : Tree S.R X} {w : W} {o : Res 𝔸 (X × W)}
    (h : M.ExitsTo e w o) (π : FinPerm 𝔸) : M.ExitsTo (π • e) (π • w) (π • o) :=
  ExitsTo.proof_smul' hE h π

theorem OneOut.exits_eq {e : Tree S.R X} {w : W} (h : M.OneOut e w) {B B' : Finset 𝔸} {x x' : X}
    {w' w'' : W} (h1 : M.Exits e w B x w') (h2 : M.Exits e w B' x' w'') :
    Res.mk B (x, w') = Res.mk B' (x', w'') :=
  OneOut.proof_exits_eq h h1 h2

theorem disjoint_map_of_fixes {B D : Finset 𝔸} {π : FinPerm 𝔸} (hπ : ∀ a ∈ D, π a = a)
    (h : Disjoint B D) : Disjoint (B.map π.toEmbedding) D :=
  proof_disjoint_map_of_fixes hπ h

section Sim2

variable {c : X → Tree S.R (Y ⊕ X)} {d : Z → Tree S.R (Y ⊕ Z)} {m : X → Tree S.R Z}
  {Q : Set (Y × W)} {I : Set (X × W)} {J : Set (Z × W)} {D : Finset 𝔸} {g : W}

namespace SimHyp

variable (H : SimHyp M c d m Q I J g D)

include H

theorem fixc {π : FinPerm 𝔸} (hπ : ∀ a ∈ D, π a = a) : ∀ a ∈ (↑D : Set 𝔸), π a = a :=
  proof_fixc H hπ

theorem good_smul {π : FinPerm 𝔸} (hπ : ∀ a ∈ D, π a = a) {x : X} {w : W}
    (hg : M.SimGood I g x w) : M.SimGood I g (π • x) (π • w) :=
  proof_good_smul H hπ hg

theorem m_total {x : X} {w : W} (hg : M.SimGood I g x w) :
    ¬ M.Faults (m x) w ∧ ¬ M.Diverges (m x) w ∧ ¬ M.Blocked (m x) w :=
  proof_m_total H hg

theorem m_exit {x : X} {w : W} (hg : M.SimGood I g x w) :
    ∃ B z v, M.Exits (m x) w B z v ∧ Disjoint B D :=
  proof_m_exit H hg

theorem good_m {x : X} {z : Z} {w v : W} {B : Finset 𝔸} (hg : M.SimGood I g x w)
    (hex : M.Exits (m x) w B z v) (hB : Disjoint B D) : M.SimGood J g z v :=
  proof_good_m H hg hex hB

/-- An exit of `c x` at `inr x'` and then an exit of `m x'` is an exit of `c x ; m̂`. -/
theorem hat_exit {x x' : X} {w w₁ v : W} {B₁ B₂ : Finset 𝔸} {z : Z}
    (h1 : M.Exits (c x) w B₁ (Sum.inr x') w₁) (hB : Disjoint B₁ D)
    (h2 : M.Exits (m x') w₁ B₂ z v) :
    M.ExitsTo (Tree.bind (c x) (hat m)) w (Res.mk (B₁ ∪ B₂) (Sum.inr z, v)) :=
  proof_hat_exit H h1 hB h2

/-- An exit of `m x` and then a run of rounds of `d` that exits is an exit of `c† x`. -/
theorem exits_left {e : Tree S.R (Y ⊕ Z)} {v v' : W} {B : Finset 𝔸} {y : Y}
    (h : M.RExits d D e v B y v') :
    ∀ (x : X) (w : W) (B₁ : Finset 𝔸) (z : Z), e = d z → M.SimGood I g x w →
      M.Exits (m x) w B₁ z v → Disjoint B₁ D →
      M.ExitsTo (Tree.dagger c x) w (Res.mk (B₁ ∪ B) (y, v')) :=
  proof_exits_left H h

/-- Step 3: if `m x ; d†` can diverge from a good state, so can `c† x`. -/
theorem div_left {x : X} {w : W} (hg : M.SimGood I g x w)
    (hdiv : M.Diverges (Tree.bind (m x) (Tree.dagger d)) w) : M.Diverges (Tree.dagger c x) w :=
  proof_div_left H hg hdiv

theorem simT_smul {π : FinPerm 𝔸} (hπ : ∀ a ∈ D, π a = a) {z : Z} {v : W}
    (h : M.SimT c m I g D z v) : M.SimT c m I g D (π • z) (π • v) :=
  proof_simT_smul H hπ h

/-- Step 4, from the closure of `SimT` under a round of `d`. -/
theorem div_right_of
    (hT : ∀ z v, M.SimT c m I g D z v → M.Diverges (d z) v ∨
      ∃ B z' v', M.Exits (d z) v B (Sum.inr z') v' ∧ Disjoint B D ∧ M.SimT c m I g D z' v')
    {x : X} {w : W} (hg : M.SimGood I g x w) (hdiv : M.Diverges (Tree.dagger c x) w) :
    M.Diverges (Tree.bind (m x) (Tree.dagger d)) w :=
  proof_div_right_of H hT hg hdiv

/-- Step 4 under (i): `m` has one outcome. -/
theorem stepT_fun (hfun : ∀ x w, M.SimGood I g x w → M.OneOut (m x) w) :
    ∀ z v, M.SimT c m I g D z v → M.Diverges (d z) v ∨
      ∃ B z' v', M.Exits (d z) v B (Sum.inr z') v' ∧ Disjoint B D ∧ M.SimT c m I g D z' v' :=
  proof_stepT_fun H hfun

/-- Step 4 under (ii): `c` has one outcome and `d` does not block. -/
theorem stepT_det (hdet : ∀ x w, M.SimGood I g x w → M.OneOut (c x) w)
    (hnb : ∀ z v, M.SimGood J g z v → M.Diverges (d z) v ∨ ∃ o, M.ExitsTo (d z) v o) :
    ∀ z v, M.SimT c m I g D z v → M.Diverges (d z) v ∨
      ∃ B z' v', M.Exits (d z) v B (Sum.inr z') v' ∧ Disjoint B D ∧ M.SimT c m I g D z' v' :=
  proof_stepT_det H hdet hnb

/-- 3.11 for one frame, from the closure of `SimT`. -/
theorem out_eq (Qs : Supports (↑D : Set 𝔸) Q)
    (hT : ∀ z v, M.SimT c m I g D z v → M.Diverges (d z) v ∨
      ∃ B z' v', M.Exits (d z) v B (Sum.inr z') v' ∧ Disjoint B D ∧ M.SimT c m I g D z' v')
    {x : X} (hx : supp x ⊆ D) {h w : W} (hh : (x, h) ∈ I) (hj : SepAlg.Join h g w) :
    M.out (Tree.dagger c x) w = M.out (Tree.bind (m x) (Tree.dagger d)) w :=
  proof_out_eq H Qs hT hx hh hj

end SimHyp

end Sim2

end Machine

end SSA
