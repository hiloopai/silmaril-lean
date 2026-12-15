module

public import Silmaril.SSA.Krishnaswami.Par.AlongIter.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Par.AlongIter

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/AlongIter.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

namespace Env

variable {𝔸 : Type*} [DecidableEq 𝔸] {W : Type*} [NomSepAlg 𝔸 W]

/-- An environment with names, with a flag, is an environment with names. -/
theorem Named.flag {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} (hN : E.Named G) :
    E.flag.Named G :=
  Named.proof_flag hN

omit [DecidableEq 𝔸] [NomSepAlg 𝔸 W] in
/-- The state of an environment with a flag has the names of the state. -/
theorem supports_flag {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {s : Set 𝔸} {q : E.Q}
    (b : Bool) : Supports s (E.withFlag q b) ↔ Supports s q :=
  proof_supports_flag b

end Env

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

variable {M} {c c' : X → Tree S.R (Y ⊕ X)} {sc : Finset 𝔸}

local notation "res" e:max => Tree.bind e (Sum.elim Tree.ret (Tree.dagger c))

section Plain

variable {E : Env 𝔸 W}

/-! ### Runs beside an environment, one step at a time -/

theorem AExits.inv {Z : Type u} [Nominal 𝔸 Z] {D : Finset 𝔸} {e : Tree S.R Z} {h h' : W}
    {q q'' : E.Q} {B N : Finset 𝔸} {z : Z} (r : M.AExits E D e h q B N z h' q'') :
    (e = Tree.ret z ∧ B = ∅ ∧ N = ∅ ∧ h' = h ∧ q'' = q) ∨
    (∃ w B₀ e₁ w' h₁ B', Join h (E.frame q) w ∧ M.Step e w B₀ e₁ w' ∧ Join h₁ (E.frame q) w' ∧
      Disjoint B₀ D ∧ M.AExits E (D ∪ B₀) e₁ h₁ q B' N z h' q'' ∧ B = B₀ ∪ B') ∨
    (∃ N₀ acc q₀ w N', E.move q N₀ acc q₀ ∧ Join h (E.frame q₀) w ∧ Disjoint N₀ D ∧
      Disjoint N₀ (supp h) ∧ M.AExits E (D ∪ N₀) e h q₀ B N' z h' q'' ∧ N = N₀ ∪ N') :=
  AExits.proof_inv r

/-! ### Rounds that exit -/

theorem ARExits.step {D : Finset 𝔸} {e e₁ : Tree S.R (Y ⊕ X)} {h h₁ w w' h' : W} {q q'' : E.Q}
    {B B' N : Finset 𝔸} {y : Y} (hj : Join h (E.frame q) w) (hs : M.Step e w B e₁ w')
    (hj' : Join h₁ (E.frame q) w') (hd : Disjoint B D)
    (r : M.ARExits c E (D ∪ B) e₁ h₁ q B' N y h' q'') :
    M.ARExits c E D e h q (B ∪ B') N y h' q'' :=
  ARExits.proof_step hj hs hj' hd r

theorem ARExits.move {D : Finset 𝔸} {e : Tree S.R (Y ⊕ X)} {h w h' : W} {q q' q'' : E.Q}
    {B N N' : Finset 𝔸} {y : Y} {acc : Bool} (hm : E.move q N acc q')
    (hj : Join h (E.frame q') w)
    (hd : Disjoint N D) (hdh : Disjoint N (supp h))
    (r : M.ARExits c E (D ∪ N) e h q' B N' y h' q'') :
    M.ARExits c E D e h q B (N ∪ N') y h' q'' :=
  ARExits.proof_move hm hj hd hdh r

theorem ARExits.ret_inr {D : Finset 𝔸} {h h' : W} {q q'' : E.Q} {B N : Finset 𝔸} {x' : X}
    {y : Y} (r : M.ARExits c E D (c x') h q B N y h' q'') :
    M.ARExits c E D (Tree.ret (Sum.inr x')) h q B N y h' q'' :=
  ARExits.proof_ret_inr r

theorem ARExits.silent {D : Finset 𝔸} {h h' : W} {q q'' : E.Q} {B N : Finset 𝔸} {x x' : X}
    {y : Y} (hs : Tree.Silent c x x') (r : M.ARExits c E D (c x') h q B N y h' q'') :
    M.ARExits c E D (c x) h q B N y h' q'' :=
  ARExits.proof_silent hs r

/-! ### Rounds to a configuration -/

theorem ARRuns.step {D : Finset 𝔸} {e e₁ : Tree S.R (Y ⊕ X)} {t' : Tree S.R Y}
    {h h₁ w w' h' : W} {q q' : E.Q} {B B' N : Finset 𝔸} (hj : Join h (E.frame q) w)
    (hs : M.Step e w B e₁ w') (hj' : Join h₁ (E.frame q) w') (hd : Disjoint B D)
    (r : M.ARRuns c E (D ∪ B) e₁ h₁ q B' N t' h' q') :
    M.ARRuns c E D e h q (B ∪ B') N t' h' q' :=
  ARRuns.proof_step hj hs hj' hd r

theorem ARRuns.move {D : Finset 𝔸} {e : Tree S.R (Y ⊕ X)} {t' : Tree S.R Y} {h w h' : W}
    {q q₀ q' : E.Q} {B N N' : Finset 𝔸} {acc : Bool} (hm : E.move q N acc q₀)
    (hj : Join h (E.frame q₀) w) (hd : Disjoint N D) (hdh : Disjoint N (supp h))
    (r : M.ARRuns c E (D ∪ N) e h q₀ B N' t' h' q') :
    M.ARRuns c E D e h q B (N ∪ N') t' h' q' :=
  ARRuns.proof_move hm hj hd hdh r

theorem ARRuns.ret_inr {D : Finset 𝔸} {t' : Tree S.R Y} {h h' : W} {q q' : E.Q}
    {B N : Finset 𝔸} {x' : X} (r : M.ARRuns c E D (c x') h q B N t' h' q') :
    M.ARRuns c E D (Tree.ret (Sum.inr x')) h q B N t' h' q' :=
  ARRuns.proof_ret_inr r

theorem ARRuns.silent {D : Finset 𝔸} {t' : Tree S.R Y} {h h' : W} {q q' : E.Q}
    {B N : Finset 𝔸} {x x' : X} (hs : Tree.Silent c x x')
    (r : M.ARRuns c E D (c x') h q B N t' h' q') : M.ARRuns c E D (c x) h q B N t' h' q' :=
  ARRuns.proof_silent hs r

/-! ### Rounds that do not end -/

theorem ALoopDiv.unfold {D : Finset 𝔸} {x : X} {h : W} {q : E.Q}
    (hl : M.ALoopDiv c E D x h q) : M.ARDiv c E D (c x) h q :=
  ALoopDiv.proof_unfold hl

theorem ARDiv.loop {D : Finset 𝔸} {x : X} {h : W} {q : E.Q}
    (hr : M.ARDiv c E D (c x) h q) : M.ALoopDiv c E D x h q :=
  ARDiv.proof_loop hr

theorem ALoopDiv.silent {D : Finset 𝔸} {x x' : X} {h : W} {q : E.Q}
    (hs : Tree.Silent c x x') (hl : M.ALoopDiv c E.still D x h q) :
    M.ALoopDiv c E.still D x' h q :=
  ALoopDiv.proof_silent hs hl

/-- Rounds that do not end, with the environment at one state, are a divergence of `c† x`
there. -/
theorem ALoopDiv.div (hc : FunSupports (↑sc : Set 𝔸) c) {D : Finset 𝔸} {x : X} {h : W}
    {q : E.Q} (hsc : sc ⊆ D) (hl : M.ALoopDiv c E.still D x h q) :
    M.ADiv E D (Tree.dagger c x) h q :=
  ALoopDiv.proof_div hc hsc hl

/-! ### Beside an environment with a flag -/

/-- A run beside `E` is a run beside `E.flag`, from any flag; a flag stays. -/
theorem ARuns.flag {Z : Type u} [Nominal 𝔸 Z] {D : Finset 𝔸} {t t' : Tree S.R Z} {h h' : W}
    {q q' : E.Q} {B N : Finset 𝔸} (r : M.ARuns E D t h q B N t' h' q') :
    ∀ b : Bool, ∃ b' : Bool, M.ARuns E.flag D t h ((q, b) : E.Q × Bool) B N t' h'
      ((q', b') : E.Q × Bool) ∧ (b = true → b' = true) :=
  ARuns.proof_flag r

/-- A run with a marked move in it is a run beside `E.flag` to a state with the flag. -/
theorem ARuns.flag_marked {Z : Type u} [Nominal 𝔸 Z] {D : Finset 𝔸} {t t₁ t' : Tree S.R Z}
    {h h₁ h' w : W} {q q₁ q₂ q' : E.Q} {B₁ N₁ N₀ B₂ N₂ : Finset 𝔸}
    (r₁ : M.ARuns E D t h q B₁ N₁ t₁ h₁ q₁) (hm : E.move q₁ N₀ true q₂)
    (hj : Join h₁ (E.frame q₂) w) (hd : Disjoint N₀ (D ∪ B₁ ∪ N₁)) (hdh : Disjoint N₀ (supp h₁))
    (r₂ : M.ARuns E (D ∪ B₁ ∪ N₁ ∪ N₀) t₁ h₁ q₂ B₂ N₂ t' h' q') :
    M.ARuns E.flag D t h ((q, false) : E.Q × Bool) (B₁ ∪ B₂) (N₁ ∪ (N₀ ∪ N₂)) t' h'
      ((q', true) : E.Q × Bool) :=
  ARuns.proof_flag_marked r₁ hm hj hd hdh r₂

/-- A run beside `E.flag` is a run beside `E`. -/
theorem ARuns.of_flag {Z : Type u} [Nominal 𝔸 Z] {D : Finset 𝔸} {t t' : Tree S.R Z} {h h' : W}
    {q q' : E.flag.Q} {B N : Finset 𝔸} (r : M.ARuns E.flag D t h q B N t' h' q') :
    M.ARuns E D t h (q : E.Q × Bool).1 B N t' h' (q' : E.Q × Bool).1 :=
  ARuns.proof_of_flag r

/-- A run beside `E.flag` to a state with the flag, from a state without: a run beside `E`
with a marked move in it. -/
theorem ARuns.marked {Z : Type u} [Nominal 𝔸 Z] {D : Finset 𝔸} {t t' : Tree S.R Z} {h h' : W}
    {q q' : E.flag.Q} {B N : Finset 𝔸} (r : M.ARuns E.flag D t h q B N t' h' q') :
    (q' : E.Q × Bool).2 = true → (q : E.Q × Bool).2 = true ∨
      ∃ s₁ s₂, (M.asys E).Reach (D, t, h, (q : E.Q × Bool).1) s₁ ∧
        (M.asys E).move s₁ true s₂ ∧
        (M.asys E).Reach s₂ (D ∪ B ∪ N, t', h', (q' : E.Q × Bool).1) :=
  ARuns.proof_marked r

/-- A round that exits to the next is a run of the loop to the head of the next round. -/
theorem AExits.dagger_next (hc : FunSupports (↑sc : Set 𝔸) c) {D : Finset 𝔸} {x x' : X}
    {h h' : W} {q q' : E.Q} {B N : Finset 𝔸} (hsc : sc ⊆ D)
    (e : M.AExits E D (c x) h q B N (Sum.inr x') h' q') :
    M.ARuns E D (Tree.dagger c x) h q B N (Tree.dagger c x') h' q' :=
  AExits.proof_dagger_next hc hsc e

/-- A run of rounds is a run of the loop. -/
theorem rsys_reach (hc : FunSupports (↑sc : Set 𝔸) c) {u u' : Finset 𝔸 × X × W × E.Q}
    (hr : (M.rsys c E).Reach u u') (hsc : sc ⊆ u.1) :
    sc ⊆ u'.1 ∧ (M.asys E).Reach (u.1, Tree.dagger c u.2.1, u.2.2.1, u.2.2.2)
      (u'.1, Tree.dagger c u'.2.1, u'.2.2.1, u'.2.2.2) :=
  proof_rsys_reach hc hr hsc

/-- An infinite run of rounds is an infinite run of the loop. -/
theorem rsys_inf (hc : FunSupports (↑sc : Set 𝔸) c) {u : Finset 𝔸 × X × W × E.Q}
    (hi : (M.rsys c E).Inf u) (hsc : sc ⊆ u.1) :
    M.AInfs E u.1 (Tree.dagger c u.2.1) u.2.2.1 u.2.2.2 :=
  proof_rsys_inf hc hi hsc

end Plain

section Named

variable {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q]

/-- A run of `res e` that exits is a run of rounds. -/
theorem AExits.rounds (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : FunSupports (↑sc : Set 𝔸) c) {D : Finset 𝔸} {t : Tree S.R Y} {h h' : W} {q q'' : E.Q}
    {B N : Finset 𝔸} {y : Y} (r : M.AExits E D t h q B N y h' q'') :
    ∀ e : Tree S.R (Y ⊕ X), t = res e → AKnown E D e h q → sc ⊆ D →
      M.ARExits c E D e h q B N y h' q'' :=
  AExits.proof_rounds hI hW hc r

/-- A run of `res e` to a configuration is a run of rounds. -/
theorem ARuns.rounds (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : FunSupports (↑sc : Set 𝔸) c) {D : Finset 𝔸} {t t' : Tree S.R Y} {h h' : W}
    {q q' : E.Q} {B N : Finset 𝔸} (r : M.ARuns E D t h q B N t' h' q') :
    ∀ e : Tree S.R (Y ⊕ X), t = res e → AKnown E D e h q → sc ⊆ D →
      M.ARRuns c E D e h q B N t' h' q' :=
  ARuns.proof_rounds hI hW hc r

/-- A divergence of `c† x` at a state is rounds that do not end. -/
theorem ADiv.rounds (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : FunSupports (↑sc : Set 𝔸) c) {D : Finset 𝔸} {x : X} {h : W} {q : E.Q}
    (hd : M.ADiv E D (Tree.dagger c x) h q) (hsc : sc ∪ supp x ⊆ D) (hh : supp h ⊆ D)
    (hN : E.Named D) (hq : Supports (↑D : Set 𝔸) q) : M.ALoopDiv c E.still D x h q :=
  ADiv.proof_rounds hI hW hc hd hsc hh hN hq

/-- An infinite run of `c† x` is an infinite run of rounds, or a run of rounds to a round with
an infinite run or that exits the loop to one. -/
theorem AInfs.rounds (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : FunSupports (↑sc : Set 𝔸) c) {D : Finset 𝔸} {x : X} {h : W} {q : E.Q}
    (hi : M.AInfs E D (Tree.dagger c x) h q) (hsc : sc ∪ supp x ⊆ D) (hh : supp h ⊆ D)
    (hN : E.Named D) (hq : Supports (↑D : Set 𝔸) q) :
    (M.rsys c E).Inf (D, x, h, q) ∨
      ∃ u₁, (M.rsys c E).Reach (D, x, h, q) u₁ ∧ M.ATerm c E u₁ :=
  AInfs.proof_rounds hI hW hc hi hsc hh hN hq

/-- Rounds that do not end are carried by a permutation that fixes the names of the
environment and of the body. -/
theorem ALoopDiv.smul (hE : M.Equivariant) (hc : FunSupports (↑sc : Set 𝔸) c) {G : Finset 𝔸}
    (hN : E.Named G) (hsc : sc ⊆ G) {π : FinPerm 𝔸} (hπ : ∀ a ∈ G, π a = a) {D : Finset 𝔸}
    {x : X} {h : W} {q : E.Q} (hl : M.ALoopDiv c E D x h q) :
    M.ALoopDiv c E (D.map π.toEmbedding) (π • x) (π • h) (π • q) :=
  ALoopDiv.proof_smul hE hc hN hsc hπ hl

end Named

/-! ## (A3) (c) -/

section Dagger

variable {s : Finset 𝔸} {J : X → W → Prop} {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q]

/-- An exit of a tree is an exit of a tree that agrees with it, with other names known: the
names the run makes are taken apart from them by a permutation, and the names that the result
forgets are taken anew. -/
theorem AExits.agree {Z : Type u} [Nominal 𝔸 Z] (hE : M.Equivariant) (hI : M.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) {s₀ : Finset 𝔸} {t t' : Tree S.R Z} {h : W}
    (hag : M.AgreeNom s₀ t t' h) (ht : Supports (↑s₀ : Set 𝔸) t)
    (ht' : Supports (↑s₀ : Set 𝔸) t') (hh : supp h ⊆ s₀) {G D D' : Finset 𝔸} {q : E.Q}
    (hsG : s₀ ⊆ G) (hN : E.Named G) (hq : Supports (↑G : Set 𝔸) q) (hf : E.Fits h q)
    (hG : G ⊆ D) (hG' : G ⊆ D') {B N : Finset 𝔸} {z : Z} {h₁ : W} {q₁ : E.Q}
    (e : M.AExits E D t h q B N z h₁ q₁) :
    ∃ (ρ : FinPerm 𝔸) (B' G₁ : Finset 𝔸), (∀ a ∈ G, ρ a = a) ∧
      M.AExits E D' t' h q B' (N.map ρ.toEmbedding) (ρ • z) (ρ • h₁) (ρ • q₁) ∧
      M.AExit s₀ t h (ρ • z) (ρ • h₁) ∧ G ⊆ G₁ ∧
      AKnown E G₁ (Tree.ret (ρ • z) : Tree S.R Z) (ρ • h₁) (ρ • q₁) ∧
      G₁ ⊆ (D ∪ B ∪ N).map ρ.toEmbedding ∧ G₁ ⊆ D' ∪ B' ∪ N.map ρ.toEmbedding :=
  AExits.proof_agree hE hI hW hag ht ht' hh hsG hN hq hf hG hG' e

/-- A round that exits to the next is carried by a permutation that fixes the names of the
environment and of the body. -/
theorem AExits.round_smul (hE : M.Equivariant) (hc : FunSupports (↑sc : Set 𝔸) c)
    {G : Finset 𝔸} (hN : E.Named G) (hsc : sc ⊆ G) {π : FinPerm 𝔸} (hπ : ∀ a ∈ G, π a = a)
    {D : Finset 𝔸} {x x' : X} {h h' : W} {q q' : E.Q} {b : Bool} {B N : Finset 𝔸}
    (e : M.AExits E.flag D (c x) h (E.withFlag q false) B N (Sum.inr x') h'
      (E.withFlag q' b)) :
    M.AExits E.flag (D.map π.toEmbedding) (c (π • x)) (π • h) (E.withFlag (π • q) false)
      (B.map π.toEmbedding) (N.map π.toEmbedding) (Sum.inr (π • x')) (π • h')
      (E.withFlag (π • q') b) :=
  AExits.proof_round_smul hE hc hN hsc hπ e

/-- A run of rounds of `c` that exits gives a run of `c'†` with the same outcome. -/
theorem ARExits.agree (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : FunSupports (↑s : Set 𝔸) c) (hc' : FunSupports (↑s : Set 𝔸) c')
    (hcc : ∀ x h, J x h → M.AgreeNom (s ∪ supp x ∪ supp h) (c x) (c' x) h)
    (hJ : ∀ x h x' h', J x h → M.AExit (s ∪ supp x ∪ supp h) (c x) h (Sum.inr x') h' → J x' h')
    {D : Finset 𝔸} {e : Tree S.R (Y ⊕ X)} {h h' : W} {q q'' : E.Q} {B N : Finset 𝔸} {y : Y}
    (r : M.ARExits c E D e h q B N y h' q'') :
    ∀ x, e = c x → J x h → s ∪ supp x ∪ supp h ⊆ D → E.Named D → Supports (↑D : Set 𝔸) q →
      E.Fits h q → M.AExitsTo E D (Tree.dagger c' x) h q N q'' (Res.mk B (y, h')) :=
  ARExits.proof_agree hE hI hW hc hc' hcc hJ r

/-- Rounds of `c` that do not end give rounds of `c'` that do not end. -/
theorem ALoopDiv.agree (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : FunSupports (↑s : Set 𝔸) c) (hc' : FunSupports (↑s : Set 𝔸) c')
    (hcc : ∀ x h, J x h → M.AgreeNom (s ∪ supp x ∪ supp h) (c x) (c' x) h)
    (hJ : ∀ x h x' h', J x h → M.AExit (s ∪ supp x ∪ supp h) (c x) h (Sum.inr x') h' → J x' h')
    {D : Finset 𝔸} {x : X} {h : W} {q : E.Q} (hl : M.ALoopDiv c E.still D x h q) (hx : J x h)
    (hsD : s ∪ supp x ∪ supp h ⊆ D) (hN : E.Named D) (hq : Supports (↑D : Set 𝔸) q)
    (hf : E.Fits h q) : M.ALoopDiv c' E.still D x h q :=
  ALoopDiv.proof_agree hE hI hW hc hc' hcc hJ hl hx hsD hN hq hf

/-- A divergence of `c† x` at a state is one of `c'† x`. -/
theorem ADiv.agree_dagger (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : FunSupports (↑s : Set 𝔸) c) (hc' : FunSupports (↑s : Set 𝔸) c')
    (hcc : ∀ x h, J x h → M.AgreeNom (s ∪ supp x ∪ supp h) (c x) (c' x) h)
    (hJ : ∀ x h x' h', J x h → M.AExit (s ∪ supp x ∪ supp h) (c x) h (Sum.inr x') h' → J x' h')
    {D : Finset 𝔸} {x : X} {h : W} {q : E.Q} (hd : M.ADiv E D (Tree.dagger c x) h q)
    (hx : J x h) (hsD : s ∪ supp x ∪ supp h ⊆ D) (hN : E.Named D)
    (hq : Supports (↑D : Set 𝔸) q) (hf : E.Fits h q) : M.ADiv E D (Tree.dagger c' x) h q :=
  ADiv.proof_agree_dagger hE hI hW hc hc' hcc hJ hd hx hsD hN hq hf

/-- What a run of rounds of `c` covers, `c'† x` covers. -/
theorem ARRuns.agree_covers (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : FunSupports (↑s : Set 𝔸) c) (hc' : FunSupports (↑s : Set 𝔸) c')
    (hcc : ∀ x h, J x h → M.AgreeNom (s ∪ supp x ∪ supp h) (c x) (c' x) h)
    (hJ : ∀ x h x' h', J x h → M.AExit (s ∪ supp x ∪ supp h) (c x) h (Sum.inr x') h' → J x' h')
    {D : Finset 𝔸} {e : Tree S.R (Y ⊕ X)} {t' : Tree S.R Y} {h h' : W} {q q' : E.Q}
    {B N : Finset 𝔸} (r : M.ARRuns c E D e h q B N t' h' q') :
    ∀ x, e = c x → J x h → s ∪ supp x ∪ supp h ⊆ D → E.Named D → Supports (↑D : Set 𝔸) q →
      E.Fits h q → M.ACovers E D (Tree.dagger c' x) h q q' :=
  ARRuns.proof_agree_covers hE hI hW hc hc' hcc hJ r

/-- A run of rounds of `c` to a configuration that diverges at a state gives a divergence of
`c'† x` there. -/
theorem ARRuns.agree_divAt (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : FunSupports (↑s : Set 𝔸) c) (hc' : FunSupports (↑s : Set 𝔸) c')
    (hcc : ∀ x h, J x h → M.AgreeNom (s ∪ supp x ∪ supp h) (c x) (c' x) h)
    (hJ : ∀ x h x' h', J x h → M.AExit (s ∪ supp x ∪ supp h) (c x) h (Sum.inr x') h' → J x' h')
    {D : Finset 𝔸} {e : Tree S.R (Y ⊕ X)} {t' : Tree S.R Y} {h h' : W} {q q' : E.Q}
    {B N : Finset 𝔸} (r : M.ARRuns c E D e h q B N t' h' q') :
    ∀ x, e = c x → J x h → s ∪ supp x ∪ supp h ⊆ D → E.Named D → Supports (↑D : Set 𝔸) q →
      E.Fits h q → M.ADiv E (D ∪ B ∪ N) t' h' q' →
      M.ADivAt E D (Tree.dagger c' x) h q q' :=
  ARRuns.proof_agree_divAt hE hI hW hc hc' hcc hJ r

variable (s) in
/-- One half of `AgreeNom.dagger`. -/
theorem AgreeNom.dagger_aux (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hc : FunSupports (↑s : Set 𝔸) c) (hc' : FunSupports (↑s : Set 𝔸) c')
    (hcc : ∀ x h, J x h → M.AgreeNom (s ∪ supp x ∪ supp h) (c x) (c' x) h)
    (hJ : ∀ x h x' h', J x h → M.AExit (s ∪ supp x ∪ supp h) (c x) h (Sum.inr x') h' → J x' h')
    {x : X} {h : W} (hx : J x h) {D : Finset 𝔸} {q : E.Q} (hsD : s ∪ supp x ∪ supp h ⊆ D)
    (hN : E.Named D) (hq : Supports (↑D : Set 𝔸) q) (hf : E.Fits h q) :
    (∀ (N : Finset 𝔸) (q'' : E.Q) (o : Res 𝔸 (Y × W)),
      M.AExitsTo E D (Tree.dagger c x) h q N q'' o →
        M.AExitsTo E D (Tree.dagger c' x) h q N q'' o) ∧
    (∀ q' : E.Q, M.ACovers E D (Tree.dagger c x) h q q' →
      M.ACovers E D (Tree.dagger c' x) h q q') ∧
    (∀ q' : E.Q, M.ADivAt E D (Tree.dagger c x) h q q' →
      M.ADivAt E D (Tree.dagger c' x) h q q') ∧
    (M.AInfs E D (Tree.dagger c x) h q → M.AInfs E D (Tree.dagger c' x) h q) :=
  AgreeNom.proof_dagger_aux s hE hI hW hc hc' hcc hJ hx hsD hN hq hf

end Dagger

/-- (A3) (c): `≈_∥` is a congruence for loops.  `J` is an invariant: the bodies agree at its
parts, with the names of the state of the loop and of the part known, and a round from a
part of `J` ends in a part of `J`. -/
theorem AgreeNom.dagger (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {s : Finset 𝔸} {J : X → W → Prop} (hc : FunSupports (↑s : Set 𝔸) c)
    (hc' : FunSupports (↑s : Set 𝔸) c')
    (hcc : ∀ x h, J x h → M.AgreeNom (s ∪ supp x ∪ supp h) (c x) (c' x) h)
    (hJ : ∀ x h x' h', J x h → M.AExit (s ∪ supp x ∪ supp h) (c x) h (Sum.inr x') h' → J x' h')
    {x : X} {h : W} (hx : J x h) :
    M.AgreeNom (s ∪ supp x ∪ supp h) (Tree.dagger c x) (Tree.dagger c' x) h :=
  AgreeNom.proof_dagger hE hI hW hc hc' hcc hJ hx

end Machine

end SSA
