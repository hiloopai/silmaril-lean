module

public import Silmaril.SSA.Krishnaswami.Par.AlongNom.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Par.AlongNom

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/AlongNom.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

namespace AKnown

variable {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X] {E : Env 𝔸 W}
  [MulAction (FinPerm 𝔸) E.Q] {G G' : Finset 𝔸} {c c' : Tree S.R X} {h h' w w' : W} {q q' : E.Q}
  {B N : Finset 𝔸}

/-- A step of the thread keeps the names known, with those it makes. -/
theorem step (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) (k : AKnown E G c h q)
    (hj : Join h (E.frame q) w) (hs : M.Step c w B c' w') (hj' : Join h' (E.frame q) w') :
    AKnown E (G ∪ B) c' h' q :=
  proof_step hI hW k hj hs hj'

/-- A move of the environment keeps the names known, with those it makes. -/
theorem move {acc : Bool} (k : AKnown E G c h q) (hm : E.move q N acc q') :
    AKnown E (G ∪ N) c h q' :=
  proof_move k hm

theorem supp_ret {x : X} (k : AKnown E G (Tree.ret x : Tree S.R X) h q) : supp x ⊆ G :=
  proof_supp_ret k

end AKnown

/-- A representative with no name private is the only one. -/
theorem _root_.SSA.Nom.Res.mk_empty_eq {α : Type*} [Nominal 𝔸 α] {B : Finset 𝔸} {x x' : α}
    (h : Res.mk ∅ x = Res.mk B x') : x' = x :=
  _root_.SSA.Nom.Res.proof_mk_empty_eq h

omit [Infinite 𝔸] in
theorem Env.triv_named (G : Finset 𝔸) : (Env.triv 𝔸 W).Named G :=
  Env.proof_triv_named G

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem Env.triv_supports (s : Set 𝔸) (q : (Env.triv 𝔸 W).Q) : Supports s q :=
  Env.proof_triv_supports s q

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- The frame of the environment that does nothing fits every part. -/
theorem Env.triv_fits (h : W) (q : (Env.triv 𝔸 W).Q) : (Env.triv 𝔸 W).Fits h q :=
  Env.proof_triv_fits h q

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- The conjugate of a permutation that fixes a set fixes its image. -/
theorem _root_.SSA.Nom.FinPerm.conj_fixes {π σ : FinPerm 𝔸} {s : Finset 𝔸}
    (hσ : ∀ a ∈ s, σ a = a) : ∀ a ∈ s.map π.toEmbedding, (π * σ * π⁻¹) a = a :=
  _root_.SSA.Nom.FinPerm.proof_conj_fixes hσ

namespace Env

variable {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {π : FinPerm 𝔸}

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- A support of a state of `E.twist π` is the inverse image of a support of the state of `E`. -/
theorem supports_twist {s : Finset 𝔸} {q : E.Q} :
    @Supports 𝔸 (E.twist π).Q _ (↑s : Set 𝔸) q ↔
      Supports (↑(s.map π.toEmbedding) : Set 𝔸) q :=
  proof_supports_twist

omit [Infinite 𝔸] in
/-- `E.twist π` is an environment with names: those of `E`, carried back by `π`. -/
theorem Named.twist {D : Finset 𝔸} (hN : E.Named D) (π : FinPerm 𝔸) :
    (E.twist π).Named (D.map π⁻¹.toEmbedding) :=
  Named.proof_twist hN π

omit [Infinite 𝔸] in
/-- An environment with names, standing still, is an environment with names. -/
theorem Named.still {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} (hN : E.Named G) :
    E.still.Named G where
  frame := hN.frame
  move := fun _ _ _ _ _ _ h => h.elim
  made := fun _ _ _ _ _ _ _ h => h.elim

end Env

/-- The names of a configuration are known beside the environment that stands still. -/
theorem AKnown.still {X : Type u} [Nominal 𝔸 X] {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q]
    {G : Finset 𝔸} {c : Tree S.R X} {h : W} {q : E.Q} (k : AKnown E G c h q) :
    AKnown E.still G c h q :=
  ⟨k.env.still, k.tree, k.part, k.state⟩

namespace Machine

variable {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

section Plain

variable {E : Env 𝔸 W}

/-- A run that exits does not depend on the names known, but for their being apart from the
names it makes. -/
theorem AExits.change {D : Finset 𝔸} {c : Tree S.R X} {h h' : W} {q q'' : E.Q}
    {B N : Finset 𝔸} {x : X} (e : M.AExits E D c h q B N x h' q'') :
    ∀ {D' : Finset 𝔸}, Disjoint (B ∪ N) D' → M.AExits E D' c h q B N x h' q'' :=
  @AExits.proof_change 𝔸 _ _ S W _ _ _ M X _ E D c h h' q q'' B N x e

theorem ARuns.names_disjoint {D : Finset 𝔸} {c c' : Tree S.R X} {h h' : W} {q q' : E.Q}
    {B N : Finset 𝔸} (r : M.ARuns E D c h q B N c' h' q') : Disjoint N D :=
  ARuns.proof_names_disjoint r

theorem ARuns.disjoint {D : Finset 𝔸} {c c' : Tree S.R X} {h h' : W} {q q' : E.Q}
    {B N : Finset 𝔸} (r : M.ARuns E D c h q B N c' h' q') : Disjoint B (D ∪ N) :=
  ARuns.proof_disjoint r

/-- A run to a configuration does not depend on the names known, but for their being apart from
the names it makes. -/
theorem ARuns.change {D : Finset 𝔸} {c c' : Tree S.R X} {h h' : W} {q q' : E.Q}
    {B N : Finset 𝔸} (r : M.ARuns E D c h q B N c' h' q') :
    ∀ {D' : Finset 𝔸}, Disjoint (B ∪ N) D' → M.ARuns E D' c h q B N c' h' q' :=
  @ARuns.proof_change 𝔸 _ _ S W _ _ _ M X _ E D c c' h h' q q' B N r

/-- Fewer names known: the same runs. -/
theorem ARuns.anti {D D' : Finset 𝔸} {c c' : Tree S.R X} {h h' : W} {q q' : E.Q}
    {B N : Finset 𝔸} (r : M.ARuns E D c h q B N c' h' q') (hD : D' ⊆ D) :
    M.ARuns E D' c h q B N c' h' q' :=
  ARuns.proof_anti r hD

/-- Fewer names known: a tree that diverges at a state still does. -/
theorem ADiv.anti {D D' : Finset 𝔸} {c : Tree S.R X} {h : W} {q : E.Q}
    (hd : M.ADiv E D c h q) (hD : D' ⊆ D) : M.ADiv E D' c h q :=
  ADiv.proof_anti hd hD

/-- Fewer names known: the same states are covered. -/
theorem ACovers.anti {D D' : Finset 𝔸} {c : Tree S.R X} {h : W} {q q' : E.Q}
    (hc : M.ACovers E D c h q q') (hD : D' ⊆ D) : M.ACovers E D' c h q q' :=
  ACovers.proof_anti hc hD

/-- Fewer names known: the same divergences. -/
theorem ADivAt.anti {D D' : Finset 𝔸} {c : Tree S.R X} {h : W} {q q' : E.Q}
    (hd : M.ADivAt E D c h q q') (hD : D' ⊆ D) : M.ADivAt E D' c h q q' :=
  ADivAt.proof_anti hd hD

/-- A run of `ret z` is moves of the environment. -/
theorem AExits.of_ret {D : Finset 𝔸} {h h' : W} {q q'' : E.Q} {B N : Finset 𝔸} {z z' : X}
    (r : M.AExits E D (Tree.ret z : Tree S.R X) h q B N z' h' q'') :
    B = ∅ ∧ z' = z ∧ h' = h :=
  AExits.proof_of_ret r

/-- `⊥` has no run that exits. -/
theorem AExits.not_bot {D : Finset 𝔸} {h h' : W} {q q'' : E.Q} {B N : Finset 𝔸} {x : X} :
    ¬ M.AExits E D (⊥ : Tree S.R X) h q B N x h' q'' :=
  AExits.proof_not_bot

/-- Fewer names known: the same outcomes. -/
theorem AExitsTo.anti {D D' : Finset 𝔸} {c : Tree S.R X} {h : W} {q q'' : E.Q} {N : Finset 𝔸}
    {o : Res 𝔸 (X × W)} (ho : M.AExitsTo E D c h q N q'' o) (hD : D' ⊆ D) :
    M.AExitsTo E D' c h q N q'' o :=
  AExitsTo.proof_anti ho hD

/-! ## Carrying a run to another environment -/

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- A frame that fits is carried to one that fits. -/
theorem _root_.SSA.Env.Fits.transport {E₁ E₂ : Env 𝔸 W} (φ : E₁.Q → E₂.Q) (ρ : FinPerm 𝔸)
    (hf : ∀ q, E₂.frame (φ q) = ρ • E₁.frame q) {h : W} {q : E₁.Q} (h₁ : E₁.Fits h q) :
    E₂.Fits (ρ • h) (φ q) :=
  _root_.SSA.Env.Fits.proof_transport φ ρ hf h₁

/-- A run that exits is carried by a permutation to a run beside another environment, if the
frames and the moves of the first are carried to those of the second. -/
theorem AExits.transport (hE : M.Equivariant) {E₁ E₂ : Env 𝔸 W} (φ : E₁.Q → E₂.Q)
    (ρ : FinPerm 𝔸) (hf : ∀ q, E₂.frame (φ q) = ρ • E₁.frame q)
    (hm : ∀ q N acc q', E₁.move q N acc q' → E₂.move (φ q) (N.map ρ.toEmbedding) acc (φ q'))
    {D : Finset 𝔸} {c : Tree S.R X} {h h' : W} {q q'' : E₁.Q} {B N : Finset 𝔸} {x : X}
    (e : M.AExits E₁ D c h q B N x h' q'') :
    M.AExits E₂ (D.map ρ.toEmbedding) (ρ • c) (ρ • h) (φ q) (B.map ρ.toEmbedding)
      (N.map ρ.toEmbedding) (ρ • x) (ρ • h') (φ q'') :=
  AExits.proof_transport hE φ ρ hf hm e

/-- The outcomes are carried with the runs. -/
theorem AExitsTo.transport (hE : M.Equivariant) {E₁ E₂ : Env 𝔸 W} (φ : E₁.Q → E₂.Q)
    (ρ : FinPerm 𝔸) (hf : ∀ q, E₂.frame (φ q) = ρ • E₁.frame q)
    (hm : ∀ q N acc q', E₁.move q N acc q' → E₂.move (φ q) (N.map ρ.toEmbedding) acc (φ q'))
    {D : Finset 𝔸} {c : Tree S.R X} {h : W} {q q'' : E₁.Q} {N : Finset 𝔸} {o : Res 𝔸 (X × W)}
    (ho : M.AExitsTo E₁ D c h q N q'' o) :
    M.AExitsTo E₂ (D.map ρ.toEmbedding) (ρ • c) (ρ • h) (φ q) (N.map ρ.toEmbedding) (φ q'')
      (ρ • o) :=
  AExitsTo.proof_transport hE φ ρ hf hm ho

/-- A run to a configuration is carried in the same way. -/
theorem ARuns.transport (hE : M.Equivariant) {E₁ E₂ : Env 𝔸 W} (φ : E₁.Q → E₂.Q)
    (ρ : FinPerm 𝔸) (hf : ∀ q, E₂.frame (φ q) = ρ • E₁.frame q)
    (hm : ∀ q N acc q', E₁.move q N acc q' → E₂.move (φ q) (N.map ρ.toEmbedding) acc (φ q'))
    {D : Finset 𝔸} {c c' : Tree S.R X} {h h' : W} {q q' : E₁.Q} {B N : Finset 𝔸}
    (r : M.ARuns E₁ D c h q B N c' h' q') :
    M.ARuns E₂ (D.map ρ.toEmbedding) (ρ • c) (ρ • h) (φ q) (B.map ρ.toEmbedding)
      (N.map ρ.toEmbedding) (ρ • c') (ρ • h') (φ q') :=
  ARuns.proof_transport hE φ ρ hf hm r

/-- A tree that diverges at a state is carried in the same way.  The moves are not looked at. -/
theorem ADiv.transport (hE : M.Equivariant) {E₁ E₂ : Env 𝔸 W} (φ : E₁.Q → E₂.Q)
    (ρ : FinPerm 𝔸) (hf : ∀ q, E₂.frame (φ q) = ρ • E₁.frame q)
    {D : Finset 𝔸} {c : Tree S.R X} {h : W} {q : E₁.Q}
    (hd : M.ADiv E₁ D c h q) : M.ADiv E₂ (D.map ρ.toEmbedding) (ρ • c) (ρ • h) (φ q) :=
  ADiv.proof_transport hE φ ρ hf hd

/-- The system of a tree beside `E₁` is carried to the system beside `E₂`. -/
theorem asys_transport (hE : M.Equivariant) {E₁ E₂ : Env 𝔸 W} (φ : E₁.Q → E₂.Q)
    (ρ : FinPerm 𝔸) (hf : ∀ q, E₂.frame (φ q) = ρ • E₁.frame q)
    (hm : ∀ q N acc q', E₁.move q N acc q' → E₂.move (φ q) (N.map ρ.toEmbedding) acc (φ q')) :
    Sys.Sim (M.asys (X := X) E₁) (M.asys E₂)
      (fun s s' => s' = (s.1.map ρ.toEmbedding, ρ • s.2.1, ρ • s.2.2.1, φ s.2.2.2)) :=
  proof_asys_transport hE φ ρ hf hm

/-- What is covered is carried in the same way. -/
theorem ACovers.transport (hE : M.Equivariant) {E₁ E₂ : Env 𝔸 W} (φ : E₁.Q → E₂.Q)
    (ρ : FinPerm 𝔸) (hf : ∀ q, E₂.frame (φ q) = ρ • E₁.frame q)
    (hm : ∀ q N acc q', E₁.move q N acc q' → E₂.move (φ q) (N.map ρ.toEmbedding) acc (φ q'))
    {D : Finset 𝔸} {c : Tree S.R X} {h : W} {q q' : E₁.Q} (hc : M.ACovers E₁ D c h q q') :
    M.ACovers E₂ (D.map ρ.toEmbedding) (ρ • c) (ρ • h) (φ q) (φ q') :=
  ACovers.proof_transport hE φ ρ hf hm hc

/-- A divergence at a state is carried in the same way. -/
theorem ADivAt.transport (hE : M.Equivariant) {E₁ E₂ : Env 𝔸 W} (φ : E₁.Q → E₂.Q)
    (ρ : FinPerm 𝔸) (hf : ∀ q, E₂.frame (φ q) = ρ • E₁.frame q)
    (hm : ∀ q N acc q', E₁.move q N acc q' → E₂.move (φ q) (N.map ρ.toEmbedding) acc (φ q'))
    {D : Finset 𝔸} {c : Tree S.R X} {h : W} {q q' : E₁.Q} (hd : M.ADivAt E₁ D c h q q') :
    M.ADivAt E₂ (D.map ρ.toEmbedding) (ρ • c) (ρ • h) (φ q) (φ q') :=
  ADivAt.proof_transport hE φ ρ hf hm hd

/-- An infinite run is carried in the same way. -/
theorem AInfs.transport (hE : M.Equivariant) {E₁ E₂ : Env 𝔸 W} (φ : E₁.Q → E₂.Q)
    (ρ : FinPerm 𝔸) (hf : ∀ q, E₂.frame (φ q) = ρ • E₁.frame q)
    (hm : ∀ q N acc q', E₁.move q N acc q' → E₂.move (φ q) (N.map ρ.toEmbedding) acc (φ q'))
    {D : Finset 𝔸} {c : Tree S.R X} {h : W} {q : E₁.Q} (hi : M.AInfs E₁ D c h q) :
    M.AInfs E₂ (D.map ρ.toEmbedding) (ρ • c) (ρ • h) (φ q) :=
  AInfs.proof_transport hE φ ρ hf hm hi

/-! ## The environment that does nothing -/

/-- A run beside the environment that does nothing is a run in one frame. -/
theorem AExits.exits_triv {D : Finset 𝔸} {c : Tree S.R X} {h h' : W} {q q'' : (Env.triv 𝔸 W).Q}
    {B N : Finset 𝔸} {x : X} (e : M.AExits (Env.triv 𝔸 W) D c h q B N x h' q'') :
    M.Exits c h B x h' ∧ N = ∅ :=
  AExits.proof_exits_triv e

/-- A run in one frame whose names avoid those known is a run beside the environment that does
nothing. -/
theorem ExitsAv.along_triv {D : Finset 𝔸} {c : Tree S.R X} {w w' : W} {B : Finset 𝔸} {x : X}
    (e : M.ExitsAv D c w B x w') :
    M.AExits (Env.triv 𝔸 W) D c w PUnit.unit B ∅ x w' PUnit.unit :=
  ExitsAv.proof_along_triv e

/-! ## Beside an environment that stands still -/

/-- A run beside an environment that stands still is a run beside the environment. -/
theorem ARuns.of_still {D : Finset 𝔸} {c c' : Tree S.R X} {h h' : W} {q q' : E.still.Q}
    {B N : Finset 𝔸} (r : M.ARuns E.still D c h q B N c' h' q') :
    M.ARuns E D c h q B N c' h' q' :=
  ARuns.proof_of_still r

/-- A run beside an environment that stands still, to an exit, is a run beside the
environment. -/
theorem AExits.of_still {D : Finset 𝔸} {c : Tree S.R X} {h h' : W} {q q' : E.still.Q}
    {B N : Finset 𝔸} {x : X} (e : M.AExits E.still D c h q B N x h' q') :
    M.AExits E D c h q B N x h' q' :=
  e.runs.of_still.exits rfl

/-- Beside an environment that stands still, the state of the environment is the same after
a run. -/
theorem ARuns.still_state {D : Finset 𝔸} {c c' : Tree S.R X} {h h' : W} {q q' : E.still.Q}
    {B N : Finset 𝔸} (r : M.ARuns E.still D c h q B N c' h' q') : q' = q ∧ N = ∅ :=
  ARuns.proof_still_state r

/-- To diverge at a state is to diverge beside the environment that stands still. -/
theorem aDiv_still_iff {D : Finset 𝔸} {c : Tree S.R X} {h : W} {q : E.Q} :
    M.ADiv E.still D c h q ↔ M.ADiv E D c h q :=
  Iff.rfl

/-- A run beside an environment that stands still, to a configuration that diverges, is a
divergence. -/
theorem ARuns.div {D : Finset 𝔸} {c c₁ : Tree S.R X} {h h₁ : W} {q q₁ : E.still.Q}
    {B₁ N₁ : Finset 𝔸} (r₁ : M.ARuns E.still D c h q B₁ N₁ c₁ h₁ q₁) :
    M.ADiv E (D ∪ B₁ ∪ N₁) c₁ h₁ q₁ → M.ADiv E D c h q :=
  ARuns.proof_div r₁

/-- To diverge at a state beside an environment that stands still is to diverge. -/
theorem ADivAt.of_still {D : Finset 𝔸} {c : Tree S.R X} {h : W} {q q' : E.still.Q}
    (hd : M.ADivAt E.still D c h q q') : M.ADiv E D c h q ∧ q' = q := by
  obtain ⟨B, N, c₁, h₁, r, hd'⟩ := aDivAt_iff.1 hd
  obtain ⟨rfl, -⟩ := r.still_state
  exact ⟨r.div hd', rfl⟩

end Plain

section Runs

variable {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q]

/-! ## The names of a run -/

/-- At an exit the names are those known at the start and those the run made. -/
theorem AExits.known (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) {D : Finset 𝔸}
    {c : Tree S.R X} {h h' : W} {q q'' : E.Q} {B N : Finset 𝔸} {x : X}
    (e : M.AExits E D c h q B N x h' q'') :
    ∀ {G : Finset 𝔸}, AKnown E G c h q → AKnown E (G ∪ B ∪ N) (Tree.ret x : Tree S.R X) h' q'' :=
  @AExits.proof_known 𝔸 _ _ S W _ _ _ M X _ E _ hI hW D c h h' q q'' B N x e

/-- After a run the names are those known at the start and those the run made. -/
theorem ARuns.known (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) {D : Finset 𝔸}
    {c c' : Tree S.R X} {h h' : W} {q q' : E.Q} {B N : Finset 𝔸}
    (r : M.ARuns E D c h q B N c' h' q') :
    ∀ {G : Finset 𝔸}, AKnown E G c h q → AKnown E (G ∪ B ∪ N) c' h' q' :=
  @ARuns.proof_known 𝔸 _ _ S W _ _ _ M X _ E _ hI hW D c c' h h' q q' B N r

/-- The state of the environment at an exit has the names of its first state and those its
moves made. -/
theorem AExits.state_supports {D : Finset 𝔸} {c : Tree S.R X} {h h' : W} {q q'' : E.Q}
    {B N : Finset 𝔸} {x : X} (e : M.AExits E D c h q B N x h' q'') :
    ∀ {G : Finset 𝔸}, E.Named G → Supports (↑G : Set 𝔸) q →
      Supports (↑(G ∪ N) : Set 𝔸) q'' :=
  @AExits.proof_state_supports 𝔸 _ _ S W _ _ _ M X _ E _ D c h h' q q'' B N x e

/-! ## Renaming a run -/

/-- A run that exits is carried by a permutation that fixes the names of the environment. -/
theorem AExits.smul (hE : M.Equivariant) {G : Finset 𝔸} (hN : E.Named G) {π : FinPerm 𝔸}
    (hπ : ∀ a ∈ G, π a = a) {D : Finset 𝔸} {c : Tree S.R X} {h h' : W} {q q'' : E.Q}
    {B N : Finset 𝔸} {x : X} (e : M.AExits E D c h q B N x h' q'') :
    M.AExits E (D.map π.toEmbedding) (π • c) (π • h) (π • q) (B.map π.toEmbedding)
      (N.map π.toEmbedding) (π • x) (π • h') (π • q'') :=
  AExits.proof_smul hE hN hπ e

/-- The outcomes are carried with the runs. -/
theorem AExitsTo.smul (hE : M.Equivariant) {G : Finset 𝔸} (hN : E.Named G) {π : FinPerm 𝔸}
    (hπ : ∀ a ∈ G, π a = a) {D : Finset 𝔸} {c : Tree S.R X} {h : W} {q q'' : E.Q}
    {N : Finset 𝔸} {o : Res 𝔸 (X × W)} (ho : M.AExitsTo E D c h q N q'' o) :
    M.AExitsTo E (D.map π.toEmbedding) (π • c) (π • h) (π • q) (N.map π.toEmbedding) (π • q'')
      (π • o) :=
  AExitsTo.proof_smul hE hN hπ ho

/-- The names a run makes can be taken apart from any finite set, by a permutation that
fixes the names of its first configuration. -/
theorem AExits.rename (hE : M.Equivariant) {G D : Finset 𝔸} {c : Tree S.R X} {h h' : W}
    {q q'' : E.Q} {B N : Finset 𝔸} {x : X} (k : AKnown E G c h q) (hG : G ⊆ D)
    (e : M.AExits E D c h q B N x h' q'') (D' : Finset 𝔸) :
    ∃ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) ∧
      M.AExits E D' c h q (B.map π.toEmbedding) (N.map π.toEmbedding) (π • x) (π • h')
        (π • q'') :=
  AExits.proof_rename hE k hG e D'

/-- A run to a configuration is carried by a permutation that fixes the names of the
environment. -/
theorem ARuns.smul (hE : M.Equivariant) {G : Finset 𝔸} (hN : E.Named G) {π : FinPerm 𝔸}
    (hπ : ∀ a ∈ G, π a = a) {D : Finset 𝔸} {c c' : Tree S.R X} {h h' : W} {q q' : E.Q}
    {B N : Finset 𝔸} (r : M.ARuns E D c h q B N c' h' q') :
    M.ARuns E (D.map π.toEmbedding) (π • c) (π • h) (π • q) (B.map π.toEmbedding)
      (N.map π.toEmbedding) (π • c') (π • h') (π • q') :=
  ARuns.proof_smul hE hN hπ r

/-- A run to a configuration, carried by a permutation that fixes the names of its first
configuration and takes the names it makes apart from `D'`. -/
theorem ARuns.rename_of (hE : M.Equivariant) {G D D' : Finset 𝔸} {c c' : Tree S.R X}
    {h h' : W} {q q' : E.Q} {B N : Finset 𝔸} (k : AKnown E G c h q) {π : FinPerm 𝔸}
    (hπG : ∀ a ∈ G, π a = a) (hπD : Disjoint ((B ∪ N).map π.toEmbedding) D')
    (r : M.ARuns E D c h q B N c' h' q') :
    M.ARuns E D' c h q (B.map π.toEmbedding) (N.map π.toEmbedding) (π • c') (π • h')
      (π • q') :=
  ARuns.proof_rename_of hE k hπG hπD r

/-- The names a run to a configuration makes can be taken apart from any finite set, by a
permutation that fixes the names of its first configuration. -/
theorem ARuns.rename (hE : M.Equivariant) {G D : Finset 𝔸} {c c' : Tree S.R X} {h h' : W}
    {q q' : E.Q} {B N : Finset 𝔸} (k : AKnown E G c h q) (hG : G ⊆ D)
    (r : M.ARuns E D c h q B N c' h' q') (D' : Finset 𝔸) :
    ∃ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) ∧
      M.ARuns E D' c h q (B.map π.toEmbedding) (N.map π.toEmbedding) (π • c') (π • h')
        (π • q') :=
  ARuns.proof_rename hE k hG r D'

/-! ## What a tree shows, carried by a permutation -/

/-- A tree that diverges at a state is carried by a permutation that fixes the names of the
environment. -/
theorem ADiv.smul (hE : M.Equivariant) {G : Finset 𝔸} (hN : E.Named G) {π : FinPerm 𝔸}
    (hπ : ∀ a ∈ G, π a = a) {D : Finset 𝔸} {c : Tree S.R X} {h : W} {q : E.Q}
    (hd : M.ADiv E D c h q) : M.ADiv E (D.map π.toEmbedding) (π • c) (π • h) (π • q) :=
  ADiv.proof_smul hE hN hπ hd

theorem ACovers.smul (hE : M.Equivariant) {G : Finset 𝔸} (hN : E.Named G) {π : FinPerm 𝔸}
    (hπ : ∀ a ∈ G, π a = a) {D : Finset 𝔸} {c : Tree S.R X} {h : W} {q q' : E.Q}
    (hc : M.ACovers E D c h q q') :
    M.ACovers E (D.map π.toEmbedding) (π • c) (π • h) (π • q) (π • q') :=
  ACovers.proof_smul hE hN hπ hc

theorem ADivAt.smul (hE : M.Equivariant) {G : Finset 𝔸} (hN : E.Named G) {π : FinPerm 𝔸}
    (hπ : ∀ a ∈ G, π a = a) {D : Finset 𝔸} {c : Tree S.R X} {h : W} {q q' : E.Q}
    (hd : M.ADivAt E D c h q q') :
    M.ADivAt E (D.map π.toEmbedding) (π • c) (π • h) (π • q) (π • q') :=
  ADivAt.proof_smul hE hN hπ hd

theorem AInfs.smul (hE : M.Equivariant) {G : Finset 𝔸} (hN : E.Named G) {π : FinPerm 𝔸}
    (hπ : ∀ a ∈ G, π a = a) {D : Finset 𝔸} {c : Tree S.R X} {h : W} {q : E.Q}
    (hi : M.AInfs E D c h q) : M.AInfs E (D.map π.toEmbedding) (π • c) (π • h) (π • q) :=
  AInfs.proof_smul hE hN hπ hi

/-! ## The names known -/

/-- A divergence at a state does not depend on the names known that are not names of the
configuration: the names of each step are taken anew. -/
theorem ADiv.change (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {G D D' : Finset 𝔸} {c : Tree S.R X} {h : W} {q : E.Q} (k : AKnown E G c h q) (hG : G ⊆ D)
    (hG' : G ⊆ D') (hd : M.ADiv E D c h q) : M.ADiv E D' c h q :=
  ADiv.proof_change hE hI hW k hG hG' hd

/-- An infinite run does not depend on the names known that are not names of its first
configuration: the names of each part of it are taken anew. -/
theorem AInfs.change (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {G D D' : Finset 𝔸} {c : Tree S.R X} {h : W} {q : E.Q} (k : AKnown E G c h q) (hG : G ⊆ D)
    (hG' : G ⊆ D') (hi : M.AInfs E D c h q) : M.AInfs E D' c h q :=
  AInfs.proof_change hE hI hW k hG hG' hi

/-- What is covered from more names known, at a state carried by a permutation that fixes the
names known, is covered. -/
theorem ACovers.back (hE : M.Equivariant) {D D₁ : Finset 𝔸} (hN : E.Named D) {π : FinPerm 𝔸}
    (hπ : ∀ a ∈ D, π a = a) (hD : D ⊆ D₁) {c : Tree S.R X} (hc : Supports (↑D : Set 𝔸) c)
    {h : W} (hh : supp h ⊆ D) {q q' : E.Q} (hq : Supports (↑D : Set 𝔸) q)
    (h1 : M.ACovers E D₁ c h q (π • q')) : M.ACovers E D c h q q' :=
  ACovers.proof_back hE hN hπ hD hc hh hq h1

/-- A divergence from more names known, at a state carried by a permutation that fixes the
names known, is a divergence. -/
theorem ADivAt.back (hE : M.Equivariant) {D D₁ : Finset 𝔸} (hN : E.Named D) {π : FinPerm 𝔸}
    (hπ : ∀ a ∈ D, π a = a) (hD : D ⊆ D₁) {c : Tree S.R X} (hc : Supports (↑D : Set 𝔸) c)
    {h : W} (hh : supp h ⊆ D) {q q' : E.Q} (hq : Supports (↑D : Set 𝔸) q)
    (h1 : M.ADivAt E D₁ c h q (π • q')) : M.ADivAt E D c h q q' :=
  ADivAt.proof_back hE hN hπ hD hc hh hq h1

/-- A run to a configuration that diverges there, with other names known: the names of the run
are taken apart from them. -/
theorem ARuns.divAt_change (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {G D D' : Finset 𝔸} {c c₁ : Tree S.R X} {h h₁ : W} {q q₁ : E.Q} {B N : Finset 𝔸}
    (k : AKnown E G c h q) (hG : G ⊆ D) (hG' : G ⊆ D')
    (r : M.ARuns E D c h q B N c₁ h₁ q₁) (hd : M.ADiv E (D ∪ B ∪ N) c₁ h₁ q₁) :
    ∃ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) ∧ M.ADivAt E D' c h q (π • q₁) :=
  ARuns.proof_divAt_change hE hI hW k hG hG' r hd

/-! ## The representatives of an outcome -/

/-- An outcome of a run beside `E` has a run to each of its representatives: to the same
result and the same part.  The names that the run makes and the result forgets can be taken
apart from any finite set `F`. -/
theorem AExitsTo.exact (hE : M.Equivariant) {D : Finset 𝔸} {c : Tree S.R X} {h h' : W}
    {q q'' : E.Q} {B N : Finset 𝔸} {x : X} (k : AKnown E D c h q) (hB : Disjoint B (D ∪ N))
    (F : Finset 𝔸) (ho : M.AExitsTo E D c h q N q'' (Res.mk B (x, h'))) :
    ∃ B', M.AExits E D c h q B' N x h' q'' ∧ (∀ a ∈ supp (𝔸 := 𝔸) (x, h'), (a ∈ B' ↔ a ∈ B)) ∧
      Disjoint (B' \ supp (𝔸 := 𝔸) (x, h')) F :=
  AExitsTo.proof_exact hE k hB F ho

end Runs

variable (M)

variable {M}

theorem AgreeNom.refl (s : Finset 𝔸) (c : Tree S.R X) (h : W) : M.AgreeNom s c c h :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl, fun _ _ _ _ _ _ _ _ _ => Iff.rfl,
    fun _ _ _ _ _ _ _ _ _ => Iff.rfl, fun _ _ _ _ _ _ _ _ => Iff.rfl⟩

theorem AgreeNom.symm {s : Finset 𝔸} {c c' : Tree S.R X} {h : W} (hag : M.AgreeNom s c c' h) :
    M.AgreeNom s c' c h :=
  AgreeNom.proof_symm hag

theorem AgreeNom.trans {s : Finset 𝔸} {c c' c'' : Tree S.R X} {h : W}
    (h₁ : M.AgreeNom s c c' h) (h₂ : M.AgreeNom s c' c'' h) : M.AgreeNom s c c'' h :=
  AgreeNom.proof_trans h₁ h₂

/-- More names known: fewer sets to check. -/
theorem AgreeNom.mono {s s' : Finset 𝔸} {c c' : Tree S.R X} {h : W} (hag : M.AgreeNom s c c' h)
    (hs : s ⊆ s') : M.AgreeNom s' c c' h :=
  AgreeNom.proof_mono hag hs

theorem AgreeAlong.refl (c : Tree S.R X) (h : W) : M.AgreeAlong c c h :=
  ⟨fun _ _ _ _ _ _ _ => Iff.rfl, fun _ _ _ _ _ => Iff.rfl, fun _ _ _ _ _ => Iff.rfl,
    fun _ _ _ _ => Iff.rfl⟩

theorem AgreeAlong.trans {c c' c'' : Tree S.R X} {h : W} (h₁ : M.AgreeAlong c c' h)
    (h₂ : M.AgreeAlong c' c'' h) : M.AgreeAlong c c'' h :=
  AgreeAlong.proof_trans h₁ h₂

/-- Agreement beside every environment is agreement beside those with names. -/
theorem AgreeAlong.agreeNom {c c' : Tree S.R X} {h : W} (hag : M.AgreeAlong c c' h)
    (s : Finset 𝔸) : M.AgreeNom s c c' h :=
  AgreeAlong.proof_agreeNom hag s

/-- Trees that agree have the same exits. -/
theorem AExit.congr (hE : M.Equivariant) {s : Finset 𝔸} {c c' : Tree S.R X} {h : W}
    (hc' : Supports (↑s : Set 𝔸) c') (hh : supp h ⊆ s) (hag : M.AgreeNom s c c' h) {x : X}
    {h' : W} (hx : M.AExit s c h x h') : M.AExit s c' h x h' :=
  AExit.proof_congr hE hc' hh hag hx

/-- `≈_∥` is `⊑_∥` both ways. -/
theorem agreeNom_iff {s : Finset 𝔸} {c c' : Tree S.R X} {h : W} :
    M.AgreeNom s c c' h ↔ M.RefNom s c c' h ∧ M.RefNom s c' c h :=
  proof_agreeNom_iff

theorem RefNom.refl (s : Finset 𝔸) (c : Tree S.R X) (h : W) : M.RefNom s c c h :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ ho => ho, fun _ _ _ _ _ _ _ _ _ hc => hc,
    fun _ _ _ _ _ _ _ _ _ hd => hd, fun _ _ _ _ _ _ _ _ hi => hi⟩

theorem RefNom.trans {s : Finset 𝔸} {c c' c'' : Tree S.R X} {h : W} (h₁ : M.RefNom s c c' h)
    (h₂ : M.RefNom s c' c'' h) : M.RefNom s c c'' h :=
  RefNom.proof_trans h₁ h₂

/-- More names known: fewer sets to check. -/
theorem RefNom.mono {s s' : Finset 𝔸} {c c' : Tree S.R X} {h : W} (href : M.RefNom s c c' h)
    (hs : s ⊆ s') : M.RefNom s' c c' h :=
  RefNom.proof_mono href hs

/-- Names can be forgotten: a refinement that knows `s'` is one that knows `s`, if `s` has the
names of the two trees and of the part.  A run beside an environment that makes a name of `s'`
is renamed. -/
theorem RefNom.forget (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {s s' : Finset 𝔸} {c c' : Tree S.R X} {h : W} (hc : Supports (↑s : Set 𝔸) c)
    (hc' : Supports (↑s : Set 𝔸) c') (hh : supp h ⊆ s) (href : M.RefNom s' c c' h) :
    M.RefNom s c c' h :=
  RefNom.proof_forget hE hI hW hc hc' hh href

/-- `⊑_∥` is carried by every permutation.  A run of `π • c` beside `E` is a run of `c` beside `E`
seen through `π`. -/
theorem RefNom.smul (hE : M.Equivariant) (π : FinPerm 𝔸) {s : Finset 𝔸} {c c' : Tree S.R X}
    {h : W} (href : M.RefNom s c c' h) :
    M.RefNom (s.map π.toEmbedding) (π • c) (π • c') (π • h) :=
  RefNom.proof_smul hE π href

/-- Names can be forgotten. -/
theorem AgreeNom.forget (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {s s' : Finset 𝔸} {c c' : Tree S.R X} {h : W} (hc : Supports (↑s : Set 𝔸) c)
    (hc' : Supports (↑s : Set 𝔸) c') (hh : supp h ⊆ s) (hag : M.AgreeNom s' c c' h) :
    M.AgreeNom s c c' h :=
  agreeNom_iff.2 ⟨(agreeNom_iff.1 hag).1.forget hE hI hW hc hc' hh,
    (agreeNom_iff.1 hag).2.forget hE hI hW hc' hc hh⟩

/-- `≈_∥` is carried by every permutation. -/
theorem AgreeNom.smul (hE : M.Equivariant) (π : FinPerm 𝔸) {s : Finset 𝔸} {c c' : Tree S.R X}
    {h : W} (hag : M.AgreeNom s c c' h) :
    M.AgreeNom (s.map π.toEmbedding) (π • c) (π • c') (π • h) :=
  agreeNom_iff.2 ⟨(agreeNom_iff.1 hag).1.smul hE π, (agreeNom_iff.1 hag).2.smul hE π⟩

/-! ## Trees that agree with `ret` or with `⊥` -/

/-- A support of `x` supports `ret x`. -/
theorem supports_ret_of_supp {s : Finset 𝔸} {x : X} (h : supp x ⊆ s) :
    Supports (↑s : Set 𝔸) (Tree.ret x : Tree S.R X) := fun π hπ => by
  rw [Tree.smul_ret, smul_eq_of_fixes_supp fun a ha => hπ a (Finset.mem_coe.2 (h ha))]

/-- If `c` agrees with `ret x`, the names of `x` are names of `c` or of the part. -/
theorem AgreeNom.supp_ret (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) {s G : Finset 𝔸}
    {c : Tree S.R X} {x : X} {h : W} (hc : Supports (↑G : Set 𝔸) c) (hh : supp h ⊆ G)
    (hag : M.AgreeNom s c (Tree.ret x) h) : supp x ⊆ G :=
  AgreeNom.proof_supp_ret hI hW hc hh hag

/-- Names can be forgotten in an agreement with `ret`: the names of the result are names of the
tree or of the part. -/
theorem AgreeNom.forget_ret (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {s s' : Finset 𝔸} {c : Tree S.R X} {x : X} {h : W} (hag : M.AgreeNom s' c (Tree.ret x) h)
    (hc : Supports (↑s : Set 𝔸) c) (hh : supp h ⊆ s) : M.AgreeNom s c (Tree.ret x) h :=
  hag.forget hE hI hW hc (supports_ret_of_supp (hag.supp_ret hI hW hc hh)) hh

/-- The outcome of a run of a tree that agrees with `ret r`: that of `ret r`. -/
theorem AgreeNom.outcome_ret {s : Finset 𝔸} {c : Tree S.R X} {r : X} {h : W}
    (hag : M.AgreeNom s c (Tree.ret r) h) {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q]
    {D : Finset 𝔸} {q q'' : E.Q} {B N : Finset 𝔸} {x : X} {h' : W} (hsD : s ⊆ D)
    (hN : E.Named D) (hq : Supports (↑D : Set 𝔸) q) (hf : E.Fits h q)
    (e : M.AExits E D c h q B N x h' q'') : Res.mk B (x, h') = Res.mk ∅ (r, h) :=
  AgreeNom.proof_outcome_ret hag hsD hN hq hf e

/-- A tree that agrees with `ret r` exits only at `r`, with its part. -/
theorem AgreeNom.exit_ret {s : Finset 𝔸} {c : Tree S.R X} {r : X} {h : W}
    (hag : M.AgreeNom s c (Tree.ret r) h) {x : X} {h' : W} (hx : M.AExit s c h x h') :
    x = r ∧ h' = h := by
  obtain ⟨E, inst, D, q, B, N, q', hsD, hN, hq, hf, e⟩ := hx
  exact Prod.mk.inj (Res.mk_empty_eq (hag.outcome_ret hsD hN hq hf e).symm)

/-- A tree that agrees with `⊥` does not exit. -/
theorem AgreeNom.not_exit {s : Finset 𝔸} {c : Tree S.R X} {h : W}
    (hag : M.AgreeNom s c ⊥ h) {x : X} {h' : W} : ¬ M.AExit s c h x h' :=
  AgreeNom.proof_not_exit hag

/-- `ret` agrees with one `ret`. -/
theorem AgreeNom.ret_inj {s : Finset 𝔸} {x y : X} {h : W}
    (hag : M.AgreeNom s (Tree.ret x : Tree S.R X) (Tree.ret y) h) : x = y :=
  (hag.exit_ret ⟨Env.triv 𝔸 W, inferInstance, s, PUnit.unit, ∅, ∅, PUnit.unit, subset_rfl,
    Env.triv_named s, Env.triv_supports _ _, Env.triv_fits _ _, AExits.ret _ _ _ _⟩).1

/-- `⊥` does not agree with `ret`. -/
theorem AgreeNom.bot_ne_ret {s : Finset 𝔸} {x : X} {h : W} :
    ¬ M.AgreeNom s (⊥ : Tree S.R X) (Tree.ret x) h := fun hag =>
  hag.symm.not_exit ⟨Env.triv 𝔸 W, inferInstance, s, PUnit.unit, ∅, ∅, PUnit.unit, subset_rfl,
    Env.triv_named s, Env.triv_supports _ _, Env.triv_fits _ _, AExits.ret _ _ _ _⟩

/-- In one frame, a tree that agrees with `ret r` exits only at `r`, with the state. -/
theorem AgreeNom.exits_ret (hE : M.Equivariant) {s : Finset 𝔸} {c : Tree S.R X} {r : X}
    {w : W} (hag : M.AgreeNom s c (Tree.ret r) w) {B : Finset 𝔸} {x : X} {w' : W}
    (e : M.Exits c w B x w') : x = r ∧ w' = w :=
  AgreeNom.proof_exits_ret hE hag e

/-- In one frame, a tree that agrees with `⊥` does not exit. -/
theorem AgreeNom.not_exits (hE : M.Equivariant) {s : Finset 𝔸} {c : Tree S.R X} {w : W}
    (hag : M.AgreeNom s c ⊥ w) {B : Finset 𝔸} {x : X} {w' : W} : ¬ M.Exits c w B x w' :=
  AgreeNom.proof_not_exits hE hag

/-- In one frame, a tree that agrees with `ret r` has a run to `r` that leaves the state, with
names that avoid any finite set. -/
theorem AgreeNom.exitsAv_ret (hE : M.Equivariant) {s : Finset 𝔸} {c : Tree S.R X} {r : X}
    {w : W} (hag : M.AgreeNom s c (Tree.ret r) w) (D : Finset 𝔸) :
    ∃ B, M.ExitsAv D c w B r w :=
  AgreeNom.proof_exitsAv_ret hE hag D

/-! ## A thread of a pool is an environment with names -/

/-- A thread, as the environment of another, is an environment with names. -/
theorem threadEnv_named (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) {u : W}
    {G : Finset 𝔸} (hu : supp u ⊆ G) : (M.threadEnv u Y).Named G :=
  proof_threadEnv_named hE hI hW hu

/-- One half of `par_congr_nom`, for the runs that exit. -/
theorem PExitsTo.congr_nom (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {J : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop} (hJ : M.PersInv J)
    (hL : M.PersInv L) {s : Finset 𝔸} {c₁ c₁' : Tree S.R X} {h₁ : W}
    (hag : M.AgreeNom s c₁ c₁' h₁) {D : Finset 𝔸} {c₂ : Tree S.R Y} {w h₂ u r₁ : W}
    {s₂ : Finset 𝔸} (hc₁ : J c₁ h₁) (hc₂ : L c₂ h₂) (hu : Join h₂ u r₁) (hw : Join h₁ r₁ w)
    (hs₂ : Supports (↑s₂ : Set 𝔸) c₂) (hD : s ∪ s₂ ∪ supp w ⊆ D)
    {o : Res 𝔸 ((X × Y) × W)} (h : M.PExitsTo D c₁ c₂ w o) : M.PExitsTo D c₁' c₂ w o :=
  PExitsTo.proof_congr_nom hE hI hW hJ hL hag hc₁ hc₂ hu hw hs₂ hD h

/-- (A3) (a) for `AgreeNom`: it is a congruence for `par`.  The names known are those of
`AgreeNom`, of the second thread and of the state. -/
theorem par_congr_nom (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {J J' : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop} (hJ : M.PersInv J)
    (hJ' : M.PersInv J') (hL : M.PersInv L) {s : Finset 𝔸} {c₁ c₁' : Tree S.R X} {h₁ : W}
    (hag : M.AgreeNom s c₁ c₁' h₁) {D : Finset 𝔸} {c₂ : Tree S.R Y} {w h₂ u r₁ : W}
    {s₂ : Finset 𝔸} (hc₁ : J c₁ h₁) (hc₁' : J' c₁' h₁) (hc₂ : L c₂ h₂) (hu : Join h₂ u r₁)
    (hw : Join h₁ r₁ w) (hs₂ : Supports (↑s₂ : Set 𝔸) c₂) (hD : s ∪ s₂ ∪ supp w ⊆ D) :
    (∀ o, M.PExitsTo D c₁ c₂ w o ↔ M.PExitsTo D c₁' c₂ w o) ∧
      (M.PDiv D c₁ c₂ w ↔ M.PDiv D c₁' c₂ w) :=
  proof_par_congr_nom hE hI hW hJ hJ' hL hag hc₁ hc₁' hc₂ hu hw hs₂ hD

end Machine

end SSA
