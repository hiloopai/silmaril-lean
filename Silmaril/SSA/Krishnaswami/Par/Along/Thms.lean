module

public import Silmaril.SSA.Krishnaswami.Par.Along.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Par.Along

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Along.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

variable {M}

theorem AgreeAlong.symm {c c' : Tree S.R X} {h : W} (hag : M.AgreeAlong c c' h) :
    M.AgreeAlong c' c h :=
  AgreeAlong.proof_symm hag

section Runs

variable {E : Env 𝔸 W}

/-- Fitting is kept along a run: after a step the new part is joined with the frame, and a move
is to a frame that the part fits. -/
theorem AExits.fits {D : Finset 𝔸} {c : Tree S.R X} {h h' : W}
    {q q'' : E.Q} {B N : Finset 𝔸} {x : X} (e : M.AExits E D c h q B N x h' q'')
    (hf : E.Fits h q) : E.Fits h' q'' :=
  AExits.proof_fits e hf

theorem AExits.names_disjoint {D : Finset 𝔸} {c : Tree S.R X} {h h' : W}
    {q q'' : E.Q} {B N : Finset 𝔸} {x : X} (e : M.AExits E D c h q B N x h' q'') :
    Disjoint N D :=
  AExits.proof_names_disjoint e

theorem AExits.disjoint {D : Finset 𝔸} {c : Tree S.R X} {h h' : W}
    {q q'' : E.Q} {B N : Finset 𝔸} {x : X} (e : M.AExits E D c h q B N x h' q'') :
    Disjoint B (D ∪ N) :=
  AExits.proof_disjoint e

/-! ## Runs to a configuration -/

/-- A run that exits is a run to a `ret`. -/
theorem AExits.runs {D : Finset 𝔸} {c : Tree S.R X} {h h' : W} {q q' : E.Q} {B N : Finset 𝔸}
    {x : X} (e : M.AExits E D c h q B N x h' q') :
    M.ARuns E D c h q B N (Tree.ret x) h' q' :=
  AExits.proof_runs e

/-- A run to a `ret` is a run that exits. -/
theorem ARuns.exits {D : Finset 𝔸} {c c' : Tree S.R X} {h h' : W} {q q' : E.Q}
    {B N : Finset 𝔸} (r : M.ARuns E D c h q B N c' h' q') :
    ∀ {x : X}, c' = Tree.ret x → M.AExits E D c h q B N x h' q' :=
  @ARuns.proof_exits 𝔸 _ _ S W _ _ _ M X _ E D c c' h h' q q' B N r

/-- Fitting is kept along a run: every configuration that a run from a state whose frame fits
the part reaches is at a state whose frame fits the part. -/
theorem ARuns.fits {D : Finset 𝔸} {c c' : Tree S.R X} {h h' : W} {q q' : E.Q}
    {B N : Finset 𝔸} (r : M.ARuns E D c h q B N c' h' q') (hf : E.Fits h q) : E.Fits h' q' :=
  ARuns.proof_fits r hf

/-- Two runs, one after the other. -/
theorem ARuns.trans {D : Finset 𝔸} {c c₁ : Tree S.R X} {h h₁ : W} {q q₁ : E.Q}
    {B₁ N₁ : Finset 𝔸} (r₁ : M.ARuns E D c h q B₁ N₁ c₁ h₁ q₁) :
    ∀ {B₂ N₂ : Finset 𝔸} {c₂ : Tree S.R X} {h₂ : W} {q₂ : E.Q},
      M.ARuns E (D ∪ B₁ ∪ N₁) c₁ h₁ q₁ B₂ N₂ c₂ h₂ q₂ →
      M.ARuns E D c h q (B₁ ∪ B₂) (N₁ ∪ N₂) c₂ h₂ q₂ :=
  @ARuns.proof_trans 𝔸 _ _ S W _ _ _ M X _ E D c c₁ h h₁ q q₁ B₁ N₁ r₁

/-! ## The system -/

theorem asys_step_iff {D D' : Finset 𝔸} {c c' : Tree S.R X} {h h' : W} {q q' : E.Q} :
    (M.asys E).step (D, c, h, q) (D', c', h', q') ↔
      ∃ w B w', Join h (E.frame q) w ∧ M.Step c w B c' w' ∧ Join h' (E.frame q) w' ∧
        Disjoint B D ∧ D' = D ∪ B ∧ q' = q :=
  proof_asys_step_iff

theorem asys_move_iff {D D' : Finset 𝔸} {c c' : Tree S.R X} {h h' : W} {q q' : E.Q}
    {acc : Bool} :
    (M.asys E).move (D, c, h, q) acc (D', c', h', q') ↔
      ∃ N w, E.move q N acc q' ∧ Join h (E.frame q') w ∧ Disjoint N D ∧ Disjoint N (supp h) ∧
        D' = D ∪ N ∧ c' = c ∧ h' = h :=
  proof_asys_move_iff

/-- A run to a configuration is a finite run of the system. -/
theorem ARuns.reach {D : Finset 𝔸} {c c' : Tree S.R X} {h h' : W} {q q' : E.Q}
    {B N : Finset 𝔸} (r : M.ARuns E D c h q B N c' h' q') :
    (M.asys E).Reach (D, c, h, q) (D ∪ B ∪ N, c', h', q') :=
  ARuns.proof_reach r

/-- A finite run of the system is a run to a configuration. -/
theorem ARuns.of_reach {D D' : Finset 𝔸} {c c' : Tree S.R X} {h h' : W} {q q' : E.Q}
    (r : (M.asys E).Reach (D, c, h, q) (D', c', h', q')) :
    ∃ B N, M.ARuns E D c h q B N c' h' q' ∧ D' = D ∪ B ∪ N :=
  ARuns.proof_of_reach r

theorem aCovers_iff {D : Finset 𝔸} {c : Tree S.R X} {h : W} {q q' : E.Q} :
    M.ACovers E D c h q q' ↔ ∃ B N c' h', M.ARuns E D c h q B N c' h' q' :=
  proof_aCovers_iff

theorem aDivAt_iff {D : Finset 𝔸} {c : Tree S.R X} {h : W} {q q' : E.Q} :
    M.ADivAt E D c h q q' ↔
      ∃ B N c' h', M.ARuns E D c h q B N c' h' q' ∧ M.ADiv E (D ∪ B ∪ N) c' h' q' :=
  proof_aDivAt_iff

theorem ARuns.covers {D : Finset 𝔸} {c c' : Tree S.R X} {h h' : W} {q q' : E.Q}
    {B N : Finset 𝔸} (r : M.ARuns E D c h q B N c' h' q') : M.ACovers E D c h q q' :=
  aCovers_iff.2 ⟨B, N, c', h', r⟩

/-- A run, and then what the configuration it comes to covers. -/
theorem ARuns.covers_of {D : Finset 𝔸} {c c' : Tree S.R X} {h h' : W} {q q' q'' : E.Q}
    {B N : Finset 𝔸} (r : M.ARuns E D c h q B N c' h' q')
    (hc : M.ACovers E (D ∪ B ∪ N) c' h' q' q'') : M.ACovers E D c h q q'' := by
  obtain ⟨D', c'', h'', r'⟩ := hc
  exact ⟨D', c'', h'', r.reach.trans r'⟩

/-- A run, and then a divergence of the configuration it comes to. -/
theorem ARuns.divAt_of {D : Finset 𝔸} {c c' : Tree S.R X} {h h' : W} {q q' q'' : E.Q}
    {B N : Finset 𝔸} (r : M.ARuns E D c h q B N c' h' q')
    (hd : M.ADivAt E (D ∪ B ∪ N) c' h' q' q'') : M.ADivAt E D c h q q'' := by
  obtain ⟨D', c'', h'', r', hd'⟩ := hd
  exact ⟨D', c'', h'', r.reach.trans r', hd'⟩

/-- A run to a configuration that diverges there. -/
theorem ARuns.divAt {D : Finset 𝔸} {c c' : Tree S.R X} {h h' : W} {q q' : E.Q}
    {B N : Finset 𝔸} (r : M.ARuns E D c h q B N c' h' q')
    (hd : M.ADiv E (D ∪ B ∪ N) c' h' q') : M.ADivAt E D c h q q' :=
  aDivAt_iff.2 ⟨B, N, c', h', r, hd⟩

/-- A run, and then an infinite run of the configuration it comes to. -/
theorem ARuns.infs {D : Finset 𝔸} {c c' : Tree S.R X} {h h' : W} {q q' : E.Q}
    {B N : Finset 𝔸} (r : M.ARuns E D c h q B N c' h' q')
    (hi : M.AInfs E (D ∪ B ∪ N) c' h' q') : M.AInfs E D c h q :=
  Sys.Inf.of_reach r.reach hi

/-! ## Divergence at a state of the environment -/

/-- A set of configurations each of which is `⊥` or has a step into the set: its configurations
diverge. -/
theorem ADiv.coind (I : Finset 𝔸 → Tree S.R X → W → E.Q → Prop) {D : Finset 𝔸}
    {c : Tree S.R X} {h : W} {q : E.Q} (h0 : I D c h q)
    (hstep : ∀ D c h q, I D c h q → c = ⊥ ∨
      ∃ w B c' w' h', Join h (E.frame q) w ∧ M.Step c w B c' w' ∧ Join h' (E.frame q) w' ∧
        Disjoint B D ∧ I (D ∪ B) c' h' q) : M.ADiv E D c h q :=
  ADiv.proof_coind I h0 hstep

theorem ADiv.unfold {D : Finset 𝔸} {c : Tree S.R X} {h : W} {q : E.Q}
    (hd : M.ADiv E D c h q) : c = ⊥ ∨
      ∃ w B c' w' h', Join h (E.frame q) w ∧ M.Step c w B c' w' ∧ Join h' (E.frame q) w' ∧
        Disjoint B D ∧ M.ADiv E (D ∪ B) c' h' q :=
  ADiv.proof_unfold hd

theorem ADiv.bot (D : Finset 𝔸) (h : W) (q : E.Q) : M.ADiv E D (⊥ : Tree S.R X) h q :=
  Sys.Div.of_bot (S := M.asys E) (s := (D, ⊥, h, q)) rfl

theorem ADiv.step {D : Finset 𝔸} {c c' : Tree S.R X} {h h' w w' : W} {q : E.Q}
    {B : Finset 𝔸} (hj : Join h (E.frame q) w) (hs : M.Step c w B c' w')
    (hj' : Join h' (E.frame q) w') (hd : Disjoint B D) (hdiv : M.ADiv E (D ∪ B) c' h' q) :
    M.ADiv E D c h q :=
  Sys.Div.of_step (asys_step_iff.2 ⟨w, B, w', hj, hs, hj', hd, rfl, rfl⟩) hdiv

/-- A tree that diverges at a state diverges at the state it is at. -/
theorem ADiv.divAt {D : Finset 𝔸} {c : Tree S.R X} {h : W} {q : E.Q} (hd : M.ADiv E D c h q) :
    M.ADivAt E D c h q q :=
  ⟨D, c, h, Sys.Reach.refl _, hd⟩

/-! ## Infinite runs -/

theorem AInfs.unfold {D : Finset 𝔸} {c : Tree S.R X} {h : W} {q : E.Q}
    (hi : M.AInfs E D c h q) :
    ∃ B N c₁ h₁ q₁ N₀ q₂ w, M.ARuns E D c h q B N c₁ h₁ q₁ ∧ E.move q₁ N₀ true q₂ ∧
      Join h₁ (E.frame q₂) w ∧ Disjoint N₀ (D ∪ B ∪ N) ∧ Disjoint N₀ (supp h₁) ∧
      M.AInfs E (D ∪ B ∪ N ∪ N₀) c₁ h₁ q₂ :=
  AInfs.proof_unfold hi

/-- A set of configurations each of which has a run, then a marked move, into the set: its
configurations have infinite runs. -/
theorem AInfs.coind (I : Finset 𝔸 → Tree S.R X → W → E.Q → Prop) {D : Finset 𝔸}
    {c : Tree S.R X} {h : W} {q : E.Q} (h0 : I D c h q)
    (hstep : ∀ D c h q, I D c h q → ∃ B N c₁ h₁ q₁ N₀ q₂ w, M.ARuns E D c h q B N c₁ h₁ q₁ ∧
      E.move q₁ N₀ true q₂ ∧ Join h₁ (E.frame q₂) w ∧ Disjoint N₀ (D ∪ B ∪ N) ∧
      Disjoint N₀ (supp h₁) ∧ I (D ∪ B ∪ N ∪ N₀) c₁ h₁ q₂) : M.AInfs E D c h q :=
  AInfs.proof_coind I h0 hstep

/-- A move of the environment, and then an infinite run. -/
theorem AInfs.move {D : Finset 𝔸} {c : Tree S.R X} {h w : W} {q q' : E.Q} {N : Finset 𝔸}
    {acc : Bool} (hm : E.move q N acc q') (hj : Join h (E.frame q') w) (hd : Disjoint N D)
    (hdh : Disjoint N (supp h)) (hi : M.AInfs E (D ∪ N) c h q') : M.AInfs E D c h q :=
  Sys.Inf.of_reach
    (Sys.Reach.move ((asys_move_iff (M := M)).2 ⟨N, w, hm, hj, hd, hdh, rfl, rfl, rfl⟩)) hi

/-- `ret` does not diverge at a state. -/
theorem ADiv.not_ret {D : Finset 𝔸} {x : X} {h : W} {q : E.Q} :
    ¬ M.ADiv E D (Tree.ret x : Tree S.R X) h q :=
  ADiv.proof_not_ret

end Runs

/-- A step of the second thread of a pool, seen from its part alone and from the first. -/
theorem PersInv.right_step (hW : NomSepAlg.W1 𝔸 W) {L : Tree S.R Y → W → Prop}
    (hL : M.PersInv L) {c₂ c₂' : Tree S.R Y} {h₁ h₂ u r₁ w wm : W} {N : Finset 𝔸}
    (hc₂ : L c₂ h₂) (hu : Join h₂ u r₁) (hw : Join h₁ r₁ w) (hs : M.Step c₂ w N c₂' wm) :
    ∃ h₂' r₁', L c₂' h₂' ∧ M.Step c₂ h₂ N c₂' h₂' ∧ Join h₂' u r₁' ∧ Join h₁ r₁' wm ∧
      Disjoint N (supp u) ∧ Disjoint N (supp h₁) :=
  PersInv.proof_right_step hW hL hc₂ hu hw hs

/-- A step of the second thread alone is a step of the pool, where the first thread is
compatible with its result. -/
theorem PersInv.pool_step (hW : NomSepAlg.W1 𝔸 W) {L : Tree S.R Y → W → Prop}
    (hL : M.PersInv L) {c₂ c₂' : Tree S.R Y} {h k k₁ u g g₁ w w₁ : W} {N : Finset 𝔸}
    (hc₂ : L c₂ k) (hku : Join k u g) (hj : Join h g w) (hs : M.Step c₂ k N c₂' k₁)
    (hk₁ : Join k₁ u g₁) (hj₁ : Join h g₁ w₁) (hdu : Disjoint N (supp u))
    (hdh : Disjoint N (supp h)) : L c₂' k₁ ∧ M.Step c₂ w N c₂' w₁ :=
  PersInv.proof_pool_step hW hL hc₂ hku hj hs hk₁ hj₁ hdu hdh

/-- A run of a pool that exits is a run of its first thread beside the second. -/
theorem PExits.along (hW : NomSepAlg.W1 𝔸 W) {J : Tree S.R X → W → Prop}
    {L : Tree S.R Y → W → Prop} (hJ : M.PersInv J) (hL : M.PersInv L) {D : Finset 𝔸}
    {c₁ : Tree S.R X} {c₂ : Tree S.R Y} {w w' : W} {B : Finset 𝔸} {x : X} {y : Y}
    (h : M.PExits D c₁ c₂ w B x y w') :
    ∀ {h₁ h₂ u r₁ : W}, J c₁ h₁ → L c₂ h₂ → Join h₂ u r₁ → Join h₁ r₁ w →
      ∃ B₁ N h₁' k' g', M.AExits (M.threadEnv u Y) D c₁ h₁ (c₂, h₂, r₁) B₁ N x h₁'
          (Tree.ret y, k', g') ∧
        M.Exits c₂ h₂ N y k' ∧ Join k' u g' ∧ Join h₁' g' w' ∧ B = B₁ ∪ N :=
  @PExits.proof_along 𝔸 _ _ S W _ _ _ M X Y _ _ hW J L hJ hL D c₁ c₂ w w' B x y h

/-- A run of a thread beside another that exits is a run of the pool. -/
theorem AExits.pool (hW : NomSepAlg.W1 𝔸 W) {L : Tree S.R Y → W → Prop} (hL : M.PersInv L)
    {u : W} {D : Finset 𝔸} {c : Tree S.R X} {h h' : W} {q q'' : (M.threadEnv u Y).Q}
    {B₁ N : Finset 𝔸} {x : X} (e : M.AExits (M.threadEnv u Y) D c h q B₁ N x h' q'') :
    ∀ {c₂ : Tree S.R Y} {k g w : W} {y : Y} {k' g' : W}, q = (c₂, k, g) →
      q'' = (Tree.ret y, k', g') → L c₂ k → Join k u g → Join h g w →
      ∃ w', Join h' g' w' ∧ M.PExits D c c₂ w (B₁ ∪ N) x y w' :=
  @AExits.proof_pool 𝔸 _ _ S W _ _ _ M X Y _ _ hW L hL u D c h h' q q'' B₁ N x e

section Pool

variable {u : W}

/-- A move of a thread that is an environment is marked. -/
theorem threadEnv_move_true {s s' : Finset 𝔸 × Tree S.R X × W × (M.threadEnv u Y).Q}
    {acc : Bool} (hm : (M.asys (M.threadEnv u Y)).move s acc s') :
    (M.asys (M.threadEnv u Y)).move s true s' :=
  proof_threadEnv_move_true hm

/-- The first thread beside the second is the system in which the steps of the second are
moves. -/
theorem tsys_sim :
    Sys.Sim (M.asys (X := X) (M.threadEnv u Y)) ((M.tsys X u Y).apart fun _ => True) Eq :=
  proof_tsys_sim

theorem tsys_sim' :
    Sys.Sim ((M.tsys X u Y).apart fun _ => True) (M.asys (X := X) (M.threadEnv u Y)) Eq :=
  proof_tsys_sim'

/-- A run of the first thread beside the second is steps of the pool. -/
theorem tsys_sreach {s s' : Finset 𝔸 × Tree S.R X × W × (M.threadEnv u Y).Q}
    (hr : (M.asys (M.threadEnv u Y)).Reach s s') : (M.tsys X u Y).joined.SReach s s' :=
  proof_tsys_sreach hr

theorem tsys_reach {s s' : Finset 𝔸 × Tree S.R X × W × (M.threadEnv u Y).Q}
    (hr : (M.tsys X u Y).joined.SReach s s') : (M.asys (M.threadEnv u Y)).Reach s s' :=
  proof_tsys_reach hr

/-- A pool that diverges is a divergence of the system of its two threads. -/
theorem PDiv.joined (hW : NomSepAlg.W1 𝔸 W) {J : Tree S.R X → W → Prop}
    {L : Tree S.R Y → W → Prop} (hJ : M.PersInv J) (hL : M.PersInv L) {D : Finset 𝔸}
    {c₁ : Tree S.R X} {c₂ : Tree S.R Y} {w h₁ h₂ r₁ : W} (hc₁ : J c₁ h₁) (hc₂ : L c₂ h₂)
    (hu : Join h₂ u r₁) (hw : Join h₁ r₁ w) (hd : M.PDiv D c₁ c₂ w) :
    (M.tsys X u Y).joined.Div (D, c₁, h₁, (c₂, h₂, r₁)) :=
  PDiv.proof_joined hW hJ hL hc₁ hc₂ hu hw hd

/-- A divergence of the system of two threads is a pool that diverges. -/
theorem PDiv.of_joined (hW : NomSepAlg.W1 𝔸 W) {L : Tree S.R Y → W → Prop} (hL : M.PersInv L)
    {D : Finset 𝔸} {c : Tree S.R X} {c₂ : Tree S.R Y} {h k g w : W} (hc₂ : L c₂ k)
    (hku : Join k u g) (hj : Join h g w)
    (hd : (M.tsys X u Y).joined.Div (D, c, h, (c₂, k, g))) : M.PDiv D c c₂ w :=
  PDiv.proof_of_joined hW hL hc₂ hku hj hd

/-- What a pool that diverges shows of its first thread beside the second: the first diverges at
a state of the second, or comes to a state at which the second is `⊥`, or goes beside infinitely
many steps of the second. -/
theorem PDiv.shows (hW : NomSepAlg.W1 𝔸 W) {J : Tree S.R X → W → Prop}
    {L : Tree S.R Y → W → Prop} (hJ : M.PersInv J) (hL : M.PersInv L) {D : Finset 𝔸}
    {c₁ : Tree S.R X} {c₂ : Tree S.R Y} {w h₁ h₂ r₁ : W} (hc₁ : J c₁ h₁) (hc₂ : L c₂ h₂)
    (hu : Join h₂ u r₁) (hw : Join h₁ r₁ w) (hd : M.PDiv D c₁ c₂ w) :
    (∃ q', M.ADivAt (M.threadEnv u Y) D c₁ h₁ (c₂, h₂, r₁) q') ∨
      (∃ q' : (M.threadEnv u Y).Q, M.ACovers (M.threadEnv u Y) D c₁ h₁ (c₂, h₂, r₁) q' ∧
        q'.1 = ⊥) ∨
      M.AInfs (M.threadEnv u Y) D c₁ h₁ (c₂, h₂, r₁) :=
  PDiv.proof_shows hW hJ hL hc₁ hc₂ hu hw hd

/-- If the first thread diverges at a state of the second, the pool diverges. -/
theorem PDiv.of_divAt (hW : NomSepAlg.W1 𝔸 W) {L : Tree S.R Y → W → Prop} (hL : M.PersInv L)
    {D : Finset 𝔸} {c : Tree S.R X} {c₂ : Tree S.R Y} {h k g w : W} (hc₂ : L c₂ k)
    (hku : Join k u g) (hj : Join h g w) {q' : (M.threadEnv u Y).Q}
    (hd : M.ADivAt (M.threadEnv u Y) D c h (c₂, k, g) q') : M.PDiv D c c₂ w :=
  PDiv.proof_of_divAt hW hL hc₂ hku hj hd

/-- If the first thread comes to a state at which the second is `⊥`, the pool diverges. -/
theorem PDiv.of_covers (hW : NomSepAlg.W1 𝔸 W) {L : Tree S.R Y → W → Prop} (hL : M.PersInv L)
    {D : Finset 𝔸} {c : Tree S.R X} {c₂ : Tree S.R Y} {h k g w : W} (hc₂ : L c₂ k)
    (hku : Join k u g) (hj : Join h g w) {q' : (M.threadEnv u Y).Q}
    (hc : M.ACovers (M.threadEnv u Y) D c h (c₂, k, g) q') (hb : q'.1 = ⊥) :
    M.PDiv D c c₂ w :=
  PDiv.proof_of_covers hW hL hc₂ hku hj hc hb

/-- If the first thread goes beside infinitely many steps of the second, the pool diverges. -/
theorem PDiv.of_infs (hW : NomSepAlg.W1 𝔸 W) {L : Tree S.R Y → W → Prop} (hL : M.PersInv L)
    {D : Finset 𝔸} {c : Tree S.R X} {c₂ : Tree S.R Y} {h k g w : W} (hc₂ : L c₂ k)
    (hku : Join k u g) (hj : Join h g w) (hi : M.AInfs (M.threadEnv u Y) D c h (c₂, k, g)) :
    M.PDiv D c c₂ w :=
  PDiv.proof_of_infs hW hL hc₂ hku hj hi

/-- One half of `par_congr_along`, for the runs that diverge. -/
theorem PDiv.congr_along (hW : NomSepAlg.W1 𝔸 W) {J : Tree S.R X → W → Prop}
    {L : Tree S.R Y → W → Prop} (hJ : M.PersInv J) (hL : M.PersInv L) {D : Finset 𝔸}
    {c₁ c₁' : Tree S.R X} {c₂ : Tree S.R Y} {w h₁ h₂ r₁ : W}
    (hcov : ∀ q', M.ACovers (M.threadEnv u Y) D c₁ h₁ (c₂, h₂, r₁) q' →
      M.ACovers (M.threadEnv u Y) D c₁' h₁ (c₂, h₂, r₁) q')
    (hdiv : ∀ q', M.ADivAt (M.threadEnv u Y) D c₁ h₁ (c₂, h₂, r₁) q' →
      M.ADivAt (M.threadEnv u Y) D c₁' h₁ (c₂, h₂, r₁) q')
    (hinf : M.AInfs (M.threadEnv u Y) D c₁ h₁ (c₂, h₂, r₁) →
      M.AInfs (M.threadEnv u Y) D c₁' h₁ (c₂, h₂, r₁))
    (hc₁ : J c₁ h₁) (hc₂ : L c₂ h₂) (hu : Join h₂ u r₁) (hw : Join h₁ r₁ w)
    (hd : M.PDiv D c₁ c₂ w) : M.PDiv D c₁' c₂ w :=
  PDiv.proof_congr_along hW hJ hL hcov hdiv hinf hc₁ hc₂ hu hw hd

end Pool

/-- Two representatives of one outcome of a thread, each put in the same frame, beside
the same result of the other thread. -/
theorem _root_.SSA.Nom.Res.mk_join_congr (hW : NomSepAlg.W1 𝔸 W) {B₁ B₁' N F : Finset 𝔸}
    {x x' : X} {y : Y} {h₁ h₁' g w w' : W} (h : Res.mk B₁ (x, h₁) = Res.mk B₁' (x', h₁'))
    (hB : Disjoint B₁ F) (hB' : Disjoint B₁' F) (hy : supp y ⊆ F) (hg : supp g ⊆ F)
    (hN : N ⊆ F) (hj : Join h₁ g w) (hj' : Join h₁' g w') :
    Res.mk (N ∪ B₁) ((x, y), w) = Res.mk (N ∪ B₁') ((x', y), w') :=
  _root_.SSA.Nom.Res.proof_mk_join_congr hW h hB hB' hy hg hN hj hj'

/-- One half of `par_congr_along`, for the runs that exit. -/
theorem PExitsTo.congr_along (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {J : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop} (hJ : M.PersInv J)
    (hL : M.PersInv L) {c₁ c₁' : Tree S.R X} {h₁ : W}
    (himp : ∀ (E : Env 𝔸 W) (D : Finset 𝔸) (q : E.Q), E.Fits h₁ q → ∀ (N : Finset 𝔸)
      (q'' : E.Q) (o : Res 𝔸 (X × W)),
      M.AExitsTo E D c₁ h₁ q N q'' o → M.AExitsTo E D c₁' h₁ q N q'' o)
    {D : Finset 𝔸} {c₂ : Tree S.R Y} {w h₂ u r₁ : W} {s₂ : Finset 𝔸} (hc₁ : J c₁ h₁)
    (hc₂ : L c₂ h₂) (hu : Join h₂ u r₁) (hw : Join h₁ r₁ w) (hs₂ : Supports (↑s₂ : Set 𝔸) c₂)
    (hD : s₂ ∪ supp w ⊆ D) {o : Res 𝔸 ((X × Y) × W)} (h : M.PExitsTo D c₁ c₂ w o) :
    M.PExitsTo D c₁' c₂ w o :=
  PExitsTo.proof_congr_along hI hW hJ hL himp hc₁ hc₂ hu hw hs₂ hD h

/-- `≈_∥` is a congruence for `par` (par 7.3). -/
theorem par_congr_along (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {J J' : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop} (hJ : M.PersInv J)
    (hJ' : M.PersInv J') (hL : M.PersInv L) {c₁ c₁' : Tree S.R X} {h₁ : W}
    (hag : M.AgreeAlong c₁ c₁' h₁) {D : Finset 𝔸} {c₂ : Tree S.R Y} {w h₂ u r₁ : W}
    {s₂ : Finset 𝔸} (hc₁ : J c₁ h₁) (hc₁' : J' c₁' h₁) (hc₂ : L c₂ h₂) (hu : Join h₂ u r₁)
    (hw : Join h₁ r₁ w) (hs₂ : Supports (↑s₂ : Set 𝔸) c₂) (hD : s₂ ∪ supp w ⊆ D) :
    (∀ o, M.PExitsTo D c₁ c₂ w o ↔ M.PExitsTo D c₁' c₂ w o) ∧
      (M.PDiv D c₁ c₂ w ↔ M.PDiv D c₁' c₂ w) :=
  proof_par_congr_along hI hW hJ hJ' hL hag hc₁ hc₁' hc₂ hu hw hs₂ hD

end Machine

end SSA
