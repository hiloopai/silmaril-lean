module

public import Silmaril.SSA.ClosedPoolSafety.Defs
import Silmaril.Proofs.SSA.ClosedPoolSafety.Pool

/-!
# T1 and T1′ with all-runs nonblocking

The generator checks use the same specifications as Neel Krishnaswami's
`EffGens.std`. The proof uses his induction on derivations unchanged.
-/

public section

namespace SSA.ClosedPoolSafety.Proofs

open Nom SepAlg Ref Machine
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T}

theorem generators (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) :
    EffGens (allRuns hE hI hW hL) Sg 𝓔 := by
  have std := EffGens.std hE hI hW hL hSg 𝓔
  constructor
  · intro Γ f v π hp a b h hh D hs hd
    cases π with
    | ro => exact std.act f v .ro hp a b h hh D hs hd
    | det => exact std.act f v .det hp a b h hh D hs hd
    | nb =>
      exact mustNb_op (M := I.Mt) (a := ⟨.inl f, a⟩) D
        fun g w hj => act_step (Sg.sp f) (hSg f) hh hj
  · intro Γ π hp A F hd e h hh D hs hk
    cases π with
    | ro => exact std.exhale .ro hp F hd e h hh D hs hk
    | det => exact std.exhale .det hp F hd e h hh D hs hk
    | nb =>
      exact mustNb_op (M := I.Mt) (a := ⟨.inr (.exhale A), F⟩) D
        fun _ _ hj => ⟨_, exhale_step hW hd hh hj, Set.singleton_ne_empty _⟩
  · intro Γ π hp A F hd e h hh D hs hk
    cases π with
    | ro => exact std.observe .ro hp F hd e h hh D hs hk
    | det => exact std.observe .det hp F hd e h hh D hs hk
    | nb =>
      exact mustNb_op (M := I.Mt) (a := ⟨.inr (.observe A), F⟩) D
        fun _ _ hj => ⟨_, observe_step hW hd hh hj, Set.singleton_ne_empty _⟩
  · intro Γ π hp D
    cases π with
    | ro => exact std.new .ro hp D
    | det => exact std.new .det hp D
    | nb =>
      refine mustNb_op (M := I.Mt) (a := ⟨.inr .new, PUnit.unit⟩) D fun _ w _ => ?_
      obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (supp (𝔸 := 𝔸) w)
      exact ⟨_, new_step hl, Set.singleton_ne_empty _⟩

variable [Nonempty T.Fml] {A : S.Ty} {Q : CAssn T [A]} {φ : Fx} {P : CAssn T []}
  {r : CTm T [] (.arr A) .reg} {ε : 𝓔.E []} {h g w : W}

theorem effect_enabled (hE : I.mach.Equivariant) (hW : NomSepAlg.W1 𝔸 W)
    (hL : ∀ a, I.mach.LocalAct a) {Es : EffSem I}
    (heff : CEffReg Es (.arr A Q φ) r P (𝓔.fx ε)) (hnb : 𝓔.pred .nb ε)
    (hp : (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈ P.sat (PUnit.unit : I.env []))
    (hj : Join h g w) {σ : St 𝔸 I.sig (I.ty A)} {w' : W}
    (hr : I.M.PoolReaches (closedPool r) w σ w') :
    (∀ i t, σ.tree i = some t → ¬ Ended t → σ.Enabled i) ∧
    ((∃ x, σ.Done x) ∨ ∃ i, σ.Enabled i) := by
  have hγ : supp (𝔸 := 𝔸) (PUnit.unit : I.env []) ⊆ supp h :=
    (supp_subset (t := ∅) fun _ _ => rfl).trans (Finset.empty_subset _)
  have hd : supp (𝔸 := 𝔸) ((h, emp) : Part 𝔸 W T.Fml) ⊆ supp h := by
    rw [supp_prod, NomSepAlg.supp_emp, Finset.union_empty]
  have hs := heff .nb (𝓔.has_fx.2 hnb) PUnit.unit _ hp (supp h) hγ hd
  exact pool_enabled (Model.mt_equivariant hE) hW (Model.mt_persAct hL hW) I.mt_sub
    (Es.laws .nb) hs subset_rfl hj hr

theorem effect_nonblocking (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (heff : CEffReg (allRuns hE hI hW hL) (.arr A Q φ) r P (𝓔.fx ε))
    (hnb : 𝓔.pred .nb ε)
    (hp : (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈ P.sat (PUnit.unit : I.env []))
    (hj : Join h g w) :
    ¬ I.M.PoolFaults (closedPool r) w ∧ ¬ I.M.PoolDeadlocks (closedPool r) w := by
  have hγ : supp (𝔸 := 𝔸) (PUnit.unit : I.env []) ⊆ supp h :=
    (supp_subset (t := ∅) fun _ _ => rfl).trans (Finset.empty_subset _)
  have hd : supp (𝔸 := 𝔸) ((h, emp) : Part 𝔸 W T.Fml) ⊆ supp h := by
    rw [supp_prod, NomSepAlg.supp_emp, Finset.union_empty]
  have hs := heff .nb (𝓔.has_fx.2 hnb) PUnit.unit _ hp (supp h) hγ hd
  have ht := Model.mt_equivariant (I := I) hE
  obtain ⟨hnf, hnd⟩ := pool_nonblocking ht hW (Model.mt_persAct hL hW) hs subset_rfl hj
  have hf : ¬ I.Mt.withSched.Faults (run (closedPool r)) w :=
    fun e => hnf (poolFaults_of_faults ht e)
  have hM : I.M.Equivariant := withGhost_equivariant hE
  have hsub := I.mt_sub.withSched
  exact ⟨fun e => hsub.not_faults hf (faults_of_poolFaults hM e),
    fun e => hnd (poolDeadlocks_of_blocked ht (hsub.blocked_of (blocked_of_poolDeadlocks hM e) hf))⟩

theorem typed_nonblocking (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) (hW' : NomSepAlg.W2 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {R : CRule → Prop}
    (hr : ¬ R .eqEffectReg) (hl : ¬ R .eqEffectLab) {μ : Mode}
    (hd : CDerOn Sg 𝓔 Ax R (.reg μ (.arr A Q φ) r P ε)) (hnb : 𝓔.pred .nb ε)
    (hp : (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈ P.sat (PUnit.unit : I.env []))
    (hj : Join h g w) :
    ¬ I.M.PoolFaults (closedPool r) w ∧ ¬ I.M.PoolDeadlocks (closedPool r) w := by
  have hv := CDerOn.valid hE hI hW hW' hL hSg (generators hE hI hW hL hSg) hr hl hd
  cases μ <;> exact effect_nonblocking hE hI hW hL hv.2 hnb hp hj

theorem typed_nonblocking_of_eq (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW : NomSepAlg.W1 𝔸 W) (hW' : NomSepAlg.W2 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (E : EqSem T)
    (hs : E.Sat (allRuns hE hI hW hL) 𝓔 Ax false) (hk : E.KeepsEff (allRuns hE hI hW hL))
    {μ : Mode} (hd : CDer Sg 𝓔 Ax (.reg μ (.arr A Q φ) r P ε)) (hnb : 𝓔.pred .nb ε)
    (hp : (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈ P.sat (PUnit.unit : I.env []))
    (hj : Join h g w) :
    ¬ I.M.PoolFaults (closedPool r) w ∧ ¬ I.M.PoolDeadlocks (closedPool r) w := by
  have hv := CDer.valid hE hI hW hW' hL hSg (generators hE hI hW hL hSg) E hs hk hd
  cases μ <;> exact effect_nonblocking hE hI hW hL hv.2 hnb hp hj

end SSA.ClosedPoolSafety.Proofs
