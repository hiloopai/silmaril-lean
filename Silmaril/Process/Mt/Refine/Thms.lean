module

public import Silmaril.Process.Mt.Refine.Defs
public import Silmaril.Process.Mt.Thms
import Silmaril.Proofs.Process.Mt.Refine

/-!
# Refinement morphisms between multithreaded process models: results

PROVED (standard axioms; proofs in `Silmaril.Proofs.Process.Mt.Refine`):

* `UIsa.Hom.id_comp`, `UIsa.Hom.comp_id`, `UIsa.Hom.comp_assoc`: ISA arrows form a category
  (definitionally). `MemSys.Hom.comp`: memory-system arrows compose, with conjoined side
  conditions; `MemSys.Hom.comp_R`, `id_comp_R`, `comp_id_R` give the relations.
* **`step_sim`**, `reach_sim`: an ISA arrow `u : U ⟶ V` and a memory-system arrow
  `h : M ⟶ N` whose side condition `U`'s plain steps satisfy induce a simulation of
  `MtStep U M P base` by `MtStep V N P base` (each step matched by zero or more steps).
* `fault_sim`: faults are matched by faults; `obs_eq`: related configurations show the same
  observation (exit status and shared state).
* **`safe_pullback`**, `obs_pullback`: fault freedom, and any property of the observation, of
  every configuration the permissive process reaches holds of every configuration the strict
  process reaches.
* `safe_reflect`: the converse direction needs the separate `Reflects` hypotheses.
* **`scTso`** (`MemSys.Hom ScOk sc tso`) and **`tso_safe_sc`**: safety of the TSO process pulls
  back to the SC process, for ISAs whose plain steps satisfy `ScOk`.
* **`solo_safe`**: the single-threaded process is safe when a permissive multithreaded model
  that the one-thread SC process maps into is safe. `Mt/Single` makes the functors explicit
  (`MtModel.solo`, `MtModel.single`, `SoloSc.solo_safe_along`).

The arrows are forward simulations without a stuttering measure, so they transport safety and
reachable observations, not termination or divergence.
-/

@[expose] public section

namespace Silmaril.Process.Mt

variable {γ : Type}

/-! ## Laws -/

theorem UIsa.Hom.id_comp {U V : UIsa γ} (u : UIsa.Hom U V) : (UIsa.Hom.id U).comp u = u := rfl

theorem UIsa.Hom.comp_id {U V : UIsa γ} (u : UIsa.Hom U V) : u.comp (UIsa.Hom.id V) = u := rfl

theorem UIsa.Hom.comp_assoc {U V W X : UIsa γ} (u : UIsa.Hom U V) (v : UIsa.Hom V W)
    (w : UIsa.Hom W X) : (u.comp v).comp w = u.comp (v.comp w) := rfl

theorem MemSys.Hom.comp_user {Ok₁ Ok₂ : PlainCond} {M N O : MemSys} (h₁ : MemSys.Hom Ok₁ M N)
    (h₂ : MemSys.Hom Ok₂ N O) {s o t es m s'} (hr : Relation.Comp h₁.R h₂.R s o)
    (hok : Ok₁ t es (M.view s t) m ∧ Ok₂ t es (M.view s t) m) (hu : M.user t es s m s') :
    ∃ o₁ o', O.user t es o m o₁ ∧ Relation.ReflTransGen O.silent o₁ o' ∧
      Relation.Comp h₁.R h₂.R s' o' :=
  Silmaril.Proofs.Process.Mt.Refine.comp_user h₁ h₂ hr hok hu

theorem MemSys.Hom.comp_silent {Ok₁ Ok₂ : PlainCond} {M N O : MemSys} (h₁ : MemSys.Hom Ok₁ M N)
    (h₂ : MemSys.Hom Ok₂ N O) {s o s'} (hr : Relation.Comp h₁.R h₂.R s o) (hs : M.silent s s') :
    ∃ o', Relation.ReflTransGen O.silent o o' ∧ Relation.Comp h₁.R h₂.R s' o' :=
  Silmaril.Proofs.Process.Mt.Refine.comp_silent h₁ h₂ hr hs

/-- Composition of memory-system arrows (diagrammatic order), with the conjoined side
condition. -/
def MemSys.Hom.comp {Ok₁ Ok₂ : PlainCond} {M N O : MemSys} (h₁ : MemSys.Hom Ok₁ M N)
    (h₂ : MemSys.Hom Ok₂ N O) :
    MemSys.Hom (fun t es m m' => Ok₁ t es m m' ∧ Ok₂ t es m m') M O where
  R := Relation.Comp h₁.R h₂.R
  view := fun ⟨_, r₁, r₂⟩ t => (h₂.view r₂ t).trans (h₁.view r₁ t)
  mem := fun ⟨_, r₁, r₂⟩ => (h₂.mem r₂).trans (h₁.mem r₁)
  synced := fun ⟨_, r₁, r₂⟩ hy => h₂.synced r₂ (h₁.synced r₁ hy)
  put := fun ⟨_, r₁, r₂⟩ m => ⟨_, h₁.put r₁ m, h₂.put r₂ m⟩
  user hr hok hu := MemSys.Hom.comp_user h₁ h₂ hr hok hu
  silent hr hs := MemSys.Hom.comp_silent h₁ h₂ hr hs

theorem MemSys.Hom.comp_R {Ok₁ Ok₂ : PlainCond} {M N O : MemSys} (h₁ : MemSys.Hom Ok₁ M N)
    (h₂ : MemSys.Hom Ok₂ N O) : (h₁.comp h₂).R = Relation.Comp h₁.R h₂.R := rfl

theorem MemSys.Hom.id_comp_R {Ok Ok' : PlainCond} {M N : MemSys} (h : MemSys.Hom Ok M N) :
    ((MemSys.Hom.id Ok' M).comp h).R = h.R := by funext s n; simp [MemSys.Hom.comp_R, Relation.Comp, MemSys.Hom.id]

theorem MemSys.Hom.comp_id_R {Ok Ok' : PlainCond} {M N : MemSys} (h : MemSys.Hom Ok M N) :
    (h.comp (MemSys.Hom.id Ok' N)).R = h.R := by funext s n; simp [MemSys.Hom.comp_R, Relation.Comp, MemSys.Hom.id]

/-! ## The induced simulation -/

section
variable {U V : UIsa γ} {Ok : PlainCond} {M N : MemSys} {P : PrimTable γ} {base : Base γ}
  {u : UIsa.Hom U V} {h : MemSys.Hom Ok M N}

/-- **One step of the strict process is matched by a run of the permissive one.** -/
theorem step_sim (hok : U.PlainOk Ok) {C C' : MtCfg U.St γ M.S} {D : MtCfg V.St γ N.S}
    (hD : CfgRel u h C D) (hs : MtStep U M P base C C') :
    ∃ D', MtReach V N P base D D' ∧ CfgRel u h C' D' :=
  Silmaril.Proofs.Process.Mt.Refine.step_sim hok hD hs

theorem reach_sim (hok : U.PlainOk Ok) {C C' : MtCfg U.St γ M.S} {D : MtCfg V.St γ N.S}
    (hD : CfgRel u h C D) (hr : MtReach U M P base C C') :
    ∃ D', MtReach V N P base D D' ∧ CfgRel u h C' D' :=
  Silmaril.Proofs.Process.Mt.Refine.reach_sim hok hD hr

theorem fault_sim {C : MtCfg U.St γ M.S} {D : MtCfg V.St γ N.S} (hD : CfgRel u h C D)
    (hf : MtFault U M P C) : MtFault V N P D :=
  Silmaril.Proofs.Process.Mt.Refine.fault_sim hD hf

/-- Silent paths of the memory system are process runs (`flush` steps). -/
theorem reach_of_silent {D : MtCfg V.St γ N.S} {n' : N.S}
    (hp : Relation.ReflTransGen N.silent D.ms n') : MtReach V N P base D { D with ms := n' } :=
  Silmaril.Proofs.Process.Mt.Refine.flushes hp

theorem obs_eq {C : MtCfg U.St γ M.S} {D : MtCfg V.St γ N.S} (hD : CfgRel u h C D) :
    D.obs N = C.obs M :=
  Silmaril.Proofs.Process.Mt.Refine.obs_eq hD

/-- **Safety pulls back** from the permissive process to the strict one. -/
theorem safe_pullback (hok : U.PlainOk Ok) {C0 : MtCfg U.St γ M.S} {D0 : MtCfg V.St γ N.S}
    (hD : CfgRel u h C0 D0) (hsafe : ∀ D, MtReach V N P base D0 D → ¬ MtFault V N P D)
    {C : MtCfg U.St γ M.S} (hr : MtReach U M P base C0 C) : ¬ MtFault U M P C :=
  fun hf => let ⟨D, hD', hR⟩ := reach_sim hok hD hr; hsafe D hD' (fault_sim hR hf)

/-- **Reachable observations pull back**: a property of the observation of every reachable
configuration of the permissive process holds of the strict one. -/
theorem obs_pullback (hok : U.PlainOk Ok) {C0 : MtCfg U.St γ M.S} {D0 : MtCfg V.St γ N.S}
    (hD : CfgRel u h C0 D0) {Q : Option Nat × Sh γ → Prop}
    (hQ : ∀ D, MtReach V N P base D0 D → Q (D.obs N))
    {C : MtCfg U.St γ M.S} (hr : MtReach U M P base C0 C) : Q (C.obs M) :=
  let ⟨D, hD', hR⟩ := reach_sim hok hD hr; obs_eq hR ▸ hQ D hD'

end

/-- **Reflection** needs its own hypotheses: under `Reflects`, safety of the strict system gives
safety of the permissive one. -/
theorem safe_reflect {α β : Type} {SA : α → α → Prop} {FA : α → Prop} {SB : β → β → Prop}
    {FB : β → Prop} {Rel : α → β → Prop} (hr : Reflects SA FA SB FB Rel) {a0 : α} {b0 : β}
    (h0 : Rel a0 b0) (hsafe : ∀ a, Relation.ReflTransGen SA a0 a → ¬ FA a)
    {b : β} (hb : Relation.ReflTransGen SB b0 b) : ¬ FB b :=
  Silmaril.Proofs.Process.Mt.Refine.safe_reflect hr h0 hsafe hb

/-! ## SC into TSO -/

/-- Flushing one thread's buffer `L`, the others empty, installs its writes in order. -/
theorem tso_drain (t : Nat) (L : List BufEntry) (m : Memory) :
    Relation.ReflTransGen tso.silent (⟨m, upd (fun _ => []) t L⟩ : TsoS)
      ⟨overlay m L, fun _ => []⟩ :=
  Silmaril.Proofs.Process.Mt.Refine.drain t L m

/-- **x86-TSO simulates SC** with empty buffers, for plain steps satisfying `ScOk`. -/
theorem scTso_user {m0 : Memory} {s : TsoS} {t es} {m s' : Memory} (hr : ScTsoR m0 s)
    (hok : ScOk t es m0 m) (hu : s' = m) :
    ∃ n₁ n', tso.user t es s m n₁ ∧ Relation.ReflTransGen tso.silent n₁ n' ∧ ScTsoR s' n' :=
  Silmaril.Proofs.Process.Mt.Refine.scTso_user hr hok hu

def scTso : MemSys.Hom ScOk sc tso where
  R := ScTsoR
  view := fun ⟨hm, hb⟩ t => by show overlay _ _ = _; rw [hb, hm]; rfl
  mem := fun ⟨hm, _⟩ => hm
  synced := fun ⟨_, hb⟩ _ => hb _
  put := fun ⟨_, hb⟩ _ => ⟨rfl, hb⟩
  user hr hok hu := scTso_user hr hok hu
  silent _ hs := hs.elim

theorem scTso_R : scTso.R = ScTsoR := rfl

/-- The SC process from `C0` and the TSO process from the same configuration with empty store
buffers are related by the identity ISA arrow and `scTso`. -/
theorem cfgRel_scTso {U : UIsa γ} (C : MtCfg U.St γ sc.S) :
    CfgRel (UIsa.Hom.id U) scTso C { C with ms := ⟨C.ms, fun _ => []⟩ } :=
  ⟨Silmaril.Proofs.Process.Mt.Refine.mapTh_id C.th, ⟨rfl, fun _ => rfl⟩, rfl, rfl, rfl, rfl⟩

/-- **Safety of the TSO process pulls back to the SC process**, for an ISA whose plain steps
satisfy `ScOk`. -/
theorem tso_safe_sc {U : UIsa γ} {P : PrimTable γ} {base : Base γ} (hok : U.PlainOk ScOk)
    {C0 : MtCfg U.St γ sc.S}
    (hsafe : ∀ D, MtReach U tso P base { C0 with ms := ⟨C0.ms, fun _ => []⟩ } D → ¬ MtFault U tso P D)
    {C : MtCfg U.St γ sc.S} (hr : MtReach U sc P base C0 C) : ¬ MtFault U sc P C :=
  safe_pullback (u := UIsa.Hom.id U) hok (cfgRel_scTso C0) hsafe hr

/-! ## The single-threaded process -/

/-- **One thread, along an arrow.** Under the one-thread SC condition `SoloRel tid x C` (one thread
`tid`, memory system `sc`, mode bit off, same memory, primitive state, ghost and status), and an
arrow from the SC process to a permissive multithreaded process `D`, safety of `D` gives safety
of the single-threaded process. No `NoThreadSys` hypothesis is needed in this direction. -/
theorem solo_safe {U V : UIsa γ} {Ok : PlainCond} {N : MemSys} {P : PrimTable γ} {base : Base γ}
    {tid : Nat} {u : UIsa.Hom U V} {h : MemSys.Hom Ok sc N} (hok : U.PlainOk Ok)
    {x : SoloCfg U.St γ} {C : MtCfg U.St γ sc.S} {D : MtCfg V.St γ N.S}
    (hR : SoloRel tid x C) (hD : CfgRel u h C D)
    (hsafe : ∀ D', MtReach V N P base D D' → ¬ MtFault V N P D')
    {y : SoloCfg U.St γ} (hy : Relation.ReflTransGen (SoloStep U P base tid) x y) :
    ¬ SoloFault U P tid y := fun hf =>
  let ⟨_, hC', hR'⟩ := reach_solo hR hy; safe_pullback hok hD hsafe hC' ((fault_iff hR').2 hf)

end Silmaril.Process.Mt
