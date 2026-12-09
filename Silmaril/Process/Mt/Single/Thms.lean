module

public import Silmaril.Process.Mt.Single.Defs
public import Silmaril.Process.Mt.Refine.Thms
public import Silmaril.Process.Mt.Thms
public import Silmaril.Process.Mt.Prim.Defs
public import Silmaril.Process.Mt.Csl.Proc.Thms
public import Silmaril.Process.Mt.X86.Acc.Thms
public import Mathlib.CategoryTheory.Functor.Basic
import Silmaril.Proofs.Process.Mt.Single

/-!
# From multithreaded process models to single-threaded processes: results

PROVED (standard axioms; proofs in `Silmaril.Proofs.Process.Mt.Single`):

* **Categories**: `FaultSys` (transition systems with faults, simulations), `IsaCat γ`
  (`UIsa.Hom`), `MtModel γ` (ISA arrow and memory-system arrow), as Mathlib `Category`
  instances; the laws hold (relational composition, `Relation.eq_comp`, `Relation.comp_assoc`).
* **Functors**: `MtModel.isa : MtModel γ ⥤ IsaCat γ`, `IsaCat.solo : IsaCat γ ⥤ FaultSys`
  (the single-threaded process), `MtModel.solo := MtModel.isa ⋙ IsaCat.solo`,
  `MtModel.proc : MtModel γ ⥤ FaultSys` (the multithreaded process, with `Mt/Refine`'s
  `CfgRel`), `MtModel.single : MtModel γ ⥤ FaultSys` (its restriction to singleton executions).
  `MtModel.Hom.ofHom` turns `scTso` into the arrow `MtModel.scTso : ⟨U, sc⟩ ⟶ ⟨U, tso⟩`.
* **The one-thread SC class** (`SoloSc`): `SoloSc.arrow` is its comparison arrow
  `MtModel.solo A ⟶ MtModel.single A` in `FaultSys`; `SoloSc.mt_safe` (single-threaded safety
  gives safety of every reachable configuration of `A`, under `NoThreadSys` along the run),
  `SoloSc.solo_safe` (the converse, with no hypothesis), `SoloSc.obs_reach` (every reachable
  synchronised configuration of `A` shows the observation of a reachable single-threaded
  configuration), `SoloSc.solo_safe_along` (along any model arrow `A ⟶ B`).
* **Instances**: `SoloSc.sc` (every ISA, on `sc`) and **`SoloSc.tso`** (on `tso`, for `ScOk`
  ISAs and `PreRegions` primitive tables), with `PreRegions.table`.
* **x86**: `SoloSc.x86Tso` (`⟨mtX X.withAcc, tso⟩`, from `X86.plainOk_scOk`) and
  **`x86_tso_safe_of_solo`**, for the standard primitives (`PreRegions.table`): no premise on
  the ISA or the primitives is left, only single-threaded safety and `NoThreadSys`.
* **`tso_safe_of_solo`**: a safe single-threaded process (no `clone`/`futex` requested along
  its runs) is safe on one-thread x86-TSO, however its writes are buffered and flushed.
* **Many threads, conditionally**: `csl_reflect` transfers `Csl/Proc`'s thread-modular SC
  adequacy along an arrow `⟨U, sc⟩ ⟶ ⟨V, N⟩` **given** step and fault reflection
  (`Reflects`) for the arrow's `CfgRel`. This is stronger than `Task.drfSc` (drained end
  states only), and for `MtModel.scTso` it is false even for race-free programs. It is not a
  decomposition of `N`'s runs into single-thread runs.
-/

@[expose] public section

namespace Silmaril.Process.Mt

open CategoryTheory

/-! ## Lemmas -/

section
variable {γ : Type} {U V : UIsa γ} {P : PrimTable γ} {base : Base γ} {tid : Nat}

/-- An ISA's plain steps produce its commits. -/
theorem UIsa.commits_ok : U.PlainOk (UIsa.Commits U) := Silmaril.Proofs.Process.Mt.Single.commits_ok

/-- An ISA arrow maps commits to commits. -/
theorem UIsa.Commits.map (u : UIsa.Hom U V) {t es m m'} (h : UIsa.Commits U t es m m') :
    UIsa.Commits V t es m m' := Silmaril.Proofs.Process.Mt.Single.commits_map u h

/-- An ISA arrow maps single-threaded steps to single-threaded steps. -/
theorem soloStep_map (u : UIsa.Hom U V) {x x' : SoloCfg U.St γ}
    (h : SoloStep U P base tid x x') : SoloStep V P base tid (x.map u.f) (x'.map u.f) :=
  Silmaril.Proofs.Process.Mt.Single.solo_map_step u h

/-- An ISA arrow maps single-threaded faults to faults. -/
theorem soloFault_map (u : UIsa.Hom U V) {x : SoloCfg U.St γ} (h : SoloFault U P tid x) :
    SoloFault V P tid (x.map u.f) := Silmaril.Proofs.Process.Mt.Single.solo_map_fault u h

theorem soloGraph_id : (fun (x y : SoloCfg U.St γ) => y = x.map (fun s => s)) = Eq :=
  Silmaril.Proofs.Process.Mt.Single.graph_id

theorem soloGraph_comp {W : UIsa γ} (f : U.St → V.St) (g : V.St → W.St) :
    (fun (x : SoloCfg U.St γ) z => z = x.map (g ∘ f)) =
      Relation.Comp (fun x y => y = x.map f) (fun y z => z = y.map g) :=
  Silmaril.Proofs.Process.Mt.Single.graph_comp f g

/-- Related configurations have the same thread ids. -/
theorem OneThread.of_cfgRel {M N : MemSys} {Ok : PlainCond} {u : UIsa.Hom U V}
    {h : MemSys.Hom Ok M N} {C : MtCfg U.St γ M.S} {D : MtCfg V.St γ N.S} (hD : CfgRel u h C D)
    (h1 : OneThread tid C) : OneThread tid D :=
  Silmaril.Proofs.Process.Mt.Single.oneThread_cfgRel hD h1

/-- Thread tables only grow, so a run ending with one thread is a singleton execution. -/
theorem single_reach {M : MemSys} {D D' : MtCfg U.St γ M.S} (h : MtReach U M P base D D')
    (h1 : OneThread tid D') (h0 : OneThread tid D) :
    Relation.ReflTransGen (MtModel.singleSys P base tid ⟨U, M⟩).step ⟨D, h0⟩ ⟨D', h1⟩ :=
  Silmaril.Proofs.Process.Mt.Single.single_reach h h1 h0

theorem soloRel_obs {x : SoloCfg U.St γ} {C : MtCfg U.St γ sc.S} (hR : SoloRel tid x C) :
    C.obs sc = (x.status, x.sh) := Silmaril.Proofs.Process.Mt.Single.soloRel_obs hR

end

section
variable {γ : Type} {A B C : MtModel γ} {tid : Nat}

theorem proc_id_R : (fun (X Z : MtCfg A.U.St γ A.M.S) =>
    CfgRel (UIsa.Hom.id A.U) (MemSys.Hom.id (UIsa.Commits A.U) A.M) X Z) = Eq :=
  Silmaril.Proofs.Process.Mt.Single.proc_id_R

theorem proc_comp_R (u₁ : UIsa.Hom A.U B.U) (h₁ : MemSys.Hom (UIsa.Commits A.U) A.M B.M)
    (u₂ : UIsa.Hom B.U C.U) (h₂ : MemSys.Hom (UIsa.Commits B.U) B.M C.M)
    (hle : ∀ t es m m', UIsa.Commits A.U t es m m' →
      UIsa.Commits A.U t es m m' ∧ UIsa.Commits B.U t es m m') :
    (fun X Z => CfgRel (u₁.comp u₂) ((h₁.comp h₂).mono hle) X Z) =
      Relation.Comp (CfgRel u₁ h₁) (CfgRel u₂ h₂) :=
  Silmaril.Proofs.Process.Mt.Single.proc_comp_R u₁ h₁ u₂ h₂ hle

theorem single_id_R : (fun (X Z : { C : MtCfg A.U.St γ A.M.S // OneThread tid C }) =>
    CfgRel (UIsa.Hom.id A.U) (MemSys.Hom.id (UIsa.Commits A.U) A.M) X.1 Z.1) = Eq :=
  Silmaril.Proofs.Process.Mt.Single.single_id_R

theorem single_comp_R (u₁ : UIsa.Hom A.U B.U) (h₁ : MemSys.Hom (UIsa.Commits A.U) A.M B.M)
    (u₂ : UIsa.Hom B.U C.U) (h₂ : MemSys.Hom (UIsa.Commits B.U) B.M C.M)
    (hle : ∀ t es m m', UIsa.Commits A.U t es m m' →
      UIsa.Commits A.U t es m m' ∧ UIsa.Commits B.U t es m m') :
    (fun (X : { C : MtCfg A.U.St γ A.M.S // OneThread tid C })
        (Z : { E : MtCfg C.U.St γ C.M.S // OneThread tid E }) =>
      CfgRel (u₁.comp u₂) ((h₁.comp h₂).mono hle) X.1 Z.1) =
      Relation.Comp (fun (X : { C : MtCfg A.U.St γ A.M.S // OneThread tid C })
          (Y : { D : MtCfg B.U.St γ B.M.S // OneThread tid D }) => CfgRel u₁ h₁ X.1 Y.1)
        (fun Y Z => CfgRel u₂ h₂ Y.1 Z.1) :=
  Silmaril.Proofs.Process.Mt.Single.single_comp_R u₁ h₁ u₂ h₂ hle

end

/-! ## The TSO relation -/

section
variable {γ : Type} {U : UIsa γ} {P : PrimTable γ} {base : Base γ} {tid : Nat}

theorem SoloTso.one {x : SoloCfg U.St γ} {D : MtCfg U.St γ tso.S} (h : SoloTso tid x D) :
    OneThread tid D := Silmaril.Proofs.Process.Mt.Single.soloTso_one h

/-- Forward: drain `tid`'s buffer, then simulate the SC step (`scTso`). -/
theorem SoloTso.fwd (hok : U.PlainOk ScOk) {x x' : SoloCfg U.St γ} {D : MtCfg U.St γ tso.S}
    (h : SoloTso tid x D) (hs : SoloStep U P base tid x x') :
    ∃ D', MtReach U tso P base D D' ∧ SoloTso tid x' D' :=
  Silmaril.Proofs.Process.Mt.Single.soloTso_fwd hok h hs

/-- Backward: a flush is matched by no step (it keeps `tid`'s view); a buffered plain step is
matched by the single-threaded step to the memory it produced (`ScOk`); every other step is
matched by itself. -/
theorem SoloTso.bwd (hok : U.PlainOk ScOk) {x : SoloCfg U.St γ} {D D' : MtCfg U.St γ tso.S}
    (h : SoloTso tid x D) (hn : NoThreadSys U tid x) (hs : MtStep U tso P base D D') :
    ∃ x', Relation.ReflTransGen (SoloStep U P base tid) x x' ∧ SoloTso tid x' D' :=
  Silmaril.Proofs.Process.Mt.Single.soloTso_bwd hok h hn hs

/-- Faults agree: `stop` is read on `tid`'s view, primitive preconditions on the mapping list. -/
theorem SoloTso.fault (hP : PreRegions P) {x : SoloCfg U.St γ} {D : MtCfg U.St γ tso.S}
    (h : SoloTso tid x D) : MtFault U tso P D ↔ SoloFault U P tid x :=
  Silmaril.Proofs.Process.Mt.Single.soloTso_fault hP h

theorem SoloTso.view {x : SoloCfg U.St γ} {D : MtCfg U.St γ tso.S} (h : SoloTso tid x D) :
    tso.view D.ms tid = x.mem ∧ D.g = x.g ∧ D.status = x.status :=
  Silmaril.Proofs.Process.Mt.Single.soloTso_view h

/-- With `tid`'s buffer drained, the backing memory is the single-threaded memory. -/
theorem SoloTso.obs {x : SoloCfg U.St γ} {D : MtCfg U.St γ tso.S} (h : SoloTso tid x D)
    (hy : tso.synced D.ms tid) : D.obs tso = (x.status, x.sh) :=
  Silmaril.Proofs.Process.Mt.Single.soloTso_obs h hy

end

/-! ## Transition systems -/

namespace FaultSys

/-- The identity simulation. -/
def Hom.id (A : FaultSys) : FaultSys.Hom A A where
  R := Eq
  sim {_ a' _} h hs := ⟨a', .single (h ▸ hs), rfl⟩
  fault h hf := h ▸ hf

theorem Hom.reach {A B : FaultSys} (f : FaultSys.Hom A B) {a a' : A.S} {b : B.S} (hr : f.R a b)
    (h : Relation.ReflTransGen A.step a a') :
    ∃ b', Relation.ReflTransGen B.step b b' ∧ f.R a' b' :=
  Silmaril.Proofs.Process.Mt.Single.reach f hr h

/-- Composition of simulations (diagrammatic order): relational composition. -/
def Hom.comp {A B C : FaultSys} (f : FaultSys.Hom A B) (g : FaultSys.Hom B C) :
    FaultSys.Hom A C where
  R := Relation.Comp f.R g.R
  sim := fun ⟨_, h₁, h₂⟩ hs =>
    let ⟨_, hb, h₁'⟩ := f.sim h₁ hs
    let ⟨c', hc, h₂'⟩ := g.reach h₂ hb
    ⟨c', hc, _, h₁', h₂'⟩
  fault := fun ⟨_, h₁, h₂⟩ hf => g.fault h₂ (f.fault h₁ hf)

theorem Hom.ext {A B : FaultSys} {f g : FaultSys.Hom A B} (h : f.R = g.R) : f = g :=
  Silmaril.Proofs.Process.Mt.Single.sysHom_ext h

instance : Category FaultSys where
  Hom := FaultSys.Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := Hom.ext Relation.eq_comp
  comp_id _ := Hom.ext Relation.comp_eq
  assoc _ _ _ := Hom.ext Relation.comp_assoc

@[simp] theorem id_R (A : FaultSys) : (𝟙 A : FaultSys.Hom A A).R = Eq := rfl

@[simp] theorem comp_R {A B C : FaultSys} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g : FaultSys.Hom A C).R = Relation.Comp (FaultSys.Hom.R f) (FaultSys.Hom.R g) := rfl

end FaultSys

/-! ## User ISAs -/

instance (γ : Type) : Category (IsaCat γ) where
  Hom U V := UIsa.Hom (γ := γ) U V
  id U := UIsa.Hom.id U
  comp u v := UIsa.Hom.comp u v
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-! ## Multithreaded process models -/

variable {γ : Type}

/-- The identity arrow of models. -/
def MtModel.Hom.id (A : MtModel γ) : MtModel.Hom A A :=
  ⟨UIsa.Hom.id A.U, MemSys.Hom.id _ A.M⟩

/-- Composition of model arrows (diagrammatic order). The second memory arrow's side condition
holds for the first ISA's commits, since the ISA arrow maps them to the second ISA's. -/
def MtModel.Hom.comp {A B C : MtModel γ} (f : MtModel.Hom A B) (g : MtModel.Hom B C) :
    MtModel.Hom A C :=
  ⟨f.u.comp g.u, (f.h.comp g.h).mono fun _ _ _ _ hc =>
    ⟨hc, UIsa.Commits.map f.u hc⟩⟩

theorem MtModel.Hom.ext {A B : MtModel γ} {f g : MtModel.Hom A B} (hu : f.u = g.u)
    (hh : f.h.R = g.h.R) : f = g :=
  Silmaril.Proofs.Process.Mt.Single.modelHom_ext hu hh

instance : Category (MtModel γ) where
  Hom := MtModel.Hom
  id := MtModel.Hom.id
  comp := MtModel.Hom.comp
  id_comp _ := MtModel.Hom.ext rfl Relation.eq_comp
  comp_id _ := MtModel.Hom.ext rfl Relation.comp_eq
  assoc _ _ _ := MtModel.Hom.ext rfl Relation.comp_assoc

/-- A model arrow from an ISA arrow and a memory-system arrow whose side condition the source
ISA's plain steps satisfy. -/
def MtModel.Hom.ofHom {A B : MtModel γ} {Ok : PlainCond} (u : UIsa.Hom A.U B.U)
    (h : MemSys.Hom Ok A.M B.M) (hok : A.U.PlainOk Ok) : A ⟶ B :=
  ⟨u, h.mono fun _ _ _ _ ⟨_, _, _, hs⟩ => hok _ _ _ _ _ _ _ hs⟩

/-- **SC into TSO** as an arrow of models, for an ISA whose plain steps satisfy `ScOk`. -/
def MtModel.scTso {U : UIsa γ} (hok : U.PlainOk ScOk) :
    (⟨U, sc⟩ : MtModel γ) ⟶ (⟨U, tso⟩ : MtModel γ) :=
  MtModel.Hom.ofHom (UIsa.Hom.id U) _root_.Silmaril.Process.Mt.scTso hok

/-! ## The functors -/

section
variable (P : PrimTable γ) (base : Base γ) (tid : Nat)

/-- Forget the memory system. -/
def MtModel.isa : MtModel γ ⥤ IsaCat γ where
  obj A := A.U
  map f := f.u
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The simulation of single-threaded processes induced by an ISA arrow (renaming). -/
def IsaCat.soloHom {U V : UIsa γ} (u : UIsa.Hom U V) :
    FaultSys.Hom (soloSys P base tid U) (soloSys P base tid V) where
  R x y := y = x.map u.f
  sim {_ x' _} h hs := ⟨x'.map u.f, .single (h ▸ soloStep_map u hs), rfl⟩
  fault h hf := h ▸ soloFault_map u hf

/-- **The single-threaded process, as a functor of the ISA.** -/
def IsaCat.solo : IsaCat γ ⥤ FaultSys where
  obj U := soloSys P base tid U
  map u := IsaCat.soloHom P base tid u
  map_id _ := FaultSys.Hom.ext soloGraph_id
  map_comp u v := FaultSys.Hom.ext (soloGraph_comp u.f v.f)

/-- **The single-threaded process of a model**, factoring through its ISA. -/
def MtModel.solo : MtModel γ ⥤ FaultSys := MtModel.isa ⋙ IsaCat.solo P base tid

/-- The simulation of multithreaded processes induced by a model arrow (`Mt/Refine`). -/
def MtModel.procHom {A B : MtModel γ} (f : A ⟶ B) :
    FaultSys.Hom (A.procSys P base) (B.procSys P base) where
  R := CfgRel f.u f.h
  sim h hs := step_sim UIsa.commits_ok h hs
  fault h hf := fault_sim h hf

/-- **The multithreaded process, as a functor of the model.** -/
def MtModel.proc : MtModel γ ⥤ FaultSys where
  obj A := A.procSys P base
  map f := MtModel.procHom P base f
  map_id _ := FaultSys.Hom.ext proc_id_R
  map_comp f g := FaultSys.Hom.ext <|
    proc_comp_R f.u f.h g.u g.h fun _ _ _ _ hc => ⟨hc, UIsa.Commits.map f.u hc⟩

/-- The simulation of singleton executions induced by a model arrow. -/
def MtModel.singleHom {A B : MtModel γ} (f : A ⟶ B) :
    FaultSys.Hom (A.singleSys P base tid) (B.singleSys P base tid) where
  R C D := CfgRel f.u f.h C.1 D.1
  sim {_ C' D} h hs :=
    let ⟨D', hr, h'⟩ := step_sim UIsa.commits_ok h hs
    ⟨⟨D', OneThread.of_cfgRel h' C'.2⟩,
      single_reach hr _ D.2, h'⟩
  fault h hf := fault_sim h hf

/-- **The restriction to singleton executions, as a functor of the model.** -/
def MtModel.single : MtModel γ ⥤ FaultSys where
  obj A := A.singleSys P base tid
  map f := MtModel.singleHom P base tid f
  map_id _ := FaultSys.Hom.ext single_id_R
  map_comp f g := FaultSys.Hom.ext <|
    single_comp_R f.u f.h g.u g.h fun _ _ _ _ hc => ⟨hc, UIsa.Commits.map f.u hc⟩

end

/-! ## The one-thread SC class -/

namespace SoloSc

variable {P : PrimTable γ} {base : Base γ} {tid : Nat} {A : MtModel γ}

/-- The comparison simulation: the single-threaded process of `A`'s ISA is simulated by `A`'s
singleton executions. -/
def toHom (S : SoloSc P base tid A) :
    FaultSys.Hom (soloSys P base tid A.U) (A.singleSys P base tid) where
  R x C := S.R x C.1
  sim {_ _ C} h hs :=
    let ⟨C', hr, h'⟩ := S.fwd h hs
    ⟨⟨C', S.one h'⟩, single_reach hr _ C.2, h'⟩
  fault h hf := (S.fault h).2 hf

/-- **The comparison arrow** `MtModel.solo A ⟶ MtModel.single A` in `FaultSys`. -/
def arrow (S : SoloSc P base tid A) :
    (MtModel.solo P base tid).obj A ⟶ (MtModel.single P base tid).obj A :=
  show FaultSys.Hom (soloSys P base tid A.U) (A.singleSys P base tid) from S.toHom

/-- **Single-threaded safety gives safety of the model**, from a related start, as long as no
reachable single-threaded state requests `clone` or `futex`. -/
theorem mt_safe (S : SoloSc P base tid A) {x : SoloCfg A.U.St γ} {C : MtCfg A.U.St γ A.M.S}
    (hR : S.R x C)
    (hn : ∀ y, Relation.ReflTransGen (SoloStep A.U P base tid) x y → NoThreadSys A.U tid y)
    (hsafe : ∀ y, Relation.ReflTransGen (SoloStep A.U P base tid) x y →
      ¬ SoloFault A.U P tid y)
    {C' : MtCfg A.U.St γ A.M.S} (h : MtReach A.U A.M P base C C') : ¬ MtFault A.U A.M P C' :=
  fun hf => let ⟨y, hy, hR'⟩ := Silmaril.Proofs.Process.Mt.Single.soloSc_bwd S hR hn h
    hsafe y hy ((S.fault hR').1 hf)

/-- **Safety of the model gives single-threaded safety**, with no hypothesis. -/
theorem solo_safe (S : SoloSc P base tid A) {x : SoloCfg A.U.St γ} {C : MtCfg A.U.St γ A.M.S}
    (hR : S.R x C) (hsafe : ∀ C', MtReach A.U A.M P base C C' → ¬ MtFault A.U A.M P C')
    {y : SoloCfg A.U.St γ} (h : Relation.ReflTransGen (SoloStep A.U P base tid) x y) :
    ¬ SoloFault A.U P tid y :=
  fun hf => let ⟨C', hC, hR'⟩ := Silmaril.Proofs.Process.Mt.Single.soloSc_fwd S hR h
    hsafe C' hC ((S.fault hR').2 hf)

/-- **Observations**: every reachable configuration of the model in which `tid` is
synchronised shows the observation of a reachable single-threaded configuration. -/
theorem obs_reach (S : SoloSc P base tid A) {x : SoloCfg A.U.St γ} {C : MtCfg A.U.St γ A.M.S}
    (hR : S.R x C)
    (hn : ∀ y, Relation.ReflTransGen (SoloStep A.U P base tid) x y → NoThreadSys A.U tid y)
    {C' : MtCfg A.U.St γ A.M.S} (h : MtReach A.U A.M P base C C') (hy : A.M.synced C'.ms tid) :
    ∃ y, Relation.ReflTransGen (SoloStep A.U P base tid) x y ∧ C'.obs A.M = (y.status, y.sh) :=
  let ⟨y, hxy, hR'⟩ := Silmaril.Proofs.Process.Mt.Single.soloSc_bwd S hR hn h
  ⟨y, hxy, S.obs hR' hy⟩

/-- **Along a model arrow** `f : A ⟶ B`: safety of `B`'s process gives single-threaded safety
for `A`'s ISA. (`Mt/Refine`'s `solo_safe` is the case `A = ⟨U, sc⟩`.) -/
theorem solo_safe_along (S : SoloSc P base tid A) {B : MtModel γ} (f : A ⟶ B)
    {x : SoloCfg A.U.St γ} {C : MtCfg A.U.St γ A.M.S} {D : MtCfg B.U.St γ B.M.S}
    (hR : S.R x C) (hD : CfgRel f.u f.h C D)
    (hsafe : ∀ D', MtReach B.U B.M P base D D' → ¬ MtFault B.U B.M P D')
    {y : SoloCfg A.U.St γ} (h : Relation.ReflTransGen (SoloStep A.U P base tid) x y) :
    ¬ SoloFault A.U P tid y :=
  S.solo_safe hR (fun _ hC => safe_pullback UIsa.commits_ok hD hsafe hC) h

/-- **The SC instance**, for every ISA. -/
def sc (U : UIsa γ) : SoloSc P base tid ⟨U, Mt.sc⟩ where
  R := SoloRel tid
  one hR := hR.2.2.2.2.2.1
  fwd hR hs := let ⟨C', h, h'⟩ := solo_step hR hs; ⟨C', .single h, h'⟩
  bwd hR hn hs := let ⟨x', h, h'⟩ := step_solo hR hn hs; ⟨x', .single h, h'⟩
  fault hR := fault_iff hR
  view hR := ⟨hR.1, hR.2.2.1, hR.2.2.2.2.1⟩
  obs hR _ := soloRel_obs hR

/-- **The TSO instance**, for ISAs whose plain steps have exact write sets and keep the mapping
list (`ScOk`), and primitives whose preconditions read only the mapping list (`PreRegions`). -/
def tso {U : UIsa γ} (hok : U.PlainOk ScOk) (hP : PreRegions P) :
    SoloSc P base tid ⟨U, Mt.tso⟩ where
  R := SoloTso tid
  one := SoloTso.one
  fwd := SoloTso.fwd hok
  bwd := SoloTso.bwd hok
  fault := SoloTso.fault hP
  view := SoloTso.view
  obs := SoloTso.obs

theorem sc_mem (U : UIsa γ) : SoloScClass P base tid ⟨U, Mt.sc⟩ := ⟨SoloSc.sc U⟩

theorem tso_mem {U : UIsa γ} (hok : U.PlainOk ScOk) (hP : PreRegions P) :
    SoloScClass P base tid ⟨U, Mt.tso⟩ := ⟨SoloSc.tso hok hP⟩

end SoloSc

/-- The standard primitive table reads memory only through the mapping list. -/
theorem PreRegions.table : PreRegions (Prim.table (γ := γ)) :=
  Silmaril.Proofs.Process.Mt.Single.table_preRegions

/-- The initial one-thread TSO process (empty buffers) is related to its single-threaded
process. -/
theorem soloTso_init {U : UIsa γ} {tid : Nat} {s : U.St} {m : Memory} {g : γ} :
    SoloTso tid ⟨s, m, {}, g, none⟩ (MtCfg.init (S := tso.S) tid s ⟨m, fun _ => []⟩ g) :=
  ⟨_, soloRel_init, rfl, fun _ _ => rfl⟩

/-- **One-thread x86-TSO is invisible**: if the single-threaded process from `s` never faults and
never requests `clone` or `futex`, the one-thread TSO process from `s` never faults, for an ISA
with exact write sets (`ScOk`) and primitives whose preconditions read only the mapping list. -/
theorem tso_safe_of_solo {U : UIsa γ} {P : PrimTable γ} {base : Base γ} {tid : Nat}
    (hok : U.PlainOk ScOk) (hP : PreRegions P) {s : U.St} {m : Memory} {g : γ}
    (hn : ∀ y, Relation.ReflTransGen (SoloStep U P base tid) ⟨s, m, {}, g, none⟩ y →
      NoThreadSys U tid y)
    (hsafe : ∀ y, Relation.ReflTransGen (SoloStep U P base tid) ⟨s, m, {}, g, none⟩ y →
      ¬ SoloFault U P tid y)
    {D : MtCfg U.St γ tso.S}
    (h : MtReach U tso P base (MtCfg.init tid s ⟨m, fun _ => []⟩ g) D) : ¬ MtFault U tso P D :=
  (SoloSc.tso (base := base) hok hP).mt_safe soloTso_init hn hsafe h

/-! ## The x86 instance -/

/-- **The x86 ISA with extracted access lists is in the one-thread SC class on TSO**, for every
environment and every primitive table whose preconditions read only the mapping list. -/
def SoloSc.x86Tso (X : X86.Env γ) {P : PrimTable γ} {base : Base γ} {tid : Nat}
    (hP : PreRegions P) : SoloSc P base tid ⟨X86.mtX X.withAcc, Mt.tso⟩ :=
  SoloSc.tso (X86.plainOk_scOk X) hP

/-- **One-thread x86-TSO is invisible, for the standard primitives**: a single-threaded x86
process (access lists `X.withAcc`, primitives `Prim.table`) that never faults and never requests
`clone` or `futex` has a fault-free one-thread TSO process. -/
theorem x86_tso_safe_of_solo (X : X86.Env γ) {base : Base γ} {tid : Nat}
    {s : (X86.mtX X.withAcc).St} {m : Memory} {g : γ}
    (hn : ∀ y, Relation.ReflTransGen (SoloStep (X86.mtX X.withAcc) Prim.table base tid)
      ⟨s, m, {}, g, none⟩ y → NoThreadSys (X86.mtX X.withAcc) tid y)
    (hsafe : ∀ y, Relation.ReflTransGen (SoloStep (X86.mtX X.withAcc) Prim.table base tid)
      ⟨s, m, {}, g, none⟩ y → ¬ SoloFault (X86.mtX X.withAcc) Prim.table tid y)
    {D : MtCfg (X86.mtX X.withAcc).St γ tso.S}
    (h : MtReach (X86.mtX X.withAcc) tso Prim.table base (MtCfg.init tid s ⟨m, fun _ => []⟩ g) D) :
    ¬ MtFault (X86.mtX X.withAcc) tso Prim.table D :=
  tso_safe_of_solo (X86.plainOk_scOk X) PreRegions.table hn hsafe h

/-! ## Many threads: conditional on reflection -/

open Silmaril.Process.Mt.Csl.Proc in
/-- **Thread-modular SC adequacy, carried along an arrow by reflection.** `Csl/Proc`'s global
invariant proves the SC process from `C₀` safe; **given** the reflection hypotheses for the
arrow's configuration relation (every step and fault of the permissive process comes from the
SC process), the permissive process from a related `D₀` is safe. Nothing here proves the
reflection hypotheses. They are per-configuration step and fault matching for the given
relation, stronger than `Task.drfSc` (which recovers only drained end states). For
`MtModel.scTso` they fail even for race-free programs (`ScTsoR` needs empty buffers); a TSO
transfer needs a relation that installs buffered writes. -/
theorem csl_reflect {U V : UIsa γ} {N : MemSys} {P : PrimTable γ} {base : Base γ}
    (f : (⟨U, sc⟩ : MtModel γ) ⟶ ⟨V, N⟩)
    (hr : Reflects (MtStep U sc P base) (MtFault U sc P) (MtStep V N P base) (MtFault V N P)
      (CfgRel f.u f.h))
    {I : Csl.HProp Loc (Val γ)} {Q : Nat → TRec U.St → Csl.Heap Loc (Val γ) → Prop}
    {C₀ : MtCfg U.St γ sc.S} {hs : Nat → Csl.Heap Loc (Val γ)} {hI : Csl.Heap Loc (Val γ)}
    (g : Csl.GInv (procT U P base) I Q (enc P base C₀) hs hI)
    {D₀ D : MtCfg V.St γ N.S} (h0 : CfgRel f.u f.h C₀ D₀) (hD : MtReach V N P base D₀ D) :
    ¬ MtFault V N P D :=
  safe_reflect hr h0 (fun _ hC => (mt_adequacy g hC).1) hD

end Silmaril.Process.Mt
