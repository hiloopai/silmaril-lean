module

public import Silmaril.Process.Mt.Ub.Defs
public import Silmaril.Process.Mt.Refine.Thms
public import Silmaril.Prelude.UB.Thms
public import Mathlib.CategoryTheory.Functor.FullyFaithful
import Silmaril.Proofs.Process.Mt.Ub

/-!
# Explicit undefined behaviour for multithreaded process models: results

PROVED (standard axioms; proofs in `Silmaril.Proofs.Process.Mt.Ub`).

## The categories and the embedding

* `FSys.Hom.comp`, `USys.Hom.comp` and the laws (`id_comp`, `comp_id`, `assoc`, as equalities
  of arrows, with `Hom.ext`: an arrow is determined by its relation). `FModel` and `UModel` are
  Mathlib categories.
* **`embed : FModel ⥤ UModel`** (`FSys.toU` on objects, `FSys.Hom.toU` on arrows) is a functor,
  **faithful** and **full** (`embed_faithful`, `embed_full`): an arrow between embedded systems
  is exactly an arrow of the ordinary systems. **No invented UB**: an embedded system has no UB
  (`toU_ub`), and an explicit system maps into an embedded one only where it has no UB
  (`no_ub_of_hom_toU`).
* `eraseF : UModel ⥤ FModel` (UB as fault) is a faithful functor with `erase (toU S) = S`
  (`erase_toU`), and it is **not full** (`eraseF_not_full`): an ordinary arrow may send a UB
  state to a fault, which no explicit arrow does.
* Arrows preserve faults and UB forward and do not reflect them; safety (`USys.Safe`: no
  reachable fault or UB) pulls back (`USys.Hom.safe_pullback`).

## Weakest preconditions

* `twp_iff_pre`, `lwp_iff_pre`: **the WP equations** (`Twp`, `Lwp` are fixpoints of `Pre`);
  `twp_least`, `lwp_greatest`: least and greatest; `twp_mono`, `lwp_mono` in the postcondition;
  `twp_lwp`: total implies liberal.
* **`lwp_iff_runs`**: the liberal WP is exactly "every run, until it reaches `Q`, has no UB and
  each state is in `Q` or is fault-free with a successor". **`twp_iff`**: the total WP is that
  plus well-foundedness of the runs until `Q` (termination).
* `twp_ub`, `lwp_ub`: a UB state satisfies neither. `not_twp_stuck`: a stuck state outside `Q`
  does not satisfy the total WP; `smust_stuck`: it does satisfy `SMust` (vacuously).
  `twp_smust` and `smust_twp` relate `FSys.Twp` and `SMust`, with the progress side condition.
* **Embedding agreement**: `twp_toU`, `lwp_toU` (the UB-excluding WP of an embedded system is its
  ordinary WP). **Erasure**: `twp_erase`, `lwp_erase` (the UB-excluding WP is the ordinary WP of
  the erasure for the postcondition `Q ∧ ¬ ub`); `safe_iff_erase`.
* **Transport** (`twp_pullback`, `lwp_pullback`): along an arrow `S ⟶ T` that is **lock-step**
  (`Lock`), with progress reflected (`T` can step ⇒ `S` can step) and the target reflected
  (`QT b ⇒ QS a`), a WP of `T` gives one of `S`. Without lock-step it fails:
  `twp_stutter_counterexample` (a stuttering arrow from a self-loop to a terminating system).
* **Chaos is a separate interpretation**: `chaos_ub_step` (a UB state may step anywhere) and
  `chaos_lwp_not_ub_free` (the chaos system's liberal WP holds at a UB state where the explicit
  UB-excluding WP fails).

## Multithreaded processes

* **`mtStep_erase`**, **`mtFault_erase`**, **`mtUSys_erase`**: the existing process model of the
  erased ISA (UB as `stop`) has exactly the explicit model's steps, and its faults are the
  explicit faults or UB. So `safe_erase`: UB-excluding safety of the explicit process is ordinary
  safety of the erased process, and `twp_mt_erase`: the UB-excluding WP is the erased process's
  ordinary WP for `Q ∧ ¬ MtUB`.
* `erase_forgets`: erasure is not injective (an ISA with UB and one with a genuine fault have the
  same erasure).
* **`mtUSys_toU`**, `toU_erase`, `twp_mt_toU`, `reach_mt_toU`: the embedded process is the
  ordinary one (same steps, faults, exit statuses, observations), with no UB.
* **`mtHom`**: an explicit ISA arrow (`UIsaU.Hom`) and a memory-system arrow (`MemSys.Hom`) whose
  side condition the ISA's plain steps satisfy induce an arrow of explicit process systems along
  `CfgRel` (steps by `step_sim`, faults by `fault_sim`, UB by `ub_sim`).
* `UOutU.isUB_toUB`: the reason-forgetting reading in `Prelude/UB`'s tag recognises exactly UB.

## Open

* No lock-step instance for process arrows is proved here: `step_sim` matches a step with a run
  (a TSO commit and flushes), so WP transport along `scTso` needs a stuttering measure.
* Total-WP transport along stuttering arrows (a well-founded stutter measure, as in stuttering
  bisimulation) is not stated.
-/

@[expose] public section

namespace Silmaril.Process.Mt

open CategoryTheory

section
variable {α β δ ε : Type}

/-! ## Arrows: composition and laws -/

theorem FSys.Hom.reach {S : FSys α} {T : FSys β} (h : FSys.Hom S T) {a a' : α} {b : β}
    (r : h.R a b) (hr : S.Reach a a') : ∃ b', T.Reach b b' ∧ h.R a' b' :=
  Silmaril.Proofs.Process.Mt.Ub.reach h r hr

/-- Composition (diagrammatic order). -/
def FSys.Hom.comp {S : FSys α} {T : FSys β} {V : FSys δ} (h₁ : FSys.Hom S T)
    (h₂ : FSys.Hom T V) : FSys.Hom S V where
  R := Relation.Comp h₁.R h₂.R
  step := fun ⟨_, r₁, r₂⟩ hs =>
    let ⟨_, hb, r₁'⟩ := h₁.step r₁ hs
    let ⟨c', hc, r₂'⟩ := h₂.reach r₂ hb
    ⟨c', hc, _, r₁', r₂'⟩
  fault := fun ⟨_, r₁, r₂⟩ hf => h₂.fault r₂ (h₁.fault r₁ hf)

/-- Composition (diagrammatic order). -/
def USys.Hom.comp {S : USys α} {T : USys β} {V : USys δ} (h₁ : USys.Hom S T)
    (h₂ : USys.Hom T V) : USys.Hom S V :=
  { h₁.toHom.comp h₂.toHom with ub := fun ⟨_, r₁, r₂⟩ hu => h₂.ub r₂ (h₁.ub r₁ hu) }

theorem FSys.Hom.ext {S : FSys α} {T : FSys β} {h h' : FSys.Hom S T} (e : h.R = h'.R) :
    h = h' :=
  Silmaril.Proofs.Process.Mt.Ub.fhom_ext e

theorem USys.Hom.ext {S : USys α} {T : USys β} {h h' : USys.Hom S T} (e : h.R = h'.R) :
    h = h' :=
  Silmaril.Proofs.Process.Mt.Ub.uhom_ext e

theorem FSys.Hom.id_comp {S : FSys α} {T : FSys β} (h : FSys.Hom S T) :
    (FSys.Hom.id S).comp h = h :=
  FSys.Hom.ext Silmaril.Proofs.Process.Mt.Ub.comp_eq_left

theorem FSys.Hom.comp_id {S : FSys α} {T : FSys β} (h : FSys.Hom S T) :
    h.comp (FSys.Hom.id T) = h :=
  FSys.Hom.ext Silmaril.Proofs.Process.Mt.Ub.comp_eq_right

theorem FSys.Hom.assoc {S : FSys α} {T : FSys β} {V : FSys δ} {W : FSys ε} (h₁ : FSys.Hom S T)
    (h₂ : FSys.Hom T V) (h₃ : FSys.Hom V W) : (h₁.comp h₂).comp h₃ = h₁.comp (h₂.comp h₃) :=
  FSys.Hom.ext Silmaril.Proofs.Process.Mt.Ub.comp_assoc

theorem USys.Hom.id_comp {S : USys α} {T : USys β} (h : USys.Hom S T) :
    (USys.Hom.id S).comp h = h :=
  USys.Hom.ext Silmaril.Proofs.Process.Mt.Ub.comp_eq_left

theorem USys.Hom.comp_id {S : USys α} {T : USys β} (h : USys.Hom S T) :
    h.comp (USys.Hom.id T) = h :=
  USys.Hom.ext Silmaril.Proofs.Process.Mt.Ub.comp_eq_right

theorem USys.Hom.assoc {S : USys α} {T : USys β} {V : USys δ} {W : USys ε} (h₁ : USys.Hom S T)
    (h₂ : USys.Hom T V) (h₃ : USys.Hom V W) : (h₁.comp h₂).comp h₃ = h₁.comp (h₂.comp h₃) :=
  USys.Hom.ext Silmaril.Proofs.Process.Mt.Ub.comp_assoc

/-! ## No invented UB; safety pulls back -/

theorem toU_ub {S : FSys α} {a : α} : ¬ S.toU.ub a := id

/-- An explicit system maps into an embedded one only at states without UB. -/
theorem no_ub_of_hom_toU {S : USys α} {T : FSys β} (h : USys.Hom S T.toU) {a : α} {b : β}
    (r : h.R a b) : ¬ S.ub a := fun hu => h.ub r hu

theorem erase_toU {S : FSys α} : S.toU.erase = S := Silmaril.Proofs.Process.Mt.Ub.erase_toU

theorem safe_iff_erase {S : USys α} {a : α} :
    S.Safe a ↔ ∀ b, S.Reach a b → ¬ S.erase.fault b :=
  Silmaril.Proofs.Process.Mt.Ub.safe_iff_erase

/-- **Safety and UB freedom pull back** along an arrow. -/
theorem USys.Hom.safe_pullback {S : USys α} {T : USys β} (h : USys.Hom S T) {a : α} {b : β}
    (r : h.R a b) (hs : T.Safe b) : S.Safe a := fun _ ha' =>
  let ⟨b', hb', r'⟩ := h.reach r ha'
  ⟨fun hf => (hs b' hb').1 (h.fault r' hf), fun hu => (hs b' hb').2 (h.ub r' hu)⟩

/-! ## Weakest preconditions -/

theorem twp_iff_pre {S : USys α} {Q : α → Prop} {a : α} : S.Twp Q a ↔ S.Pre Q (S.Twp Q) a :=
  Silmaril.Proofs.Process.Mt.Ub.twp_iff_pre

theorem twp_least {S : USys α} {Q X : α → Prop} (hX : ∀ a, S.Pre Q X a → X a) {a : α}
    (h : S.Twp Q a) : X a :=
  Silmaril.Proofs.Process.Mt.Ub.twp_least hX h

theorem lwp_iff_pre {S : USys α} {Q : α → Prop} {a : α} : S.Lwp Q a ↔ S.Pre Q (S.Lwp Q) a :=
  Silmaril.Proofs.Process.Mt.Ub.lwp_iff_pre

theorem lwp_greatest {S : USys α} {Q X : α → Prop} (hX : ∀ a, X a → S.Pre Q X a) {a : α}
    (ha : X a) : S.Lwp Q a :=
  ⟨X, ha, hX⟩

theorem twp_mono {S : USys α} {Q Q' : α → Prop} (hQ : ∀ a, Q a → Q' a) {a : α}
    (h : S.Twp Q a) : S.Twp Q' a :=
  Silmaril.Proofs.Process.Mt.Ub.twp_mono hQ h

theorem lwp_mono {S : USys α} {Q Q' : α → Prop} (hQ : ∀ a, Q a → Q' a) {a : α}
    (h : S.Lwp Q a) : S.Lwp Q' a :=
  let ⟨I, hI, hc⟩ := h
  ⟨I, hI, fun b hb => Silmaril.Proofs.Process.Mt.Ub.pre_mono hQ (fun _ h => h) (hc b hb)⟩

theorem twp_lwp {S : USys α} {Q : α → Prop} {a : α} (h : S.Twp Q a) : S.Lwp Q a :=
  ⟨S.Twp Q, h, fun _ hb => twp_iff_pre.1 hb⟩

/-- **The liberal WP, semantically**: weakest among preconditions guaranteeing that every run,
until it reaches `Q`, has no UB, and at each state is in `Q` or fault-free with a successor. -/
theorem lwp_iff_runs {S : USys α} {Q : α → Prop} {a : α} :
    S.Lwp Q a ↔ ∀ b, Relation.ReflTransGen (S.QStep Q) a b →
      ¬ S.ub b ∧ (Q b ∨ (¬ S.fault b ∧ S.Prog b)) :=
  Silmaril.Proofs.Process.Mt.Ub.lwp_iff_runs

/-- **The total WP, semantically**: the liberal WP and termination of the runs until `Q`. -/
theorem twp_iff {S : USys α} {Q : α → Prop} {a : α} :
    S.Twp Q a ↔ S.Lwp Q a ∧ Acc (fun y x => S.QStep Q x y) a :=
  Silmaril.Proofs.Process.Mt.Ub.twp_iff

theorem twp_ub {S : USys α} {Q : α → Prop} {a : α} (hu : S.ub a) : ¬ S.Twp Q a :=
  fun h => (twp_iff_pre.1 h).1 hu

theorem lwp_ub {S : USys α} {Q : α → Prop} {a : α} (hu : S.ub a) : ¬ S.Lwp Q a :=
  fun h => (lwp_iff_pre.1 h).1 hu

/-- A stuck state outside `Q` does not satisfy the total WP. -/
theorem not_twp_stuck {S : FSys α} {Q : α → Prop} {a : α} (hs : ∀ b, ¬ S.step a b)
    (hq : ¬ Q a) : ¬ S.Twp Q a :=
  Silmaril.Proofs.Process.Mt.Ub.not_twp_stuck hs hq

/-- The existing `SMust` holds vacuously at a stuck, fault-free state. -/
theorem smust_stuck {S : FSys α} {Q : α → Prop} {a : α} (hs : ∀ b, ¬ S.step a b)
    (hf : ¬ S.fault a) : SMust S.step S.fault Q a :=
  .step hf fun b hb => (hs b hb).elim

theorem twp_smust {S : FSys α} {Q : α → Prop} {a : α} (h : S.Twp Q a) :
    SMust S.step S.fault Q a :=
  Silmaril.Proofs.Process.Mt.Ub.twp_smust h

/-- `SMust` gives the total WP when no reachable fault-free state outside `Q` is stuck. -/
theorem smust_twp {S : FSys α} {Q : α → Prop} {a : α} (h : SMust S.step S.fault Q a)
    (hp : ∀ b, S.Reach a b → ¬ Q b → ¬ S.fault b → S.Prog b) : S.Twp Q a :=
  Silmaril.Proofs.Process.Mt.Ub.smust_twp h hp

/-- **Embedding agreement** for the total WP. -/
theorem twp_toU {S : FSys α} {Q : α → Prop} {a : α} : S.toU.Twp Q a ↔ S.Twp Q a :=
  Silmaril.Proofs.Process.Mt.Ub.twp_toU

/-- **Embedding agreement** for the liberal WP. -/
theorem lwp_toU {S : FSys α} {Q : α → Prop} {a : α} : S.toU.Lwp Q a ↔ S.Lwp Q a :=
  Silmaril.Proofs.Process.Mt.Ub.lwp_toU

/-- **The UB-excluding total WP is the ordinary WP of the erasure** for `Q ∧ ¬ ub`. -/
theorem twp_erase {S : USys α} {Q : α → Prop} {a : α} :
    S.Twp Q a ↔ S.erase.Twp (fun b => Q b ∧ ¬ S.ub b) a :=
  Silmaril.Proofs.Process.Mt.Ub.twp_erase

theorem lwp_erase {S : USys α} {Q : α → Prop} {a : α} :
    S.Lwp Q a ↔ S.erase.Lwp (fun b => Q b ∧ ¬ S.ub b) a :=
  Silmaril.Proofs.Process.Mt.Ub.lwp_erase

/-- **The total WP pulls back** along a lock-step arrow, with progress and the target
reflected. -/
theorem twp_pullback {S : USys α} {T : USys β} (h : USys.Hom S T) (hl : h.Lock)
    {QS : α → Prop} {QT : β → Prop} (hp : ∀ {a b}, h.R a b → T.Prog b → S.Prog a)
    (hQ : ∀ {a b}, h.R a b → QT b → QS a) {a : α} {b : β} (ht : T.Twp QT b) (r : h.R a b) :
    S.Twp QS a :=
  Silmaril.Proofs.Process.Mt.Ub.twp_pullback h hl hp hQ ht r

/-- **The liberal WP pulls back** under the same hypotheses. -/
theorem lwp_pullback {S : USys α} {T : USys β} (h : USys.Hom S T) (hl : h.Lock)
    {QS : α → Prop} {QT : β → Prop} (hp : ∀ {a b}, h.R a b → T.Prog b → S.Prog a)
    (hQ : ∀ {a b}, h.R a b → QT b → QS a) {a : α} {b : β} (ht : T.Lwp QT b) (r : h.R a b) :
    S.Lwp QS a :=
  Silmaril.Proofs.Process.Mt.Ub.lwp_pullback h hl hp hQ ht r

end

/-- **Without lock-step the total WP does not pull back**: a self-loop maps by a stuttering arrow
to a system that terminates; progress and the target are reflected, but the loop never
terminates. -/
theorem twp_stutter_counterexample :
    ∃ (S : USys Unit) (T : USys Bool) (h : USys.Hom S T) (QS : Unit → Prop) (QT : Bool → Prop),
      (∀ {a b}, h.R a b → T.Prog b → S.Prog a) ∧ (∀ {a b}, h.R a b → QT b → QS a) ∧
      h.R () false ∧ T.Twp QT false ∧ ¬ S.Twp QS () :=
  ⟨_, _, Silmaril.Proofs.Process.Mt.Ub.stutterHom, fun _ => False, fun b => b = true,
    fun _ _ => ⟨(), trivial⟩, fun r hq => by simp_all [Silmaril.Proofs.Process.Mt.Ub.stutterHom],
    rfl, Silmaril.Proofs.Process.Mt.Ub.twp_one, Silmaril.Proofs.Process.Mt.Ub.not_twp_loop ()⟩

/-! ## Chaos is a separate interpretation -/

theorem chaos_ub_step {α : Type} {S : USys α} {a b : α} (hu : S.ub a) : S.chaos.step a b := .inr hu

/-- **A chaos semantics does not prove UB freedom**: at a UB state of a system with no steps
and no faults, the chaos system's liberal WP holds (even for `Q := False`); the explicit
UB-excluding WP does not. -/
theorem chaos_lwp_not_ub_free :
    ∃ S : USys Unit, S.ub () ∧ S.chaos.Lwp (fun _ => False) () ∧ ¬ S.Lwp (fun _ => False) () :=
  ⟨⟨⟨fun _ _ => False, fun _ => False⟩, fun _ => True⟩, trivial,
    ⟨fun _ => True, trivial, fun _ _ => .inr ⟨id, ⟨(), .inr trivial⟩, fun _ _ => trivial⟩⟩,
    lwp_ub trivial⟩

/-! ## The categories -/

instance : Category FModel where
  Hom X Y := FSys.Hom X.sys Y.sys
  id X := FSys.Hom.id X.sys
  comp f g := f.comp g
  id_comp := FSys.Hom.id_comp
  comp_id := FSys.Hom.comp_id
  assoc := FSys.Hom.assoc

instance : Category UModel where
  Hom X Y := USys.Hom X.sys Y.sys
  id X := USys.Hom.id X.sys
  comp f g := f.comp g
  id_comp := USys.Hom.id_comp
  comp_id := USys.Hom.comp_id
  assoc := USys.Hom.assoc

/-- **The canonical embedding** of ordinary models into explicit-UB models (no UB). -/
def embed : FModel ⥤ UModel where
  obj X := ⟨X.carrier, X.sys.toU⟩
  map h := FSys.Hom.toU h
  map_id _ := USys.Hom.ext rfl
  map_comp _ _ := USys.Hom.ext rfl

/-- **UB as fault**, as a functor. -/
def eraseF : UModel ⥤ FModel where
  obj X := ⟨X.carrier, X.sys.erase⟩
  map h := USys.Hom.erase h
  map_id _ := FSys.Hom.ext rfl
  map_comp _ _ := FSys.Hom.ext rfl

theorem embed_obj_ub (X : FModel) (a : X.carrier) : ¬ (embed.obj X).sys.ub a := id

instance embed_faithful : embed.Faithful where
  map_injective e := FSys.Hom.ext (congrArg (fun h : USys.Hom _ _ => h.R) e)

/-- **The embedding is full**: every explicit arrow between embedded systems is an ordinary
arrow. -/
instance embed_full : embed.Full where
  map_surjective g := ⟨g.toHom, USys.Hom.ext rfl⟩

instance eraseF_faithful : eraseF.Faithful where
  map_injective {X Y} _ _ e :=
    USys.Hom.ext (by have h := congrArg (fun f : FSys.Hom X.sys.erase Y.sys.erase => f.R) e; exact h)

/-- **Erasure is not full**: an ordinary arrow may map a UB state to a fault. -/
theorem eraseF_not_full : ¬ eraseF.Full := fun hF =>
  let ⟨S, T, f, hf⟩ := Silmaril.Proofs.Process.Mt.Ub.erase_not_surj
  let ⟨g, hg⟩ := hF.map_surjective (X := ⟨Unit, S⟩) (Y := ⟨Unit, T⟩) f
  hf g hg

/-! ## Multithreaded processes -/

section
variable {γ : Type} {M : MemSys} {P : PrimTable γ} {base : Base γ}

theorem UOutU.isUB_toUB {σ : Type} (o : UOutU σ γ) : Silmaril.IsUB o.toUB ↔ o.isUB = true :=
  Silmaril.Proofs.Process.Mt.Ub.isUB_toUB o

/-- `MtStep` reads the ISA only at outcomes other than `stop`. -/
theorem mtStep_mono {U : UIsa γ} {s₂ : Nat → U.St → Memory → γ → UOut U.St γ → Prop}
    (h : ∀ t s m g o, o ≠ .stop → U.step t s m g o → s₂ t s m g o)
    {C C' : MtCfg U.St γ M.S} (hs : MtStep U M P base C C') :
    MtStep { U with step := s₂ } M P base C C' :=
  Silmaril.Proofs.Process.Mt.Ub.mtStep_mono h hs

theorem mtStep_congr {σ : Type} {s₁ s₂ : Nat → σ → Memory → γ → UOut σ γ → Prop}
    {e : γ → Option Nat} (h : ∀ t s m g o, s₁ t s m g o ↔ s₂ t s m g o) {C C' : MtCfg σ γ M.S} :
    MtStep ⟨σ, s₁, e⟩ M P base C C' ↔ MtStep ⟨σ, s₂, e⟩ M P base C C' :=
  Silmaril.Proofs.Process.Mt.Ub.mtStep_congr h

theorem mtReach_congr {σ : Type} {s₁ s₂ : Nat → σ → Memory → γ → UOut σ γ → Prop}
    {e : γ → Option Nat} (h : ∀ t s m g o, s₁ t s m g o ↔ s₂ t s m g o) {C C' : MtCfg σ γ M.S} :
    MtReach ⟨σ, s₁, e⟩ M P base C C' ↔ MtReach ⟨σ, s₂, e⟩ M P base C C' :=
  Silmaril.Proofs.Process.Mt.Ub.mtReach_congr h

theorem mtFault_congr {σ : Type} {s₁ s₂ : Nat → σ → Memory → γ → UOut σ γ → Prop}
    {e : γ → Option Nat} (h : ∀ t s m g o, s₁ t s m g o ↔ s₂ t s m g o) {C : MtCfg σ γ M.S} :
    MtFault ⟨σ, s₁, e⟩ M P C ↔ MtFault ⟨σ, s₂, e⟩ M P C :=
  Silmaril.Proofs.Process.Mt.Ub.mtFault_congr h

/-- **The erased process has exactly the explicit process's steps.** -/
theorem mtStep_erase {U : UIsaU γ} {C C' : MtCfg U.St γ M.S} :
    MtStep U.erase M P base C C' ↔ MtStep U.toUIsa M P base C C' :=
  Silmaril.Proofs.Process.Mt.Ub.mtStep_erase

/-- **The erased process's faults are the explicit faults or UB.** -/
theorem mtFault_erase {U : UIsaU γ} {C : MtCfg U.St γ M.S} :
    MtFault U.erase M P C ↔ MtFault U.toUIsa M P C ∨ MtUB U M C :=
  Silmaril.Proofs.Process.Mt.Ub.mtFault_erase

theorem mtUSys_erase {U : UIsaU γ} : (mtUSys U M P base).erase = mtSys U.erase M P base :=
  Silmaril.Proofs.Process.Mt.Ub.mtUSys_erase

theorem reach_mt_erase {U : UIsaU γ} :
    MtReach U.erase M P base = MtReach U.toUIsa M P base :=
  Silmaril.Proofs.Process.Mt.Ub.reach_mt_erase

/-- **UB-excluding safety of the explicit process is ordinary safety of the erased one.** -/
theorem safe_erase {U : UIsaU γ} {C : MtCfg U.St γ M.S} :
    (mtUSys U M P base).Safe C ↔ ∀ C', MtReach U.erase M P base C C' → ¬ MtFault U.erase M P C' :=
  Silmaril.Proofs.Process.Mt.Ub.safe_erase

/-- **The UB-excluding WP of the explicit process is the ordinary WP of the erased process**
for `Q ∧ ¬ MtUB`. -/
theorem twp_mt_erase {U : UIsaU γ} {Q : MtCfg U.St γ M.S → Prop} {C : MtCfg U.St γ M.S} :
    (mtUSys U M P base).Twp Q C ↔ (mtSys U.erase M P base).Twp (fun D => Q D ∧ ¬ MtUB U M D) C :=
  Silmaril.Proofs.Process.Mt.Ub.twp_mt_erase

/-- **Erasure forgets**: an ISA whose only behaviour is UB and one whose only behaviour is a
fault have the same erasure. -/
theorem erase_forgets :
    ∃ U V : UIsaU γ, U.erase = V.erase ∧ (∀ t s m g, U.ub t s m g .unsupported) ∧
      ∀ t s m g ρ, ¬ V.ub t s m g ρ :=
  Silmaril.Proofs.Process.Mt.Ub.erase_forgets

theorem mtUB_toU {U : UIsa γ} {C : MtCfg U.St γ M.S} : ¬ MtUB U.toU M C :=
  fun ⟨_, _, _, _, _, _, _, h⟩ => h

/-- **The embedded process is the ordinary process**, with no UB. -/
theorem mtUSys_toU {U : UIsa γ} : mtUSys U.toU M P base = (mtSys U M P base).toU :=
  Silmaril.Proofs.Process.Mt.Ub.mtUSys_toU

theorem toU_erase {U : UIsa γ} : U.toU.erase = U :=
  Silmaril.Proofs.Process.Mt.Ub.toU_erase

/-- Embedded runs are ordinary runs: same configurations, hence the same exit statuses and
observations (`MtCfg.obs`). -/
theorem reach_mt_toU {U : UIsa γ} : (mtUSys U.toU M P base).Reach = MtReach U M P base := rfl

theorem fault_mt_toU {U : UIsa γ} : (mtUSys U.toU M P base).fault = MtFault U M P := rfl

theorem twp_mt_toU {U : UIsa γ} {Q : MtCfg U.St γ M.S → Prop} {C : MtCfg U.St γ M.S} :
    (mtUSys U.toU M P base).Twp Q C ↔ (mtSys U M P base).Twp Q C :=
  Silmaril.Proofs.Process.Mt.Ub.twp_mt_toU

theorem lwp_mt_toU {U : UIsa γ} {Q : MtCfg U.St γ M.S → Prop} {C : MtCfg U.St γ M.S} :
    (mtUSys U.toU M P base).Lwp Q C ↔ (mtSys U M P base).Lwp Q C :=
  Silmaril.Proofs.Process.Mt.Ub.lwp_mt_toU

/-- The ordinary WP of the process implies the existing `SMust`. -/
theorem twp_mt_smust {U : UIsa γ} {Q : MtCfg U.St γ M.S → Prop} {C : MtCfg U.St γ M.S}
    (h : (mtSys U M P base).Twp Q C) : SMust (MtStep U M P base) (MtFault U M P) Q C :=
  twp_smust h

/-- UB is preserved along the configuration relation of an explicit ISA arrow. -/
theorem ub_sim {U V : UIsaU γ} {Ok : PlainCond} {N : MemSys} {u : UIsaU.Hom U V}
    {h : MemSys.Hom Ok M N} {C : MtCfg U.St γ M.S} {D : MtCfg V.St γ N.S}
    (hD : CfgRel u.toHom h C D) (hu : MtUB U M C) : MtUB V N D :=
  Silmaril.Proofs.Process.Mt.Ub.ub_sim hD hu

/-- **The induced arrow of explicit process systems.** -/
def mtHom {U V : UIsaU γ} {Ok : PlainCond} {N : MemSys} (u : UIsaU.Hom U V)
    (h : MemSys.Hom Ok M N) (hok : U.PlainOk Ok) :
    USys.Hom (mtUSys U M P base) (mtUSys V N P base) where
  R := CfgRel u.toHom h
  step hD hs := step_sim hok hD hs
  fault hD hf := fault_sim hD hf
  ub hD hu := ub_sim hD hu

theorem mtHom_R {U V : UIsaU γ} {Ok : PlainCond} {N : MemSys} (u : UIsaU.Hom U V)
    (h : MemSys.Hom Ok M N) (hok : U.PlainOk Ok) :
    (mtHom (P := P) (base := base) u h hok).R = CfgRel u.toHom h := rfl

/-- **Safety and UB freedom pull back** along the induced arrow. -/
theorem mt_safe_pullback {U V : UIsaU γ} {Ok : PlainCond} {N : MemSys} (u : UIsaU.Hom U V)
    (h : MemSys.Hom Ok M N) (hok : U.PlainOk Ok) {C : MtCfg U.St γ M.S} {D : MtCfg V.St γ N.S}
    (hD : CfgRel u.toHom h C D) (hs : (mtUSys V N P base).Safe D) : (mtUSys U M P base).Safe C :=
  (mtHom u h hok).safe_pullback hD hs

end

end Silmaril.Process.Mt
