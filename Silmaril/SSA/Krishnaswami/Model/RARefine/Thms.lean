module

public import Silmaril.SSA.Krishnaswami.Model.RAModel.Thms
public import Silmaril.SSA.Krishnaswami.Par.Refine.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/RARefine.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Release/acquire memory: refinement (lab-assertions-par.md 9.5)

The orders of `Par/Refine.lean`, for the release/acquire memory on well-formed stores.  The
memory satisfies what their theorems ask.

* `raW_noInvent`: (I8).
* `raW_persInv`: every tree of actions of the memory that does not fault has the invariant of a
  thread.
* `raW_localInv`: it is a local thread.  The memory has no `inhale`.
* `raW_refines_bind`: `;` is monotone for `⊑`.
* `raW_par_mono`: `∥` is monotone for `⊑`, in its first thread.  Every thread of the memory is local, so
  `⊑_∥` is not needed here.
* `raW_inter_mono`: the same as a refinement of the trees `c₁ ∥ c₂` and `c₁' ∥ c₂`.
* `raW_par_mono_along`: `∥` is monotone for `⊑_∥`, in its first thread.
-/

@[expose] public section

namespace SSA

open Nom SepAlg RA

variable {𝔸 𝕍 : Type} [DecidableEq 𝔸] [Nominal 𝔸 𝕍] [Infinite 𝔸] {X Y : Type} [Nominal 𝔸 X]
  [Nominal 𝔸 Y]

/-- (I8): the memory on well-formed stores invents no name. -/
theorem raW_noInvent : (raW 𝔸 𝕍).NoInvent := Machine.sub_noInvent ra_noInvent

omit [DecidableEq 𝔸] [Nominal 𝔸 𝕍] [Infinite 𝔸] [Nominal 𝔸 X] in
theorem acts_true (c : Tree (raSig 𝔸 𝕍).R X) : Machine.Acts (fun _ => True) c :=
  ⟨fun _ => True, trivial, fun _ _ _ _ _ => ⟨trivial, fun _ => trivial⟩⟩

/-- A tree of actions of the memory that does not fault from its part has the invariant of a
thread. -/
theorem raW_persInv :
    (raW 𝔸 𝕍).PersInv (fun (c : Tree (raSig 𝔸 𝕍).R X) (h : WStore 𝔸 𝕍) =>
      Machine.Acts (fun _ => True) c ∧ ¬ (raW 𝔸 𝕍).Faults c h) :=
  Machine.persInv_acts RA.WStore.w1 fun a _ => (raW_localAct a).persAct

/-- A tree of actions of the memory that does not fault from its part is a local thread. -/
theorem raW_localInv :
    (raW 𝔸 𝕍).LocalInv (fun (c : Tree (raSig 𝔸 𝕍).R X) (h : WStore 𝔸 𝕍) =>
      Machine.Acts (fun _ => True) c ∧ ¬ (raW 𝔸 𝕍).Faults c h) :=
  Machine.localInv_acts RA.WStore.w1 fun a _ => raW_localAct a

/-- `;` is monotone for refinement, over the memory. -/
theorem raW_refines_bind {c c' : Tree (raSig 𝔸 𝕍).R X} {d d' : X → Tree (raSig 𝔸 𝕍).R Y}
    {s sd' : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) c) (hd' : FunSupports (↑sd' : Set 𝔸) d')
    {P : Set (WStore 𝔸 𝕍)} (h : (raW 𝔸 𝕍).Refines c c' P)
    (h' : ∀ x w, (raW 𝔸 𝕍).RefAt (d x) (d' x) w) :
    (raW 𝔸 𝕍).Refines (Tree.bind c d) (Tree.bind c' d') P :=
  Machine.Refines.bind raW_equivariant raW_noInvent hs hd' h h'

/-- `∥` is monotone for `⊑`, over the memory: if `c₁ ⊑ c₁'` on `{h₁}`, the outcomes of the pool of `c₁` and
`c₂` from `h₁ · h₂ · u` are outcomes of the pool of `c₁'` and `c₂`, and that pool diverges if this one
does. -/
theorem raW_par_mono {c₁ c₁' : Tree (raSig 𝔸 𝕍).R X} {c₂ : Tree (raSig 𝔸 𝕍).R Y}
    {h₁ h₂ u r₁ w : WStore 𝔸 𝕍} (href : (raW 𝔸 𝕍).Refines c₁ c₁' {h₁})
    (hf₁ : ¬ (raW 𝔸 𝕍).Faults c₁ h₁) (hf₁' : ¬ (raW 𝔸 𝕍).Faults c₁' h₁)
    (hf₂ : ¬ (raW 𝔸 𝕍).Faults c₂ h₂) (hu : Join h₂ u r₁) (hw : Join h₁ r₁ w)
    {s₁ s₁' s₂ D : Finset 𝔸} (hs₁ : Supports (↑s₁ : Set 𝔸) c₁)
    (hs₁' : Supports (↑s₁' : Set 𝔸) c₁') (hs₂ : Supports (↑s₂ : Set 𝔸) c₂)
    (hD : s₁ ∪ s₂ ∪ supp w ⊆ D) :
    (∀ o, (raW 𝔸 𝕍).PExitsTo D c₁ c₂ w o → (raW 𝔸 𝕍).PExitsTo D c₁' c₂ w o) ∧
      ((raW 𝔸 𝕍).PDiv D c₁ c₂ w → (raW 𝔸 𝕍).PDiv D c₁' c₂ w) :=
  Machine.par_mono raW_equivariant raW_noInvent RA.WStore.w1 raW_persInv raW_persInv
    raW_localInv href ⟨acts_true c₁, hf₁⟩ ⟨acts_true c₁', hf₁'⟩ ⟨acts_true c₂, hf₂⟩ hu hw hs₁ hs₁'
    hs₂ hD

/-- `∥` is monotone for `⊑`, over the memory, as a statement about trees: the interleaving of `c₁` and `c₂`
refines that of `c₁'` and `c₂`, at `h₁ · h₂ · u`. -/
theorem raW_inter_mono {c₁ c₁' : Tree (raSig 𝔸 𝕍).R X} {c₂ : Tree (raSig 𝔸 𝕍).R Y}
    {h₁ h₂ u r₁ w : WStore 𝔸 𝕍} (href : (raW 𝔸 𝕍).Refines c₁ c₁' {h₁})
    (hf₁ : ¬ (raW 𝔸 𝕍).Faults c₁ h₁) (hf₁' : ¬ (raW 𝔸 𝕍).Faults c₁' h₁)
    (hf₂ : ¬ (raW 𝔸 𝕍).Faults c₂ h₂) (hu : Join h₂ u r₁) (hw : Join h₁ r₁ w) {D : Finset 𝔸}
    (g : Machine.Known D c₁ c₂ w) (g' : Machine.Known D c₁' c₂ w) :
    (raW 𝔸 𝕍).RefAt (raWSched.inter c₁ c₂) (raWSched.inter c₁' c₂) w :=
  Machine.Sched.inter_mono raWSched raW_equivariant raW_noInvent RA.WStore.w1 raW_persInv
    raW_persInv raW_localInv href ⟨acts_true c₁, hf₁⟩ ⟨acts_true c₁', hf₁'⟩ ⟨acts_true c₂, hf₂⟩
    hu hw g g'

/-- `∥` is monotone for `⊑_∥`, over the memory. -/
theorem raW_par_mono_along {c₁ c₁' : Tree (raSig 𝔸 𝕍).R X} {c₂ : Tree (raSig 𝔸 𝕍).R Y}
    {h₁ h₂ u r₁ w : WStore 𝔸 𝕍} (href : (raW 𝔸 𝕍).RefAlong c₁ c₁' h₁)
    (hf₁ : ¬ (raW 𝔸 𝕍).Faults c₁ h₁) (hf₂ : ¬ (raW 𝔸 𝕍).Faults c₂ h₂) (hu : Join h₂ u r₁)
    (hw : Join h₁ r₁ w) {s₂ D : Finset 𝔸} (hs₂ : Supports (↑s₂ : Set 𝔸) c₂)
    (hD : s₂ ∪ supp w ⊆ D) :
    (∀ o, (raW 𝔸 𝕍).PExitsTo D c₁ c₂ w o → (raW 𝔸 𝕍).PExitsTo D c₁' c₂ w o) ∧
      ((raW 𝔸 𝕍).PDiv D c₁ c₂ w → (raW 𝔸 𝕍).PDiv D c₁' c₂ w) :=
  Machine.par_mono_along raW_noInvent RA.WStore.w1 raW_persInv raW_persInv href
    ⟨acts_true c₁, hf₁⟩ ⟨acts_true c₂, hf₂⟩ hu hw hs₂ hD

end SSA
