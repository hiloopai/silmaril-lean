module

public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Interleaving.Defs
import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Thms
import Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Trace.Interleaving.Basic

/-! # Proofs: transport of projections and interleavings along name maps -/

public section

namespace Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving

open Silmaril.Machine.SQLite.Spec.Vfs
open Silmaril.Machine.SQLite.Spec.Vfs.Interleaving

variable {N N' : Type}

/-- The local trace of a target collects, in global order, the events of every
source name that maps to it. -/
theorem project_mapName [DecidableEq N'] (f : N → N') (n' : N') (t : Trace N) :
    project n' (Trace.mapName f t) = (t.filter fun e => decide (f e.vfsName = n')).map strip := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    simp only [Trace.mapName, List.map_cons] at ih ⊢
    rw [project_cons, ih, Event.vfsName_mapName, strip_mapName]
    by_cases h : f e.vfsName = n' <;> simp [h]

theorem project_mapName_of_injective [DecidableEq N] [DecidableEq N'] {f : N → N'}
    (hf : Function.Injective f) (n : N) (t : Trace N) :
    project (f n) (Trace.mapName f t) = project n t := by
  rw [project_mapName]
  simp only [project, hf.eq_iff]

theorem project_mapName_of_not_mem_range [DecidableEq N'] (f : N → N') {n' : N'}
    (h : ∀ n, f n ≠ n') (t : Trace N) : project n' (Trace.mapName f t) = [] := by
  rw [project_mapName, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro e _
  simpa using h e.vfsName

theorem bundle_mapName_of_injective [DecidableEq N] [DecidableEq N'] {f : N → N'}
    (hf : Function.Injective f) (t : Trace N) :
    bundle (Trace.mapName f t) = Bundle.extend f (bundle t) := by
  funext n'
  by_cases h : ∃ n, f n = n'
  · obtain ⟨n, rfl⟩ := h
    simp only [Bundle.extend, hf.extend_apply]
    exact project_mapName_of_injective hf n t
  · simp only [Bundle.extend, Function.extend_apply' _ _ _ h]
    exact project_mapName_of_not_mem_range f (fun n hn => h ⟨n, hn⟩) t

theorem bundles_image_of_injective [DecidableEq N] [DecidableEq N'] {f : N → N'}
    (hf : Function.Injective f) (S : TraceSet N) :
    bundles (TraceSet.image f S) = Bundle.extend f '' bundles S := by
  simp only [bundles, TraceSet.image, Set.image_image, bundle_mapName_of_injective hf]

theorem extend_injective {f : N → N'} (hf : Function.Injective f) :
    Function.Injective (Bundle.extend f) := by
  intro b c h
  funext n
  have := congrFun h (f n)
  simpa [Bundle.extend, hf.extend_apply] using this

theorem mapName_mapName_of_vfsName {f : N → N'} {g : N' → N} (u : Trace N')
    (h : ∀ e ∈ u, f (g e.vfsName) = e.vfsName) : Trace.mapName f (Trace.mapName g u) = u := by
  rw [← Trace.mapName_comp]
  conv_rhs => rw [← List.map_id u]
  apply List.map_congr_left
  intro e he
  exact mapName_eq_self_of_vfsName _ e (h e he)

theorem image_mapName_interleavings_of_injective [DecidableEq N] [DecidableEq N'] {f : N → N'}
    (hf : Function.Injective f) (b : Bundle N) :
    Trace.mapName f '' interleavings b = interleavings (Bundle.extend f b) := by
  ext u
  constructor
  · rintro ⟨t, ht, rfl⟩
    change bundle _ = _
    rw [bundle_mapName_of_injective hf, ht]
  · intro hu
    change bundle u = _ at hu
    have hrange : ∀ e ∈ u, ∃ n, f n = e.vfsName := by
      intro e he
      by_contra hnot
      have hne := project_vfsName_ne_nil he
      rw [← bundle, hu] at hne
      exact hne (by simp [Bundle.extend, Function.extend_apply' _ _ _ hnot])
    cases u with
    | nil =>
      refine ⟨[], ?_, rfl⟩
      change bundle [] = b
      funext n
      have h₁ := congrFun hu (f n)
      have h₂ : Bundle.extend f b (f n) = b n := hf.extend_apply _ _ _
      exact h₁.trans h₂
    | cons e u' =>
      have : Nonempty N := ⟨(hrange e List.mem_cons_self).choose⟩
      refine ⟨Trace.mapName (Function.invFun f) (e :: u'), ?_, ?_⟩
      · change bundle _ = b
        apply extend_injective hf
        rw [← bundle_mapName_of_injective hf, ← hu]
        congr 1
        exact mapName_mapName_of_vfsName _ fun e he => Function.invFun_eq (hrange e he)
      · exact mapName_mapName_of_vfsName _ fun e he => Function.invFun_eq (hrange e he)

theorem bundle_mapName_equiv [DecidableEq N] [DecidableEq N'] (σ : N ≃ N') (t : Trace N) :
    bundle (Trace.mapName σ t) = bundle t ∘ σ.symm := by
  funext n'
  have := project_mapName_of_injective σ.injective (σ.symm n') t
  change project n' _ = project (σ.symm n') t
  simpa using this

theorem image_mapName_interleavings_equiv [DecidableEq N] [DecidableEq N'] (σ : N ≃ N')
    (b : Bundle N) :
    Trace.mapName σ '' interleavings b = interleavings (b ∘ σ.symm) := by
  ext u
  constructor
  · rintro ⟨t, ht, rfl⟩
    change bundle _ = _
    rw [bundle_mapName_equiv, ht]
  · intro hu
    change bundle u = _ at hu
    refine ⟨Trace.mapName σ.symm u, ?_, mapName_mapName_of_vfsName u fun e _ => by simp⟩
    change bundle _ = b
    rw [bundle_mapName_equiv, hu]
    funext n
    simp

/-! ## Collisions -/

theorem bundle_pair_swap [DecidableEq N] {n₁ n₂ : N} (hne : n₁ ≠ n₂) (a c : Event N)
    (ha : a.vfsName = n₁) (hc : c.vfsName = n₂) : bundle [a, c] = bundle [c, a] := by
  funext m
  simp only [bundle, project_cons, project_nil, ha, hc]
  by_cases h₁ : n₁ = m
  · subst h₁; simp [Ne.symm hne]
  · by_cases h₂ : n₂ = m
    · subst h₂; simp [h₁]
    · simp [h₁, h₂]

/-- A bundle-level map commuting with renaming exists exactly for injective renamings.
When two source names collide, the merged local trace records how they were
interleaved, which the source bundle has forgotten. -/
theorem exists_bundle_naturality_iff [DecidableEq N] [DecidableEq N'] (f : N → N') :
    (∃ g : Bundle N → Bundle N', ∀ t, bundle (Trace.mapName f t) = g (bundle t)) ↔
      Function.Injective f := by
  constructor
  · rintro ⟨g, hg⟩ n₁ n₂ hf
    by_contra hne
    let a : Event N := ⟨.fileSize n₁ "a", Except.ok 0⟩
    let c : Event N := ⟨.fileSize n₂ "c", Except.ok 0⟩
    have hswap := bundle_pair_swap hne a c rfl rfl
    have h := congrFun ((hg [a, c]).trans ((congrArg g hswap).trans (hg [c, a]).symm)) (f n₁)
    simp only [project_mapName, bundle] at h
    have hpaths := congrArg (List.map fun e : Event Unit => e.op.path) h
    simp [hf, a, c, strip, Event.mapName, Op.mapName, Op.path, Event.vfsName,
      Op.vfsName] at hpaths
  · intro hf
    exact ⟨Bundle.extend f, bundle_mapName_of_injective hf⟩

end Silmaril.Proofs.Machine.SQLite.Spec.Vfs.Interleaving
