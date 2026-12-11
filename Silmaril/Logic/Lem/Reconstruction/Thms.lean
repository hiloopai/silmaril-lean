module

public import Silmaril.Logic.Lem.Reconstruction.Link
import Silmaril.Proofs.Logic.Lem.Reconstruction.Link
import Silmaril.Proofs.Logic.Lem.Reconstruction.Files

/-! # Exact recovery of whole typed Lem developments and their continuations -/

public section
namespace Silmaril.Logic.Lem.Reconstruction
open Elaboration
variable {t : Surface.Target} {w u v : World} {reg mid out : Registry} {xs ys : List Surface.File}

@[simp] theorem Chain.erase_recover (s : Chain reg w xs out v) (h : s.Typed t) :
    eraseFiles (s.recover h) = s := Proofs.erase_files s h

@[simp] theorem recover_files (fs : Files t reg w xs out v) :
    (eraseFiles fs).recover (files_typed fs) = fs := Proofs.recover_files fs

@[simp] theorem jobs_eraseFiles (fs : Files t reg w xs out v) :
    (eraseFiles fs).jobs = fs.jobs := by
  induction fs with
  | nil => rfl
  | cons a _ ih => exact congrArg (a.jobs ++ ·) ih

@[simp] theorem Chain.jobs_recover (s : Chain reg w xs out v) (h : s.Typed t) :
    (s.recover h).jobs = s.jobs := by
  rw [← jobs_eraseFiles, s.erase_recover]

@[simp] theorem Chain.jobs_append (s : Chain reg w xs mid u) (r : Chain mid u ys out v) :
    (s.append r).jobs = s.jobs ++ r.jobs := by
  induction s with
  | nil => rfl
  | cons a _ ih => exact (congrArg (a.jobs ++ ·) (ih r)).trans (List.append_assoc ..).symm

@[simp] theorem Batch.erase_recover (b : Batch reg w) (h : b.Typed t xs) :
    eraseBuild (b.recover h) = b := by
  cases b; simp only [Batch.recover, eraseBuild, Chain.erase_recover]

@[simp] theorem recover_build (b : Build t reg w xs) :
    (eraseBuild b).recover (build_typed b) = b := by
  cases b; simp only [Batch.recover, eraseBuild, recover_files]

theorem eraseBuild_injective {a b : Build t reg w xs} (eq : eraseBuild a = eraseBuild b) : a = b := by
  have h : (eraseBuild a).recover (build_typed a) = (eraseBuild b).recover (build_typed b) := by simp only [eq]
  simpa only [recover_build] using h

theorem Script.typed_iff {jobs} (s : Script w jobs v) :
    s.Typed ↔ ∃ c : Code w jobs v, eraseCode c = s :=
  ⟨fun h => ⟨s.recover h, s.erase_recover h⟩, fun ⟨c, e⟩ => e ▸ code_typed c⟩

theorem Chain.typed_iff (s : Chain reg w xs out v) :
    s.Typed t ↔ ∃ fs : Files t reg w xs out v, eraseFiles fs = s :=
  ⟨fun h => ⟨s.recover h, s.erase_recover h⟩, fun ⟨fs, e⟩ => e ▸ files_typed fs⟩

/-- A candidate can be typed precisely when it describes an actual file over
the specified imports and world. No premise about a successful checker run. -/
theorem File.typed_iff {f} (a : File w v) :
    a.Typed t reg f ↔ ∃ b : TypedFile t reg w f v, eraseFile b = a :=
  ⟨fun h => ⟨a.recover h, a.erase_recover h⟩, fun ⟨b, e⟩ => e ▸ file_typed b⟩

/-- For fixed inputs and target the intrinsic development is uniquely
determined by the candidate, including the ordered obligations and worlds. -/
theorem Batch.typed_iff (b : Batch reg w) :
    b.Typed t xs ↔ ∃ a : Build t reg w xs, eraseBuild a = b ∧
      ∀ c : Build t reg w xs, eraseBuild c = b → c = a :=
  ⟨fun h => ⟨b.recover h, b.erase_recover h, fun _ eq => eraseBuild_injective (eq.trans (b.erase_recover h).symm)⟩,
    fun ⟨a, e, _⟩ => e ▸ build_typed a⟩

theorem Batch.ordered (b : Batch reg w) (h : b.Typed t xs) : Ordered (reg.map Prod.fst) b.order :=
  (b.recover h).ordered.2

/-- Neither file typing nor lowering in the prefix depends on the suffix.
The suffix starts with precisely the prefix's registry and world. -/
theorem Chain.typed_append_iff (s : Chain reg w xs mid u) (r : Chain mid u ys out v) :
    (s.append r).Typed t ↔ s.Typed t ∧ r.Typed t := Proofs.typed_append s r

/-- Cut at any boundary in the chosen order. Both pieces type separately
and their projections compose to the original symbol map and goals. -/
theorem Chain.cut (a : Chain reg w (xs ++ ys) out v) (h : a.Typed t) :
    ∃ mid u, ∃ (l : Chain reg w xs mid u) (r : Chain mid u ys out v)
      (hl : l.Typed t) (hr : r.Typed t), l.append r = a ∧ a.link h = (l.link hl).comp (r.link hr) := by
  obtain ⟨mid, u, l, r, hl, hr, rfl⟩ := Proofs.cut a h
  exact ⟨mid, u, l, r, hl, hr, rfl, Proofs.link_append l r hl hr h⟩

theorem eraseFiles_append (s : Files t reg w xs mid u) (r : Files t mid u ys out v) :
    eraseFiles (s.append r) = (eraseFiles s).append (eraseFiles r) := Proofs.erase_append s r

theorem Batch.typed_append (a : Batch reg w) (b : Batch a.exports a.world)
    (ha : a.Typed t xs) (hb : b.Typed t ys) : (a.append b).Typed t (xs ++ ys) :=
  ⟨ha.1.append hb.1, (a.chain.typed_append_iff b.chain).mpr ⟨ha.2, hb.2⟩⟩

theorem eraseBuild_append (a : Build t reg w xs) (b : Build t a.exports a.world ys) :
    eraseBuild (a.append b) = (eraseBuild a).append (eraseBuild b) := by
  simp only [eraseBuild, Batch.append, Build.append, eraseFiles_append]

theorem Batch.recover_append (a : Batch reg w) (b : Batch a.exports a.world)
    (ha : a.Typed t xs) (hb : b.Typed t ys) :
    (a.append b).recover (a.typed_append b ha hb) = (a.recover ha).append (b.recover hb) := by
  apply eraseBuild_injective
  rw [Batch.erase_recover, eraseBuild_append (a.recover ha) (b.recover hb)]
  congr 1 <;> exact (Batch.erase_recover _ _).symm

/-- Type failure is reflected too, even for noninjective symbol maps. -/
theorem Matrix.sentence_map {F G} (b : Matrix F) (f : Core.Hom F G) :
    (b.map f).sentence? = b.sentence?.map (Core.Sentence.map f) :=
  Proofs.sentence_map b f

/-- Close the renamed matrix in the final fragment, including every schema parameter. -/
theorem goal_sentence (q : Obligation v) : (goal q).2.sentence? = some q.sentence :=
  Proofs.goal_sentence q

theorem link_code {jobs} (c : Code w jobs v) :
    (eraseCode c).link (code_typed c) = ⟨c.extension.hom, c.obligations.map goal⟩ :=
  Proofs.code_link c

theorem link_files (a : Files t reg w xs out v) :
    (eraseFiles a).link (files_typed a) = ⟨a.extension.hom, a.obligations.map goal⟩ :=
  Proofs.files_link a

theorem link_build (a : Build t reg w xs) :
    (eraseBuild a).link (build_typed a) = ⟨a.files.extension.hom, a.obligations.map goal⟩ :=
  link_files a.files

/-- Computing the linked syntax on independently typed files gives the
actual import homomorphism and all obligations in order, with repetitions. -/
theorem Chain.link_recover (a : Chain reg w xs out v) (h : a.Typed t) :
    a.link h = ⟨(a.recover h).extension.hom, (a.recover h).obligations.map goal⟩ := by
  simpa only [Chain.erase_recover] using link_files (a.recover h)

theorem Batch.link_recover (b : Batch reg w) (h : b.Typed t xs) :
    b.link h = ⟨(b.recover h).files.extension.hom, (b.recover h).obligations.map goal⟩ :=
  b.chain.link_recover h.2

theorem Batch.link_append (a : Batch reg w) (b : Batch a.exports a.world)
    (ha : a.Typed t xs) (hb : b.Typed t ys) :
    (a.append b).link (a.typed_append b ha hb) = (a.link ha).comp (b.link hb) :=
  Proofs.link_append a.chain b.chain ha.2 hb.2 (a.typed_append b ha hb).2

end Silmaril.Logic.Lem.Reconstruction
