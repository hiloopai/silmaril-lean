module

public import Silmaril.Proofs.Logic.Lem.Elaboration.Signatures
public import Silmaril.Logic.Lem.Elaboration.File.Defs

/-! The original position of a declaration in the checked lexical layout. -/

public section
namespace Silmaril.Logic.Lem.Elaboration.Proofs

variable {root path : Key} {ds block : List Surface.Decl}

private theorem depth (h : BlockIn root ds path block) : root.length ≤ path.length := by
  induction h with
  | root => exact Nat.le_refl _
  | child _ _ ih => simpa using Nat.le_succ_of_le ih

theorem at_root (h : BlockIn root ds path block) (eq : path = root) : block = ds := by
  cases h with
  | root => rfl
  | child parent _ =>
    have le := depth parent
    have len := congrArg List.length eq
    simp only [List.length_append, List.length_singleton] at len
    omega

variable {t : Surface.Target} {s u site : Scope} {d : Surface.Decl} {p : Publication}
variable {jobs : List Job} {f : Surface.File} {name : String}

theorem cursor_step {node} (a : Action t s node u jobs) :
    u.sourceFile = s.sourceFile ∧ u.block = s.block ∧ u.remaining = s.remaining.tail := by
  cases a <;> exact ⟨rfl, rfl, rfl⟩

private def Position (t : Surface.Target) (site : Scope) (d : Surface.Decl) (p : Publication)
    (jobs : List Job) : Prop :=
  ∃ before rest out js, site.block = before ++ d :: rest ∧ site.remaining = d :: rest ∧
    Layout t (site.install p d.val) rest out js ∧ js ⊆ jobs

private theorem Position.widen {js} (h : Position t site d p js) (sub : js ⊆ jobs) :
    Position t site d p jobs := by
  obtain ⟨pre, rest, out, tail, eq, pos, layout, mem⟩ := h
  exact ⟨pre, rest, out, tail, eq, pos, layout, fun _ m => sub (mem m)⟩

private theorem layout_site (h : Layout t s ds u jobs) (job : Job.install site d p ∈ jobs)
    (file : s.sourceFile = some f) (origin : BlockIn [name] f.decls s.path s.block)
    (atHead : s.remaining = ds) (taken : ∃ pre, s.block = pre ++ ds) :
    site.sourceFile = some f ∧ BlockIn [name] f.decls site.path site.block ∧ Position t site d p jobs := by
  induction h with
  | done => cases job
  | @step s decl ds mid out xs ys a tail ih =>
    obtain ⟨pre, eq⟩ := taken
    rcases List.mem_append.mp job with here | later
    · obtain ⟨l, node⟩ := decl
      cases a with
      | install _ _ _ _ _ _ span =>
        cases List.mem_singleton.mp here
        simp only [atHead, List.head?_cons, Option.map_some, Option.getD_some] at span
        cases span
        exact ⟨file, origin, pre, ds, out, ys, eq, atHead, tail, fun _ m => List.mem_append_right _ m⟩
      | value | claim => cases List.mem_singleton.mp here
      | _ => cases here
    · obtain ⟨hf, hb, hr⟩ := cursor_step a
      obtain ⟨g, src, pos⟩ := ih later (hf.trans file) (by rwa [path_step a, hb])
        (by rw [hr, atHead]; rfl) ⟨pre ++ [decl], by simp [hb, eq]⟩
      exact ⟨g, src, pos.widen (fun _ m => List.mem_append_right _ m)⟩
  | @nest s span x body ds inner out xs ys _ _ _ ib ir =>
    obtain ⟨pre, eq⟩ := taken
    let node : Surface.Decl := ⟨span, .moduleDef x body⟩
    rcases List.mem_append.mp job with child | later
    · have here : node ∈ s.block := eq.symm ▸ List.mem_append_right pre (List.mem_cons_self ..)
      obtain ⟨g, src, pos⟩ := ib child file (.child origin here) rfl ⟨[], rfl⟩
      exact ⟨g, src, pos.widen (fun _ m => List.mem_append_left _ m)⟩
    · obtain ⟨g, src, pos⟩ := ir later file origin
        (show s.remaining.tail = ds by rw [atHead]; rfl)
        ⟨pre ++ [node], show s.block = _ by simp [eq, node]⟩
      exact ⟨g, src, pos.widen (fun _ m => List.mem_append_right _ m)⟩

variable {reg out : Registry} {w v : World} {inputs : List Surface.File}

private theorem files_site (a : Files t reg w inputs out v) (job : Job.install s d p ∈ a.jobs) :
    ∃ f ∈ inputs, ∃ n, moduleName f = some n ∧ s.sourceFile = some f ∧
      BlockIn [n] f.decls s.path s.block ∧ Position t s d p a.jobs := by
  induction a with
  | nil => cases job
  | cons a tail ih =>
    rcases List.mem_append.mp job with here | later
    · obtain ⟨file, src, pos⟩ := layout_site a.layout here rfl .root rfl ⟨[], rfl⟩
      exact ⟨_, List.mem_cons_self .., a.name, a.named, file, src, pos.widen (fun _ m => List.mem_append_left _ m)⟩
    · obtain ⟨f, hf, n, named, file, src, pos⟩ := ih later
      exact ⟨f, List.mem_cons_of_mem _ hf, n, named, file, src, pos.widen (fun _ m => List.mem_append_right _ m)⟩

theorem install_site (b : Build t reg w inputs) (job : Job.install s d p ∈ b.files.jobs) :
    ∃ f ∈ inputs, ∃ n, moduleName f = some n ∧ s.sourceFile = some f ∧
      BlockIn [n] f.decls s.path s.block ∧
      ∃ before rest out js, s.block = before ++ d :: rest ∧ s.remaining = d :: rest ∧
        Layout t (s.install p d.val) rest out js ∧ js ⊆ b.files.jobs := by
  obtain ⟨f, hf, info⟩ := files_site b.files job
  exact ⟨f, b.perm.mem_iff.mpr hf, info⟩

end Silmaril.Logic.Lem.Elaboration.Proofs
