module

public import Silmaril.Logic.Lem.Scheduling.Isolation.Defs
import Mathlib.Tactic.SplitIfs

public section
namespace Silmaril.Logic.Lem.Elaboration.Scheduling.Isolation.Proofs
section
variable {x : String} {reg : Registry} {paths : List Key} {m : Interface}

private theorem accessible_cons (h : [x] ∉ paths) : accessible ((x, m) :: reg) paths = accessible reg paths := by
  unfold accessible
  apply congrArg List.eraseDups
  unfold List.flatMap
  apply congrArg List.flatten
  apply List.map_congr_left
  intro p hp
  cases p with
  | nil => rfl
  | cons y tail =>
    cases tail with
    | cons => rfl
    | nil =>
      have ne : y ≠ x := fun e => h (e ▸ hp)
      simp [List.lookup, beq_eq_false_iff_ne.mpr ne]

theorem accessible_subset (h : reg.Closed) : accessible reg paths ⊆ reg.map Prod.fst := by
  intro y hy
  unfold accessible at hy
  rw [List.mem_eraseDups, List.mem_flatMap] at hy
  obtain ⟨p, _, hp⟩ := hy
  cases p with
  | nil => cases hp
  | cons x rest =>
    cases rest with
    | cons => cases hp
    | nil =>
      cases eq : reg.lookup x with
      | none => simp [eq] at hp
      | some m =>
        obtain ⟨l, r, he, _⟩ := List.lookup_eq_some_iff.mp eq
        have mem : (x, m) ∈ reg := by simp [he]
        simp [eq] at hp
        rcases hp with rfl | req
        · exact List.mem_map.mpr ⟨_, mem, rfl⟩
        · exact h _ mem req

variable {t : Surface.Target} {w v : World} {f g : Surface.File} {name : String}
theorem closed_register (h : reg.Closed) (a : TypedFile t reg w f v) : a.register.Closed := by
  intro p hp y hy
  rcases List.mem_cons.mp hp with rfl | mem
  · exact List.mem_cons_of_mem _ (accessible_subset h hy)
  · exact List.mem_cons_of_mem _ (h p mem hy)

theorem closed_files {out fs} (h : reg.Closed) (a : Files t reg w fs out v) : out.Closed := by
  induction a with
  | nil => exact h
  | cons first _ ih => exact ih (closed_register h first)

private def visible (reg : Registry) (f : Surface.File) :=
  reg.filter fun p => (accessible reg (f.imports.map components)).contains p.1

private theorem visible_register (h : reg.Closed) (a : TypedFile t reg w g v)
    (hidden : [a.name] ∉ f.imports.map components) : visible a.register f = visible reg f := by
  have fresh : a.name ∉ reg.map Prod.fst := by
    have ne := List.lookup_eq_none_iff.mp a.fresh
    simp only [List.mem_map, bne_iff_ne] at *
    grind only
  have no : a.name ∉ accessible reg (f.imports.map components) := fun hx => fresh (accessible_subset h hx)
  unfold visible TypedFile.register
  simp only [accessible_cons hidden, List.filter_cons, List.contains_iff_mem, no, ↓reduceIte]

theorem scope_register (h : reg.Closed) (a : TypedFile t reg w g v)
    (hidden : [a.name] ∉ f.imports.map components) :
    fileScope a.register v f name = fileScope reg w f name := by
  have base : startScope a.register f name = startScope reg f name :=
    congrArg (fun xs => ({path := [name], visible := publicNames xs} : Scope)) (visible_register h a hidden)
  unfold fileScope
  rw [base, a.code.extension.rules_eq]

variable {out : Registry} {fs : List Surface.File}

theorem hidden_scope (h : reg.Closed) (chain : Files t reg w fs out v)
    (hidden : Hidden fs f) :
    fileScope out v f name = fileScope reg w f name := by
  induction chain with
  | nil => rfl
  | cons head tail ih =>
    rw [ih (closed_register h head) (fun g hg => hidden g (.tail _ hg))]
    exact scope_register h head (hidden _ (.head _) _ head.named)

theorem hidden_nameRules (h : reg.Closed) (chain : Files t reg w fs out v)
    (hidden : Hidden fs f) (jobs : List Job) :
    nameRules out f jobs = nameRules reg f jobs := by
  induction chain with
  | nil => rfl
  | cons head tail ih =>
    rw [ih (closed_register h head) (fun g hg => hidden g (.tail _ hg))]
    exact congrArg (fun xs : Registry => xs.flatMap (·.2.restrictions) ++ jobs.flatMap NameRestriction.introduced)
      (visible_register h head (hidden _ (.head _) _ head.named))

theorem hidden_layout (h : reg.Closed) (chain : Files t reg w fs out v)
    (hidden : Hidden fs f)
    (hooks : Hooks w.rules w.types) (n : Nat) :
    (layoutWith (hooks.forward chain.extension).plan t (origin f) n (fileScope out v f name) f.decls).map
      Subtype.val = (layoutWith hooks.plan t (origin f) n (fileScope reg w f name) f.decls).map Subtype.val := by
  rw [hidden_scope h chain hidden]; rfl

end

section
variable {t : Surface.Target} {reg out : Registry} {fs : List Surface.File} {f : Surface.File} {w u v v' : World}
    {hooks : Hooks w.rules w.types}

theorem layout_ok {r} {a : TypedFile t reg w f v}
    (ok : elaborateFileWith t reg w hooks f r = .ok ⟨v, a⟩) :
    (layoutWith hooks.plan t (origin f) (4 * f.source.utf8ByteSize + 1)
      (fileScope reg w f a.name) f.decls).map Subtype.val = .ok (a.finalScope, a.jobs) := by
  unfold elaborateFileWith at ok
  split at ok
  · cases ok
  rename_i name hn
  split at ok
  · cases ok
  dsimp only at ok
  cases hh : traceLayout hooks.plan t (origin f) (4 * f.source.utf8ByteSize + 1)
      (fileScope reg w f name) f.decls with
  | error err => rw [hh] at ok; cases ok
  | ok result =>
    obtain ⟨⟨⟨s, j⟩, p⟩, sites, trace⟩ := result
    simp only [hh, Except.bind] at ok
    cases he : compileWith (4 * f.source.utf8ByteSize + 1) w hooks j with
    | error err => rw [he] at ok; cases ok
    | ok result =>
      obtain ⟨world, code⟩ := result
      simp only [he, bind, Except.bind] at ok
      cases hc : NameRestriction.inspect (nameRules reg f j) (4 * f.source.utf8ByteSize + 1) hooks code trace with
      | error => rw [hc] at ok; cases ok
      | ok _ => rw [hc] at ok; cases ok; rw [layoutWith, hh]; rfl

theorem same_layout (chain : Files t reg w fs out u) (cl : reg.Closed)
    (hidden : Hidden fs f)
    {r r'} {a : TypedFile t reg w f v} {b : TypedFile t out u f v'}
    (ok : elaborateFileWith t reg w hooks f r = .ok ⟨v, a⟩)
    (ok' : elaborateFileWith t out u (hooks.forward chain.extension) f r' = .ok ⟨v', b⟩) :
    a.finalScope = b.finalScope ∧ a.jobs = b.jobs := by
  have same := Option.some.inj (a.named.symm.trans b.named)
  have eq := layout_ok ok'
  rw [← same, hidden_layout cl chain hidden, layout_ok ok] at eq
  exact Prod.mk.inj (Except.ok.inj eq)

end

section
open Surface (File)
variable {t : Surface.Target} {reg : Registry} {fs gs : List File} {f : File} {w v : World}
    {hooks : Hooks w.rules w.types} {n m : Nat}

private def priorJobs (t : Surface.Target) (reg : Registry) (w : World) (hooks : Hooks w.rules w.types)
    (f : File) : List Job :=
  let s := fileScope reg w f ((moduleName f).getD "")
  let r := (layoutWith hooks.plan t (origin f) (4 * f.source.utf8ByteSize + 1) s f.decls).map Subtype.val
  (r.toOption.map Prod.snd).getD []

private theorem prior_ok {r} {a : TypedFile t reg w f v}
    (ok : elaborateFileWith t reg w hooks f r = .ok ⟨v, a⟩) :
    priorJobs t reg w hooks f = a.jobs := by
  unfold priorJobs
  rw [a.named]
  dsimp only [Option.getD]
  rw [layout_ok ok]; rfl

private theorem chain_jobs (cl : reg.Closed) (ind : Independent fs) {b : Build t reg w fs}
    (ok : buildChain t reg w hooks n fs = .ok b) :
    b.files.jobs = b.order.flatMap (priorJobs t reg w hooks) := by
  induction n generalizing reg w fs with
  | zero => cases fs <;> cases ok; rfl
  | succ n ih =>
    cases fs with
    | nil => cases ok; rfl
    | cons f fs =>
      rw [buildChain] at ok
      cases ep : pick reg (f :: fs) with
      | none => rw [ep] at ok; cases ok
      | some p =>
        simp only [ep] at ok
        cases ea : elaborateFileWith t reg w hooks p.file p.ready with
        | error => rw [ea] at ok; cases ok
        | ok z =>
          obtain ⟨v, a⟩ := z
          simp only [ea, bind, Except.bind] at ok
          cases eb : buildChain t a.register v (hooks.forward a.code.extension) n p.rest with
          | error => rw [eb] at ok; cases ok
          | ok c =>
            rw [eb] at ok
            cases ok
            have sub : p.rest ⊆ f :: fs := fun _ h => p.perm.mem_iff.mpr (.tail _ h)
            have rest : Independent p.rest := fun g hg k hk => ind g (sub hg) k (sub hk)
            have names := ih (closed_register cl a) rest eb
            change a.jobs ++ c.files.jobs = (p.file :: c.order).flatMap _
            rw [List.flatMap_cons, prior_ok ea, names]
            apply congrArg (a.jobs ++ ·)
            unfold List.flatMap
            apply congrArg List.flatten
            apply List.map_congr_left
            intro g hg
            have hidden := ind g (sub (c.perm.mem_iff.mpr hg)) _ (p.perm.mem_iff.mpr (.head _)) _ a.named
            unfold priorJobs
            rw [scope_register cl a hidden]
            rfl

private theorem build_jobs (cl : reg.Closed) (ind : Independent fs) {b : Build t reg w fs}
    (ok : buildWith t reg w hooks n fs = .ok b) :
    b.files.jobs = b.order.flatMap (priorJobs t reg w hooks) := by
  unfold buildWith at ok
  cases he : buildChain t reg w hooks n fs with
  | error => rw [he] at ok; cases ok
  | ok a =>
    simp only [he, bind, Except.bind] at ok
    split at ok <;> cases ok
    exact chain_jobs cl ind he

theorem jobs_perm (cl : reg.Closed) (ind : Independent fs) (perm : fs.Perm gs)
    {b : Build t reg w fs} {c : Build t reg w gs}
    (ok : buildWith t reg w hooks n fs = .ok b) (ok' : buildWith t reg w hooks m gs = .ok c) :
    b.files.jobs.Perm c.files.jobs := by
  have ind' : Independent gs := fun g hg k hk => ind g (perm.mem_iff.mpr hg) k (perm.mem_iff.mpr hk)
  rw [build_jobs cl ind ok, build_jobs cl ind' ok']
  exact ((b.perm.symm.trans (perm.trans c.perm)).map _).flatten

variable {r : Rules} {D : Core.TypeModel} {hooks : Hooks (some r) D} {prev xs ys : List File}
    {a : DevelopmentWith r D prev} {b : DevelopmentWith r D (prev ++ xs)}
    {c : DevelopmentWith r D (prev ++ ys)}

theorem after_ok (h : linkAfter hooks a xs = .ok b) :
    ∃ more : Build r.target a.exports a.world xs, b = a.append more ∧
      buildWith r.target a.exports a.world (hooks.forward a.files.extension) xs.length xs = .ok more := by
  unfold linkAfter at h
  split_ifs at h
  · cases h
  · cases hv : validateAgainst a.exports xs
    · rw [hv] at h; cases h
    · cases hb : buildWith r.target a.exports a.world (hooks.forward a.files.extension) xs.length xs with
      | error => rw [hv, hb] at h; cases h
      | ok more =>
        rw [hv, hb] at h
        exact ⟨more, (Except.ok.inj h).symm, rfl⟩
  · cases h

theorem after_jobs_perm (ind : Independent xs) (perm : xs.Perm ys)
    (ok : linkAfter hooks a xs = .ok b) (ok' : linkAfter hooks a ys = .ok c) :
    b.files.jobs.Perm c.files.jobs := by
  obtain ⟨l, rfl, hl⟩ := after_ok ok
  obtain ⟨q, rfl, hq⟩ := after_ok ok'
  have closed := closed_files (by simp [Registry.Closed]) a.files
  simp only [Build.append, Lem.Development.jobs_append]
  exact (jobs_perm closed ind perm hl hq).append_left _
end

end Silmaril.Logic.Lem.Elaboration.Scheduling.Isolation.Proofs
