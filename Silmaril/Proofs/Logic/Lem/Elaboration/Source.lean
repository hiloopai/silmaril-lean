module

public import Silmaril.Proofs.Logic.Lem.Elaboration.Signatures
public import Silmaril.Proofs.Logic.Lem.Elaboration.Files

/-! Locate a source declaration in a typed block, even after file reordering. -/

public section
namespace Silmaril.Logic.Lem.Elaboration.Proofs

variable {t : Surface.Target} {d : Surface.DeclNode} {k : Key} {jobs : List Job}

variable {mode : Bool}

private def At (mode : Bool) (t : Surface.Target) (k : Key) (d : Surface.DeclNode) (jobs : List Job) : Prop :=
  ∃ s span ds u xs, s.path = k ∧ s.adapted = mode ∧ Layout t s (⟨span, d⟩ :: ds) u xs ∧ xs ⊆ jobs

private theorem widen {xs : List Job} (h : At mode t k d xs) (sub : xs ⊆ jobs) : At mode t k d jobs := by
  obtain ⟨s, span, ds, u, ys, p, m, block, hy⟩ := h
  exact ⟨s, span, ds, u, ys, p, m, block, fun _ m => sub (hy m)⟩

private theorem locate {s u ds} (block : Layout t s ds u jobs)
    (hm : s.adapted = mode) (h : Occurs d s.path ds k) : At mode t k d jobs := by
  induction block with
  | done => cases h
  | step hd hr ih =>
    cases h with
    | head => exact ⟨_, _, _, _, _, rfl, hm, .step hd hr, fun _ m => m⟩
    | tail h => exact widen (ih ((mode_step hd).trans hm) ((path_step hd).symm ▸ h)) (fun _ m => List.mem_append_right _ m)
    | nest =>
      cases hd with
      | inactive h => cases h
      | install _ _ h => cases h
  | @nest _ span _ _ _ _ _ _ _ fresh hb hr ib ir =>
    cases h with
    | head => exact ⟨_, span, _, _, _, rfl, hm, .nest fresh hb hr, fun _ m => m⟩
    | tail h => exact widen (ir hm h) (fun _ m => List.mem_append_right _ m)
    | nest h => exact widen (ib hm h) (fun _ m => List.mem_append_left _ m)

private theorem file_at {reg w fs out v} (files : Files t reg w fs out v)
    (hm : w.rules.isSome = mode) (h : InSources fs k d) : At mode t k d files.jobs := by
  obtain ⟨f, hf, name, hn, occur⟩ := h
  induction files with
  | nil => cases hf
  | cons a tail ih =>
    rcases List.mem_cons.mp hf with eq | mem
    · subst f
      cases Option.some.inj (hn.symm.trans a.named)
      exact widen (locate a.layout hm occur) (fun _ m => List.mem_append_left _ m)
    · exact widen (ih ((congrArg Option.isSome a.code.extension.rules_eq).trans hm) mem) (fun _ m => List.mem_append_right _ m)

variable {reg : Registry} {w : World} {inputs : List Surface.File}

private theorem source_at (b : Build t reg w inputs) (h : InSources inputs k d) : At w.rules.isSome t k d b.files.jobs := by
  obtain ⟨f, hf, g⟩ := h
  exact file_at b.files rfl ⟨f, b.perm.mem_iff.mp hf, g⟩

theorem adapter_job (b : Build t reg w inputs) (h : InSources inputs k d)
    (on : active t d = true) (needs : requiresAdapter d = true) :
    ∃ s span p, s.path = k ∧ p.valid s ∧ Job.install s ⟨span, d⟩ p ∈ b.files.jobs := by
  obtain ⟨s, _, _, _, _, rfl, _, block, sub⟩ := source_at b h
  cases block with
  | nest => cases needs
  | step a _ =>
    cases a with
    | install _ _ _ valid => exact ⟨s, _, _, rfl, valid, sub (List.mem_cons_self ..)⟩
    | inactive g => cases on.symm.trans g
    | _ => cases needs

theorem source_adapter (b : Build t reg w inputs) (h : InSources inputs k d)
    (on : active t d = true) (needs : requiresAdapter d = true) : Adapted b.world k d := by
  obtain ⟨s, span, p, path, valid, job⟩ := adapter_job b h on needs
  exact ⟨s, span, p, path, valid, installs b.files job⟩

private theorem discharged (b : Build t reg w inputs) {sig}
    (h : Discharges mode jobs k sig) (sub : jobs ⊆ b.files.jobs) :
    ∃ c, b.world.lookup k = some ⟨sig.scheme, c⟩ := by
  rcases h with ⟨ns, e, g⟩ | ⟨_, s, d, p, x, mem, hx, rfl, pending⟩
  · obtain ⟨actual, _, _, _, c, agree, _, _, _, found, _⟩ := definitions b.files (sub g)
    rcases agree with eq | ⟨bad, _⟩
    · cases eq
      exact ⟨c, found⟩
    · cases bad
  · obtain ⟨_, _, f, provided, _⟩ := installs b.files (sub mem)
    obtain ⟨_, ⟨sch, c⟩, _, found, agree⟩ := provided x hx
    cases agree sig pending
    exact ⟨f.hom _ c, found⟩

theorem following_files {s d p fs out v} (files : Files t reg w fs out v)
    (h : Job.install s d p ∈ files.jobs) :
    Action t s d.val (s.install p d.val) [.install s d p] ∧
      ∃ ds u js, Layout t (s.install p d.val) ds u js ∧ js ⊆ files.jobs := by
  induction files with
  | nil => cases h
  | cons a tail ih =>
    rcases List.mem_append.mp h with h | h
    · obtain ⟨act, _, _, _, g, sub⟩ := after_install a.layout h
      exact ⟨act, _, _, _, g, fun _ m => List.mem_append_left _ (sub m)⟩
    · obtain ⟨act, _, _, _, g, sub⟩ := ih h
      exact ⟨act, _, _, _, g, fun _ m => List.mem_append_right _ (sub m)⟩

theorem adapter_pending (b : Build t reg w inputs) {s d p x ascii sig}
    (h : Job.install s d p ∈ b.files.jobs) (pending : p.pending = some (x, ascii, sig)) :
    ∃ c, b.world.lookup (s.key x) = some ⟨sig.scheme, c⟩ := by
  obtain ⟨_, _, _, _, block, sub⟩ := following_files b.files h
  have found : (s.install p d.val).pending.lookup x = some sig := by
    simp [Scope.install, pending, Scope.specify]
  have hg := discharge block found
  exact discharged b hg sub

private theorem family_discharged (b : Build t reg w inputs) {s ds u js x sig}
    (block : Layout t s ds u js) (sub : js ⊆ b.files.jobs) (found : s.pendingFamilies.lookup x = some sig) :
    ∃ a, b.world.familyAt (s.key x) = some a ∧ sig.profile = a.profile := by
  obtain ⟨sc, _, _, mem, hx, path, hp⟩ := discharge_family block found
  obtain ⟨_, _, f, _, provided, _⟩ := installs b.files (sub mem)
  obtain ⟨_, a, _, hk, agrees⟩ := provided x hx
  rw [Scope.key, path] at hk
  exact ⟨a.map f.hom, hk, agrees sig hp⟩

theorem family_pending (b : Build t reg w inputs) {s d p x ascii sig}
    (h : Job.install s d p ∈ b.files.jobs) (pending : p.pendingFamily = some (x, ascii, sig)) :
    ∃ a, b.world.familyAt (s.key x) = some a ∧ sig.profile = a.profile := by
  obtain ⟨_, _, _, _, block, sub⟩ := following_files b.files h
  have found : (s.install p d.val).pendingFamilies.lookup x = some sig := by
    simp [Scope.install, pending]
  exact family_discharged b (s := s.install p d.val) block sub found

theorem scoped_spec (b : Build t reg w inputs) {n ascii ty}
    (h : InSources inputs k (.spec n ascii ty)) :
    (∃ ns sig c, SpecifiesIn ns ty sig ∧ b.world.lookup (k ++ [n.val]) = some ⟨sig.scheme, c⟩) ∨
      Adapted b.world k (.spec n ascii ty) := by
  obtain ⟨s, _, _, _, _, rfl, _, block, sub⟩ := source_at b h
  cases block with
  | step a rest =>
    cases a with
    | install _ _ _ valid => exact .inr ⟨s, _, _, rfl, valid, installs b.files (sub (List.mem_cons_self ..))⟩
    | inactive g => cases g
    | @spec _ _ _ sig _ _ hs | @scopedSpec _ _ _ sig _ _ _ hs =>
      obtain ⟨c, hc⟩ := discharged b (discharge rest (x := n.val) (sig := sig) List.lookup_cons_self) sub
      exact .inl ⟨_, sig, c, hs, hc⟩

theorem scoped_value (b : Build t reg w inputs) {ts binding}
    (h : InSources inputs k (.value (.plain ts binding))) (ht : selected t ts = true) :
    (∃ n e ns spec, bindingRhs binding = some (n, e) ∧ Defines b.world (k ++ [n.val]) ns spec e) ∨
      Adapted b.world k (.value (.plain ts binding)) := by
  obtain ⟨s, _, _, _, _, rfl, _, block, sub⟩ := source_at b h
  cases block with
  | step a _ =>
    cases a with
    | install _ _ _ valid => exact .inr ⟨s, _, _, rfl, valid, installs b.files (sub (List.mem_cons_self ..))⟩
    | inactive g => cases ht.symm.trans g
    | value _ hb _ _ => exact .inl ⟨_, _, _, _, hb, definitions b.files (sub (List.mem_cons_self ..))⟩

theorem source_spec (b : Development t inputs) {n ascii ty} (h : InSources inputs k (.spec n ascii ty)) :
    ∃ sig ns e, Specifies ty sig ∧ Defines b.world (k ++ [n.val]) ns (some sig) e := by
  obtain ⟨s, _, _, _, _, rfl, hm, block, sub⟩ := source_at b h
  obtain ⟨sig, ns, e, g, mem⟩ := specified block hm
  exact ⟨sig, ns, e, g, definitions b.files (sub mem)⟩

theorem source_value (b : Development t inputs) {ts binding} (h : InSources inputs k (.value (.plain ts binding)))
    (ht : selected t ts = true) :
    ∃ n e ns spec, bindingRhs binding = some (n, e) ∧ Defines b.world (k ++ [n.val]) ns spec e := by
  obtain ⟨s, _, _, _, _, rfl, hm, block, sub⟩ := source_at b h
  cases block with
  | step hd _ =>
    cases hd with
    | install enabled => cases hm.symm.trans enabled
    | inactive g => cases ht.symm.trans g
    | value _ hb _ _ =>
      exact ⟨_, _, _, _, hb, definitions b.files (sub (List.mem_cons_self ..))⟩

private theorem claim_at {kind ts n e} (h : At mode t k (.claim kind ts n e) jobs)
    (ht : selected t (claimTargets kind ts) = true) :
    ∃ ns, Job.claim (k ++ [n.val]) ns kind e ∈ jobs := by
  obtain ⟨s, _, _, _, _, rfl, _, block, sub⟩ := h
  cases block with
  | step hd _ =>
    cases hd with
    | install _ _ bad => cases bad
    | inactive g | inactiveClaim g => cases ht.symm.trans g
    | claim => exact ⟨s.visible, sub (List.mem_cons_self ..)⟩

theorem layout_claim {s ds u kind ts n e} (block : Layout t s ds u jobs)
    (h : Occurs (.claim kind ts n e) s.path ds k) (ht : selected t (claimTargets kind ts) = true) :
    ∃ ns, Job.claim (k ++ [n.val]) ns kind e ∈ jobs :=
  claim_at (locate block rfl h) ht

theorem source_claim (b : Build t reg w inputs) {kind ts n e} (h : InSources inputs k (.claim kind ts n e))
    (ht : selected t (claimTargets kind ts) = true) :
    ∃ c ∈ b.obligations, c.key = k ++ [n.val] ∧ c.kind = kind ∧ c.source = e := by
  obtain ⟨ns, mem⟩ := claim_at (source_at b h) ht
  have incl : Job.claim (k ++ [n.val]) ns kind e ∈ b.files.obligations.map Obligation.job := by
    rw [obligations]
    exact List.mem_filter.mpr ⟨mem, rfl⟩
  obtain ⟨c, hc, eq⟩ := List.mem_map.mp incl
  obtain ⟨name, _, label, body⟩ := Job.claim.inj eq
  exact ⟨c, hc, name, label, body⟩

private theorem layout_install_origin {s ds u sc decl p} (block : Layout t s ds u jobs)
    (mem : Job.install sc decl p ∈ jobs) :
    Occurs decl.val s.path ds sc.path ∧ active t decl.val ∧ p.valid sc ∧ p.matchesSpec decl.val := by
  induction block with
  | done => cases mem
  | @step _ d _ _ _ _ _ hd _ ih =>
    rcases List.mem_append.mp mem with h | h
    · cases d
      cases hd with
      | install _ on _ valid names =>
        cases List.mem_singleton.mp h
        exact ⟨.head, on, valid, names⟩
      | value | claim => cases List.mem_singleton.mp h
      | _ => cases h
    · obtain ⟨h, rest⟩ := ih h
      rw [path_step hd] at h
      exact ⟨.tail h, rest⟩
  | nest _ _ _ hb hr =>
    rcases List.mem_append.mp mem with h | h
    · obtain ⟨h, rest⟩ := hb h
      exact ⟨.nest h, rest⟩
    · obtain ⟨h, rest⟩ := hr h
      exact ⟨.tail h, rest⟩

private theorem files_install_origin {reg w fs out v s decl p} (files : Files t reg w fs out v)
    (mem : Job.install s decl p ∈ files.jobs) :
    InSources fs s.path decl.val ∧ active t decl.val ∧ p.valid s ∧ p.matchesSpec decl.val := by
  induction files with
  | nil => cases mem
  | cons a _ ih =>
    rcases List.mem_append.mp mem with h | h
    · obtain ⟨h, rest⟩ := layout_install_origin a.layout h
      exact ⟨⟨_, List.mem_cons_self .., a.name, a.named, h⟩, rest⟩
    · obtain ⟨⟨f, hf, occ⟩, rest⟩ := ih h
      exact ⟨⟨f, List.mem_cons_of_mem _ hf, occ⟩, rest⟩

theorem install_origin (b : Build t reg w inputs) {s decl p} (mem : Job.install s decl p ∈ b.files.jobs) :
    InSources inputs s.path decl.val ∧ active t decl.val ∧ p.valid s ∧ p.matchesSpec decl.val := by
  obtain ⟨⟨f, hf, occ⟩, rest⟩ := files_install_origin b.files mem
  exact ⟨⟨f, b.perm.mem_iff.mpr hf, occ⟩, rest⟩

theorem pending_alias (b : Build t reg w inputs) {s d p y x}
    (job : Job.install s d p ∈ b.files.jobs) (mem : (y, x) ∈ p.pendingAliases) :
    (∃ sig c, s.pending.lookup x = some sig ∧ b.world.lookup (s.key x) = some ⟨sig.scheme, c⟩) ∨
    (∃ sig f, s.pendingFamilies.lookup x = some sig ∧
      b.world.familyAt (s.key x) = some f ∧ sig.profile = f.profile) := by
  have valid := (install_origin b job).2.2.1
  have promised : s.promised x := (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).2 _ mem)).2
  obtain ⟨act, ds, u, js, rest, sub⟩ := following_files b.files job
  have block : Layout t s (d :: ds) u (Job.install s d p :: js) := .step act rest
  have all : Job.install s d p :: js ⊆ b.files.jobs := List.cons_subset.mpr ⟨job, sub⟩
  rcases Bool.or_eq_true_iff.mp promised with h | h
  · obtain ⟨sig, found⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨c, hc⟩ := discharged b (discharge block found) all
    exact .inl ⟨sig, c, found, hc⟩
  · obtain ⟨sig, found⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨f, hf, hp⟩ := family_discharged b block all found
    exact .inr ⟨sig, f, found, hf, hp⟩

theorem familySpec_origin (b : Build t reg w inputs) {ns ty} (found : b.familySpec k = some (ns, ty)) :
    ∃ s n ascii p span sig f, InSources inputs s.path (.spec n ascii ty) ∧
      Job.install s ⟨span, .spec n ascii ty⟩ p ∈ b.files.jobs ∧
      s.visible = ns ∧ s.key n.val = k ∧ p.pendingFamily = some (n.val, ascii, sig) ∧
      b.world.familyAt k = some f ∧ sig.profile = f.profile := by
  obtain ⟨l, job, r, eq, get, _⟩ := List.findSome?_eq_some_iff.mp found
  have mem : job ∈ b.files.jobs := by rw [eq]; simp
  cases job with
  | definition | claim => cases get
  | install s d p =>
    obtain ⟨span, d⟩ := d
    cases d with
    | spec n ascii scheme =>
      cases pending : p.pendingFamily with
      | none => simp [pending] at get
      | some item =>
        obtain ⟨x, y, sig⟩ := item
        obtain ⟨occ, _, _, spelled⟩ := install_origin b mem
        have names := (Bool.and_eq_true_iff.mp spelled).2
        have same : x = n.val ∧ y = ascii := by simpa [pending] using names
        rcases same with ⟨rfl, rfl⟩
        by_cases key : s.key n.val = k
        · simp [pending, key, guard] at get
          obtain ⟨f, hf, hp⟩ := family_pending b mem pending
          cases get.2
          exact ⟨s, n, _, p, span, sig, f, occ, mem, get.1, key, pending, key ▸ hf, hp⟩
        · simp [pending, key, guard] at get
          cases get
    | _ => cases get

variable {ns : Namespace} {kind : Surface.ClaimKind} {e : Surface.Expr}

theorem layout_origin {s ds u} (block : Layout t s ds u jobs)
    (mem : Job.claim k ns kind e ∈ jobs) :
    ∃ path ts n, Occurs (.claim kind ts n e) s.path ds path ∧
      k = path ++ [n.val] ∧ selected t (claimTargets kind ts) = true := by
  induction block with
  | done => cases mem
  | @step _ d _ _ _ _ _ hd _ ih =>
    rcases List.mem_append.mp mem with h | h
    · cases d
      cases hd with
      | claim ht _ =>
        cases List.mem_singleton.mp h
        exact ⟨_, _, _, .head, rfl, ht⟩
      | install | value => cases List.mem_singleton.mp h
      | _ => cases h
    · obtain ⟨path, ts, n, h, g⟩ := ih h
      rw [path_step hd] at h
      exact ⟨path, ts, n, .tail h, g⟩
  | nest _ _ _ hb hr =>
    rcases List.mem_append.mp mem with h | h
    · obtain ⟨path, ts, n, h, g⟩ := hb h
      exact ⟨path, ts, n, .nest h, g⟩
    · obtain ⟨path, ts, n, h, g⟩ := hr h
      exact ⟨path, ts, n, .tail h, g⟩

private theorem files_origin {reg w fs out v} (files : Files t reg w fs out v)
    (mem : Job.claim k ns kind e ∈ files.jobs) :
    ∃ path ts n, InSources fs path (.claim kind ts n e) ∧
      k = path ++ [n.val] ∧ selected t (claimTargets kind ts) = true := by
  induction files with
  | nil => cases mem
  | cons a _ ih =>
    rcases List.mem_append.mp mem with h | h
    · obtain ⟨path, ts, n, h, g⟩ := layout_origin a.layout h
      exact ⟨path, ts, n, ⟨_, List.mem_cons_self .., a.name, a.named, h⟩, g⟩
    · obtain ⟨path, ts, n, ⟨f, hf, occ⟩, g⟩ := ih h
      exact ⟨path, ts, n, ⟨f, List.mem_cons_of_mem _ hf, occ⟩, g⟩

theorem obligation_origin (b : Build t reg w inputs) {c : Obligation b.world} (h : c ∈ b.obligations) :
    ∃ path ts n, InSources inputs path (.claim c.kind ts n c.source) ∧
      c.key = path ++ [n.val] ∧ selected t (claimTargets c.kind ts) = true := by
  have mem : c.job ∈ b.files.obligations.map Obligation.job := List.mem_map_of_mem h
  rw [obligations] at mem
  obtain ⟨path, ts, n, ⟨f, hf, occ⟩, g⟩ := files_origin b.files (List.mem_filter.mp mem).1
  exact ⟨path, ts, n, ⟨f, b.perm.mem_iff.mpr hf, occ⟩, g⟩

end Silmaril.Logic.Lem.Elaboration.Proofs
