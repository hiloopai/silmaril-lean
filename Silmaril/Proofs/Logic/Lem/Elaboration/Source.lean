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

theorem source_claim (b : Build t reg w inputs) {kind ts n e} (h : InSources inputs k (.claim kind ts n e))
    (ht : selected t (claimTargets kind ts) = true) :
    ∃ c ∈ b.claims, c.key = k ++ [n.val] ∧ c.kind = kind ∧ c.source = e := by
  obtain ⟨s, _, _, _, _, rfl, hm, block, sub⟩ := source_at b h
  cases block with
  | step hd _ =>
    cases hd with
    | install _ _ bad => cases bad
    | inactive g | inactiveClaim g => cases ht.symm.trans g
    | claim =>
      let job := Job.claim (s.key n.val) s.visible kind e
      have mem : job ∈ b.files.claims.map Claim.job := by
        rw [claims]
        exact List.mem_filter.mpr ⟨sub (List.mem_cons_self ..), rfl⟩
      obtain ⟨c, hc, eq⟩ := List.mem_map.mp mem
      obtain ⟨name, _, label, body⟩ := Job.claim.inj eq
      exact ⟨c, hc, name, label, body⟩

variable {ns : Namespace} {kind : Surface.ClaimKind} {e : Surface.Expr}

private theorem layout_origin {s ds u} (block : Layout t s ds u jobs)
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

theorem claim_origin (b : Build t reg w inputs) {c : Claim b.world} (h : c ∈ b.claims) :
    ∃ path ts n, InSources inputs path (.claim c.kind ts n c.source) ∧
      c.key = path ++ [n.val] ∧ selected t (claimTargets c.kind ts) = true := by
  have mem : c.job ∈ b.files.claims.map Claim.job := List.mem_map_of_mem h
  rw [claims] at mem
  obtain ⟨path, ts, n, ⟨f, hf, occ⟩, g⟩ := files_origin b.files (List.mem_filter.mp mem).1
  exact ⟨path, ts, n, ⟨f, b.perm.mem_iff.mpr hf, occ⟩, g⟩

end Silmaril.Logic.Lem.Elaboration.Proofs
