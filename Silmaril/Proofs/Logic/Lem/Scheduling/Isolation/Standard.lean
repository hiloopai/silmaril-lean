module

public import Silmaril.Logic.Lem.Scheduling.Isolation.Chains
public import Silmaril.Logic.Lem.Standard.Defs

public section
namespace Silmaril.Logic.Lem.Elaboration.Scheduling.Isolation.Proofs
open Surface (File)

private theorem parsed_files {ss : Sources} {fs} (h : parseSources ss = .ok fs) :
    ss.flatMap (fun x => (Surface.parseFileNamed x.1 x.2).toOption.toList) = fs := by
  induction ss generalizing fs with
  | nil => cases h; rfl
  | cons s ss ih =>
    obtain ⟨name, text⟩ := s
    unfold parseSources at h
    simp only [List.mapM_cons, ← parseSources.eq_1] at h
    cases hf : Surface.parseFileNamed name text with
    | error => rw [hf] at h; cases h
    | ok f =>
      cases hr : parseSources ss with
      | error => rw [hf, hr] at h; cases h
      | ok rest =>
        rw [hf, hr] at h; cases h
        rw [List.flatMap_cons, ih hr, hf]; rfl

theorem parsed_perm {l r : Sources} (h : l.Perm r) {fs gs}
    (ok : parseSources l = .ok fs) (ok' : parseSources r = .ok gs) : fs.Perm gs := by
  rw [← parsed_files ok, ← parsed_files ok']
  exact (h.map _).flatten

variable {t : Surface.Target} {ss l r : Sources} {a : Standard.Linked t ss}
    {b : Standard.Linked t (ss ++ l)} {c : Standard.Linked t (ss ++ r)}
    {xs : List File} {k : Key}

private theorem continued (ok : Standard.linkAfter a l = .ok b) :
    ∃ (fs : List File) (next : DevelopmentWith a.prepared.rules a.prepared.types (a.source.inputs ++ fs))
      (parsed : parseSources (ss ++ l) = .ok (a.source.inputs ++ fs)),
      parseSources l = .ok fs ∧ Elaboration.linkAfter a.prepared.hooks a.development fs = .ok next ∧
      b = ⟨a.prepared, _, parsed, next⟩ := by
  unfold Standard.linkAfter at ok
  split at ok
  · cases ok
  · rename_i fs hf
    cases hb : Elaboration.linkAfter a.prepared.hooks a.development fs with
    | error => rw [hb] at ok; cases ok
    | ok next =>
      rw [hb] at ok
      cases Except.ok.inj ok
      exact ⟨fs, next, _, hf, hb, rfl⟩

theorem standard_jobs (ok : Standard.linkAfter a l = .ok b) (ok' : Standard.linkAfter a r = .ok c)
    (parsed : parseSources l = .ok xs) (ind : Independent xs) (perm : l.Perm r) :
    b.development.files.jobs.Perm c.development.files.jobs := by
  obtain ⟨fs, _, _, hf, hl, rfl⟩ := continued ok
  obtain ⟨_, _, _, hg, hr, rfl⟩ := continued ok'
  cases Except.ok.inj (parsed.symm.trans hf)
  exact after_jobs_perm ind (parsed_perm perm hf hg) hl hr

theorem standard_run (ok : Standard.linkAfter a l = .ok b) (ok' : Standard.linkAfter a r = .ok c)
    (parsed : parseSources l = .ok xs) (ind : Independent xs) (perm : l.Perm r)
    (un : UniqueJob b.development.files.jobs k)
    (h : Shallow.NamedClaim b.development k) (g : Shallow.NamedClaim c.development k)
    (det : Determined a.development.world h.claim.job) (p₁ : Ordinary h.claim) (p₂ : Ordinary g.claim) :
    h.claim.run = g.claim.run := by
  obtain ⟨fs, _, _, hf, hl, rfl⟩ := continued ok
  obtain ⟨_, _, _, hg, hr, rfl⟩ := continued ok'
  cases Except.ok.inj (parsed.symm.trans hf)
  exact after_run ind (parsed_perm perm hf hg) hl hr un h g det p₁ p₂

variable {u : World} {px py : Key} {s : Core.Scheme}

theorem standard_value (ok : Standard.linkAfter a l = .ok b) (ok' : Standard.linkAfter a r = .ok c)
    (parsed : parseSources l = .ok xs) (ind : Independent xs) (perm : l.Perm r)
    (chain : Shared a.development.world b.development.files.jobs b.development.world c.development.world u)
    (x : Shallow.Value b.development px s) (y : Shallow.Value c.development py s) (key : x.key = y.key)
    {sym : u.frag.Const s} (found : u.lookup x.key = some ⟨s, sym⟩) :
    HEq x.apply y.apply := by
  obtain ⟨fs, _, _, hf, hl, rfl⟩ := continued ok
  obtain ⟨_, _, _, hg, hr, rfl⟩ := continued ok'
  cases Except.ok.inj (parsed.symm.trans hf)
  exact heq_of_eq (after_value_eq ind (parsed_perm perm hf hg) hl hr chain x y key found)

theorem standard_shared_run (ok : Standard.linkAfter a l = .ok b) (ok' : Standard.linkAfter a r = .ok c)
    (parsed : parseSources l = .ok xs) (ind : Independent xs) (perm : l.Perm r)
    (chain : Shared a.development.world b.development.files.jobs b.development.world c.development.world u)
    (un : UniqueJob b.development.files.jobs k)
    (x : Shallow.NamedClaim b.development k) (y : Shallow.NamedClaim c.development k)
    (det : Determined u x.claim.job) (p₁ : Ordinary x.claim) (p₂ : Ordinary y.claim) :
    x.claim.run = y.claim.run := by
  obtain ⟨fs, _, _, hf, hl, rfl⟩ := continued ok
  obtain ⟨_, _, _, hg, hr, rfl⟩ := continued ok'
  cases Except.ok.inj (parsed.symm.trans hf)
  exact after_shared_run ind (parsed_perm perm hf hg) hl hr chain un x y det p₁ p₂

end Silmaril.Logic.Lem.Elaboration.Scheduling.Isolation.Proofs
