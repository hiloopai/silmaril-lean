module

public import Silmaril.Logic.Lem.CrossTarget.Defs

namespace Silmaril.Logic.Lem.CrossTarget.Proofs
open Elaboration
attribute [local instance] Elaboration.instDecidableEqSpan
variable {ss : Sources} {t : Surface.Target} {h : Spine .hol ss} {i : Spine .isabelle ss}

private theorem resolved {d : Spine t ss} {k l ts b xs as}
    (mem : (k, ⟨l, .value (.plain ts b)⟩) ∈ declarations d.source.inputs)
    (unique : (atSpan d.source.inputs l).length = 1)
    (owners : ∀ j ∈ d.jobs, owns as j)
    (found : d.patterns.namesAt l = some xs) :
    d.Destructured k ⟨l, .value (.plain ts b)⟩ xs ∧ ∀ x ∈ xs, primary as (k ++ [x]) = k ++ [x] := by
  obtain ⟨r, hit, eq⟩ := Option.map_eq_some_iff.mp found
  have check := List.find?_some hit
  have sp : r.1 = l := of_decide_eq_true check
  obtain ⟨j, hj, job⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some hit)
  cases j with
  | definition | claim => cases job
  | install s decl p =>
    obtain ⟨⟨pat, rhs⟩, lhs, rfl⟩ := Option.map_eq_some_iff.mp job
    change decl.span = l at sp
    obtain ⟨f, hf, n, hn, _, src, pre, _, _, _, bs, _⟩ := d.development.install_site hj
    have hd : decl ∈ s.block := by rw [bs]; simp
    have a : (s.path, decl) ∈ atSpan d.source.inputs l :=
      List.mem_filter.mpr ⟨declarations_mem hf hn src hd, by simp [sp]⟩
    have c : (k, ⟨l, .value (.plain ts b)⟩) ∈ atSpan d.source.inputs l :=
      List.mem_filter.mpr ⟨mem, by simp⟩
    obtain ⟨y, hy⟩ := List.length_eq_one_iff.mp unique
    rw [hy, List.mem_singleton] at a c
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (a.trans c.symm)
    have canonical := owners _ hj
    simp only [owns, lhs, decide_eq_true_eq] at canonical
    obtain ⟨rfl, keys⟩ := canonical
    subst xs
    exact ⟨⟨s, pat, rhs, rfl, lhs, rfl, hj, d.development.installed hj⟩, keys⟩

public theorem destructured {manual k l ts b} (ok : Spine.SelectionChecks h i manual)
    (src : (k, ⟨l, .value (.plain ts b)⟩) ∈ declarations h.source.inputs)
    (pat : bindingRhs b = none ∨ h.patterns.namesAt l ≠ none ∨ i.patterns.namesAt l ≠ none) :
    ∃ xs, h.Destructured k ⟨l, .value (.plain ts b)⟩ xs ∧ i.Destructured k ⟨l, .value (.plain ts b)⟩ xs ∧
      ∀ x ∈ xs, Site.mk (k ++ [x]) l .ordinary ts ∈ h.rows i ∧ BinderTypes h.world i.world (k ++ [x]) := by
  let rows := jointSites h.source.inputs h.patterns i.patterns h.world i.world k ⟨l, .value (.plain ts b)⟩
  have member : ∀ r ∈ rows, r.atPrimary (h.aliases i) ∈ h.rows i :=
    fun _ m => List.mem_map_of_mem (List.mem_flatMap.mpr ⟨_, src, m⟩)
  have good : Site.mk k l .unsupported ts ∉ rows := fun bad => ok.source.named _ (member _ bad) rfl
  cases a : h.patterns.namesAt l <;> cases c : i.patterns.namesAt l
  · have missing : bindingRhs b = none := by simpa [a, c] using pat
    simp [rows, jointSites, a, c, sites, inactiveBindings, missing] at good
  · simp [rows, jointSites, a, c] at good
  · simp [rows, jointSites, a, c] at good
  · rename_i xs ys
    by_cases check : xs = ys ∧ (atSpan h.source.inputs l).length = 1 ∧
        ∀ x ∈ xs, BinderTypes h.world i.world (k ++ [x])
    · obtain ⟨rfl, unique, types⟩ := check
      have inputs := Except.ok.inj (h.source.parsed.symm.trans i.source.parsed)
      obtain ⟨left, canon⟩ := resolved src unique (fun j hj => ok.owners j (List.mem_append_left _ hj)) a
      obtain ⟨right, _⟩ := resolved (inputs ▸ src) (inputs ▸ unique)
        (fun j hj => ok.owners j (List.mem_append_right _ hj)) c
      refine ⟨xs, left, right, fun x hx => ⟨?_, types x hx⟩⟩
      have m : Site.mk (k ++ [x]) l .ordinary ts ∈ rows := by
        simp only [rows, jointSites, a, c, unique, true_and, ite_eq_left types]
        exact List.mem_map_of_mem hx
      simpa [Site.atPrimary, canon x hx] using member _ m
    · simp [rows, jointSites, a, c, check] at good

public theorem namedRow {path ts b x rhs} (src : h.Named i path (.value (.plain ts b)))
    (name : bindingRhs b = some (x, rhs)) :
    ∃ l, Site.mk (path ++ [x.val]) l .ordinary ts ∈ h.jointInventory i := by
  obtain ⟨l, mem, a, c⟩ := src
  refine ⟨l, List.mem_flatMap.mpr ⟨_, mem, ?_⟩⟩
  simp [jointSites, a, c, sites, inactiveBindings, name, List.mem_eraseDups]

end Silmaril.Logic.Lem.CrossTarget.Proofs
