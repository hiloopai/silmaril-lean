module

public import Silmaril.Logic.Lem.Directives.Readback.Provenance.Defs

public section
namespace Silmaril.Logic.Lem.Directives.Readback.Provenance.Proofs
open Core Elaboration Standard.VerifiedTargets.Emitted
variable {F G : Fragment} {t : Surface.Target} {ss} {d : Standard.Linked t ss}
  {T : ClaimTable d.development.world F} {p : Profile t G}
  {rows fields : List Fields} (b : Batch T p rows fields)

include b in
theorem route {text A k} (h : p.names.term t text A = some k) :
    ∃ x, (text, x) ∈ p.terms ∧ p.identity x = (k, A) ∧ p.termFields text x ∈ rows := by
  simp only [Profile.names] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i v hv
  have hit := List.mem_filter.mp (hv.symm ▸ List.mem_singleton_self v)
  obtain ⟨txt, x⟩ := v
  obtain ⟨rfl, hx⟩ := of_decide_eq_true hit.2
  refine ⟨x, hit.1, Prod.ext (Option.some.inj h) hx, ?_⟩
  rw [b.valid.2.1]
  exact List.mem_append_right _ (List.mem_map_of_mem hit.1)

include b in
theorem carrier {text tag} (h : p.names.ty t text = some tag) :
    ∃ c ∈ p.types, c.text = text ∧ c.tag = tag ∧ p.carrierFields c ∈ rows := by
  simp only [Profile.names] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i c hc
  obtain ⟨hit, e⟩ := List.mem_filter.mp (hc.symm ▸ List.mem_singleton_self c)
  refine ⟨c, hit, of_decide_eq_true e, Option.some.inj h, ?_⟩
  rw [b.valid.2.1]
  exact List.mem_append_left _ (List.mem_map_of_mem hit)

theorem token {text} {r : Ref F 0} (h : p.names.term t text r.type = some (T.names.name r))
    (unique : T.names.find (T.names.name r) r.type = some r) : b.origin r := by
  obtain ⟨x, hx, same, row⟩ := route b h
  obtain ⟨y, hy, hit⟩ := List.mem_map.mp (same ▸ b.seen.1 _ hx)
  obtain ⟨c, hc, ref⟩ := List.mem_flatMap.mp hy
  have e := (Subject.claim c.subject).resolved c.read.checked.decoded y ref
  obtain ⟨key, ty⟩ := Prod.mk.inj hit
  rw [key, ty, unique] at e
  exact ⟨text, x, hx, same, row, unique, c, hc, Option.some.inj e ▸ ref⟩

theorem origin {r : Ref F 0} (h : r ∈ T.names.instances) : b.origin r := by
  obtain ⟨⟨text, x⟩, hx, eq⟩ := List.mem_map.mp (b.total.2 _ h)
  obtain ⟨s, hs, same⟩ := List.mem_map.mp (eq ▸ b.seen.1 _ hx)
  obtain ⟨a, ha, hit⟩ := List.mem_flatMap.mp hs
  have memb := (Subject.claim a.subject).uses a.read.checked.decoded hit
  have unique := (Subject.claim a.subject).resolved a.read.checked.decoded s hit
  cases List.inj_on_of_nodup_map b.total.1 memb h same
  exact ⟨text, x, hx, eq, b.valid.2.1.symm ▸ List.mem_append_right _ (List.mem_map_of_mem hx), unique, a, ha, hit⟩

private def globals {n} : Core.Linked F 0 n → List (Ref F 0)
  | .global r => [r]
  | .lam _ v => globals v
  | .app f x => globals f ++ globals x
  | _ => []

private theorem erased {n} {Γ : Ctx 0 n} {A} (v : Term F Γ A) :
    globals v.erase = ToHOL.refs v := by
  induction v <;> simp_all only [Term.erase, globals, ToHOL.refs]

private theorem written {n names e} {v : Core.Linked F 0 n}
    (h : Written p.names T.names t names e v) : ∀ r ∈ globals v, b.origin r := by
  induction h with
  | token a k => simpa [globals] using token b a k
  | arg => simp [globals]
  | app _ _ l r => exact List.forall_mem_append.mpr ⟨l, r⟩
  | paren _ ih => exact ih

private theorem abstracts {n names xs e} {v : Core.Linked F 0 n}
    (h : Abstracts p.names T.names t e names xs v) : ∀ r ∈ globals v, b.origin r := by
  induction h with
  | body h => exact written b h
  | bind _ ih => exact ih

theorem replacement {A B} {v : Term F Fin.elim0 B} (u : TermUse p.names T.names d.development A v) :
    ∀ r ∈ ToHOL.refs v, b.origin r := by
  rw [← erased]
  generalize dv : v.erase = term
  have h := dv ▸ u.written
  generalize u.site.decl.val = node at h
  cases h with
  | body _ _ _ h => exact abstracts b h
  | infixOp _ h => exact written b h

end Silmaril.Logic.Lem.Directives.Readback.Provenance.Proofs
