module

public import Silmaril.Logic.Lem.Directives.Linker.Field.Whole.Defs
public import Silmaril.Logic.Lem.Reconstruction.Whole.Thms

public section
namespace Silmaril.Logic.Lem.Directives.Linker.Field.Whole.Proofs
open Core Elaboration Reconstruction
open Reconstruction.Whole (Covered operands)
variable {t : Surface.Target} {P : Datatype.Adapter.Prepared} {r q : Rules} {w v : World} {s : Scope}
    {d : Surface.Decl} {p : Publication} {A : Assignment}

theorem union_iff {u z : Frame} (eq : r.target = q.target) :
    OwnsAt P (r.union q eq) u s d p z ↔ OwnsAt P r u s d p z ∧ OwnsAt P q u s d p z := by
  constructor
  · rintro ⟨no, step⟩
    exact ⟨⟨fun h => no (.inl h), fun cs h => step cs (.inl h)⟩,
      ⟨fun h => no (.inr h), fun cs h => eq ▸ step cs (.inr h)⟩⟩
  · rintro ⟨⟨nl, l⟩, ⟨nr, k⟩⟩
    exact ⟨fun h => h.elim nl nr, fun cs h => h.elim (l cs) (eq.symm ▸ k cs)⟩

private theorem step (hr : w.rules = some r) (pol : OwnsAt P r w.frame s d p v.frame)
    (auth : Authorized w v s d p) :
    ∃ cs, Step P r.target w.frame s d.val p v.frame cs ∧ ∀ c ∈ cs, DeclPremise.Lowered (w := w) c := by
  obtain ⟨_, eq, dec⟩ := auth
  cases Option.some.inj (eq.symm.trans hr)
  rcases dec with h | ⟨cs, h, good⟩
  · exact (pol.1 h).elim
  · exact ⟨cs, pol.2 cs h, good⟩

private theorem origin {cs} (rule : Step P t w.frame s d.val p w.frame cs)
    (good : ∀ c ∈ cs, DeclPremise.Lowered (w := w) c)
    (sup : Supplied P t A w s d.val p) : ∃ c : Origin P t A w s d p, c.premises = cs := by
  cases d
  cases rule with
  | ascii on hk ok => exact ⟨.empty rfl (.ascii on hk ok), rfl⟩
  | typed q b on lem => exact ⟨.body q on lem ⟨b, good _ (.head _)⟩, rfl⟩
  | @external dst path xs rep q on token =>
    cases rep with
    | operator | undefined => exact ⟨.empty rfl (.external q on token), rfl⟩
    | special => cases token
    | replacement rhs =>
      obtain ⟨l, val⟩ := rhs
      cases val <;> try contradiction
      obtain ⟨x, eq, ⟨b⟩⟩ := sup
      rw [eq]
      exact ⟨.quoted x on b, rfl⟩

theorem validates (c : Origin P t A w s d p) (frame : v.frame = w.frame) :
    Step P t w.frame s d.val p v.frame c.premises ∧
      ∀ child ∈ c.premises, DeclPremise.Lowered (w := w) child := by
  rw [frame]
  cases c with
  | empty _ h => exact ⟨h, by simp [Origin.premises]⟩
  | quoted q on _ => exact ⟨.external q on rfl, by simp [Origin.premises]⟩
  | body q on lem b =>
    exact ⟨Step.typed (w := w.frame) q b.term on lem, by simpa [Origin.premises, DeclPremise.Lowered, Checked.declPremise] using b.lowers⟩

theorem supplied (c : Origin P t A w s d p) : Supplied P t A w s d.val p := by
  cases c with
  | empty no _ => unfold Supplied; split <;> simp_all [operands]
  | quoted q _ b => exact ⟨q, rfl, ⟨b⟩⟩
  | body q _ h _ => unfold Supplied; split <;> simp_all [tokenOnly]

private theorem trees (c : Origin P t A w s d p) : ∃ xs : c.plan.Trees w s, c.Matches xs := by
  cases c with
  | empty no rule =>
    exact ⟨fun i => (Fin.cast (congrArg List.length no) i).elim0, trivial⟩
  | quoted q on b =>
    refine ⟨fun i _ => ?_, ?_⟩
    · have eq : i = (0 : Fin 1) := Fin.eq_zero i
      subst i; exact b.tree
    · rfl
  | body q on lem b =>
    obtain ⟨e, valid, same⟩ := Expression.checked_tree b
    refine ⟨fun i _ => ?_, ?_⟩
    · have eq : i = (0 : Fin 1) := Fin.eq_zero i
      subst i; exact e
    · exact ⟨valid, same⟩

theorem matches_step {cs} (rule : Step P t w.frame s d.val p v.frame cs)
    (good : ∀ c ∈ cs, DeclPremise.Lowered (w := w) c) (sup : Supplied P t A w s d.val p) :
    ∃ c : Origin P t A w s d p, c.premises = cs ∧ ∃ xs : c.plan.Trees w s, c.Matches xs := by
  rw [rule.frame_eq] at rule
  obtain ⟨c, eq⟩ := origin rule good sup
  exact ⟨c, eq, trees c⟩

theorem readyAt (f : Extension w v) (hr : w.rules = some r) (pol : OwnsAt P r w.frame s d p v.frame)
    (auth : Authorized w v s d p) (sup : Supplied P r.target A w s d.val p) :
    ∃ x : Reconstruction.Whole.Installation (contract P r.target A) f s d p, law _ _ _ x := by
  obtain ⟨_, rule, good⟩ := step hr pol auth
  obtain ⟨c, _, xs, exacts⟩ := matches_step rule good sup
  exact ⟨⟨c.plan, ⟨auth, rule.frame_eq, c, rfl⟩, xs⟩, c, rfl, exacts⟩

end Silmaril.Logic.Lem.Directives.Linker.Field.Whole.Proofs
