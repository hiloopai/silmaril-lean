module

public import Silmaril.Logic.Lem.Directives.Linker.Field.Whole.Defs
public import Silmaril.Logic.Lem.Standard.Thms
public import Silmaril.Logic.Lem.Reconstruction.Whole.Thms

public section
namespace Silmaril.Logic.Lem.Directives.Linker.Field.Whole.Proofs
open Core Elaboration Reconstruction
open Reconstruction.Whole (Covered operands)
variable {t : Surface.Target} {P : Datatype.Adapter.Prepared} {w v : World} {s : Scope}
    {d : Surface.Decl} {p : Publication} {A : Assignment}

theorem step (a : Standard.Prepared t) (hr : w.rules = some a.rules)
    (form : IsDirective d.val) (auth : Authorized w v s d p) :
    ∃ cs, Step a.groups t w.frame s d.val p v.frame cs ∧ ∀ c ∈ cs, DeclPremise.Lowered (w := w) c := by
  obtain ⟨r, eq, dec⟩ := auth
  cases Option.some.inj (eq.symm.trans hr)
  have pol := a.fieldPolicy (w := w.frame) (v := v.frame) (s := s) (pub := p) form
  rcases dec with h | ⟨cs, h, good⟩
  · exact (pol.1 h).elim
  · exact ⟨cs, pol.2 cs h, good⟩

private theorem origin {cs} (rule : Step P t w.frame s d.val p w.frame cs)
    (good : ∀ c ∈ cs, DeclPremise.Lowered (w := w) c)
    (sup : Supplied P t A w s d.val p) : Nonempty (Origin P t A w s d p) := by
  cases d
  cases rule with
  | ascii on hk ok => exact ⟨.empty rfl (.ascii on hk ok)⟩
  | typed q b on lem => exact ⟨.body q on lem ⟨b, good _ (.head _)⟩⟩
  | @external dst path xs rep q on token =>
    cases rep with
    | operator | undefined => exact ⟨.empty rfl (.external q on token)⟩
    | special => cases token
    | replacement rhs =>
      obtain ⟨l, val⟩ := rhs
      cases val <;> try contradiction
      obtain ⟨x, eq, ⟨b⟩⟩ := sup
      rw [eq]
      exact ⟨.quoted x on b⟩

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

theorem ready (a : Standard.Prepared t) (f : Extension w v) (hr : w.rules = some a.rules)
    (form : IsDirective d.val) (auth : Authorized w v s d p) (sup : Supplied a.groups t A w s d.val p) :
    ∃ x : Reconstruction.Whole.Installation (contract a.groups t A) f s d p, law _ _ _ x := by
  obtain ⟨cs, rule, good⟩ := step a hr form auth
  have frame := rule.frame_eq
  rw [frame] at rule
  obtain ⟨c⟩ := origin rule good sup
  obtain ⟨xs, exacts⟩ := trees c
  exact ⟨⟨c.plan, ⟨auth, frame, c, rfl⟩, xs⟩, c, rfl, exacts⟩

end Silmaril.Logic.Lem.Directives.Linker.Field.Whole.Proofs
