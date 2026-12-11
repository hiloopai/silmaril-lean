module

public import Silmaril.Logic.Lem.Datatype.Nested.Link.Read
public import Silmaril.Logic.Lem.Reconstruction.Whole.Meaning

/-! # Source meaning of matches at the actual obligation origins -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Nested.Link.Matching
open Elaboration Reconstruction.Whole
variable {S : Nested.Family} {D : Core.TypeModel} {h : S.Realizes D} {xs : S.Tag → String}
  {ledger : Source.Env} {t : Surface.Target} {fs}
  (b : DevelopmentWith (policy h xs ledger t) D fs)
  (u : GoalTree (alignment h xs ledger t) b.world)

noncomputable def direct : u.Meaning u.claim.origin.types :=
  meaning h xs ledger t u.claim.origin u.saved.ns u.saved.params

theorem realized : u.Realized (Development.runtime u.claim.origin) (direct b u) := by
  have hr : u.claim.origin.rules.isSome := by rw [← u.claim.extension.rules_eq, b.files.extension.rules_eq]; rfl
  exact ⟨u.claim.origin.dataLaw hr, u.claim.origin.listsLaw hr, realizes h xs ledger t _ _ _⟩

theorem truth {c : Claim b.world} (eq : u.claim = c.obligation) :
    u.Holds (Development.runtime u.claim.origin) (direct b u) ↔ c.run = true := by
  rw [← u.origin_iff _ _ (realized b u), ← Development.obligation_origin, eq, Development.concrete_iff]

/-- Transfer either sign of a named source assertion along both corridors. -/
theorem targets {q : Core.Sentence b.world.frag} (eq : u.claim.sentence = q) {P : Prop}
    (value : u.Holds (Development.runtime u.claim.origin) (direct b u) ↔ P) :
    (∀ V, ((Development.hol4 V).I.obj (Development.adapted b)).Entails ∅
        (HOL4.FromLem.Family.sentence V q) ↔ P) ∧
      ((Development.isabelle.I.obj (Development.adapted b)).Entails ∅
        (ToIsabelle.translate q) ↔ P) := by
  obtain ⟨hol, isa⟩ := u.targets b _ (realized b u)
  subst q
  exact ⟨fun V => (hol V).trans value, isa.trans value⟩

theorem member {k} (q : Shallow.NamedClaim b k)
    (x : BatchTree (profile h xs ledger t) t fs (Reconstruction.eraseBuild b))
    (ok : x.Matches (alignment h xs ledger t)) :
    ∃ g ∈ goals b x ok, g.claim = q.claim.obligation := by
  have mem := b.obligation_mem (List.mem_of_find?_eq_some q.found)
  rw [← goals_eq b x ok] at mem
  exact List.mem_map.mp mem

end Silmaril.Logic.Lem.Datatype.Nested.Link.Matching
