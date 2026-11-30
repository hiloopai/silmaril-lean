module

public import Silmaril.Semantics.CallComponent.Defs

public section

namespace Silmaril.Semantics.CallComponent.Proofs

variable {Node Site Kind Part : Type} {g : Graph Node Site Kind} {c : Component Node Site}
  {e : Event Node Site Kind} {parts : Part → Component Node Site} {owner : Node → Part}

theorem incoming (valid : c.Valid g) (event : g.Admits e)
    (outside : e.origin.caller ∉ c.members) (inside : e.target ∈ c.members) :
    c.HasEntry (some e.origin.key) e.target := by
  obtain ⟨_, _, _, _, _, _, ingress, _⟩ := valid
  obtain ⟨row, listed, origin, admits⟩ := event
  simpa only [origin] using ingress row listed (origin ▸ outside) e.target inside admits

theorem outgoing (valid : c.Valid g) (event : g.Admits e)
    (inside : e.origin.caller ∈ c.members) (outside : e.target ∉ c.members) :
    c.Outgoing g e := by
  classical
  obtain ⟨_, _, _, _, _, _, _, egress⟩ := valid
  obtain ⟨row, listed, origin, admits⟩ := event
  have ports := egress row listed (origin ▸ inside)
  refine ⟨inside, outside, row, listed, origin, ?_⟩
  by_cases known : e.target ∈ row.targets
  · exact .inl ⟨known, ports.1 e.target known outside⟩
  · have opened := admits.resolve_left known
    exact .inr ⟨known, opened, ports.2 opened⟩

theorem outgoing_admitted (h : c.Outgoing g e) : g.Admits e := by
  obtain ⟨_, _, row, listed, origin, covers⟩ := h
  exact ⟨row, listed, origin, covers.elim (Or.inl ∘ And.left) (fun opened => .inr opened.2.1)⟩

theorem open_imports (valid : c.Valid g) : c.OpenImports g := by
  obtain ⟨_, _, _, _, _, _, _, egress⟩ := valid
  exact fun row listed inside opened => (egress row listed inside).2 opened

theorem lift_open_imports (partition : Partition g parts owner) (graphValid : g.Valid)
    (valid : ∀ p, (parts p).Valid g) :
    ∀ row ∈ g.sites, row.openTargets = true →
      (parts (owner row.origin.caller)).HasImport row.origin.key none := by
  intro row listed opened
  have inside := (partition _ _).mpr ⟨graphValid.2.2 row listed, rfl⟩
  exact open_imports (valid _) row listed inside opened

theorem lift_events (partition : Partition g parts owner) (valid : ∀ p, (parts p).Valid g)
    (actual : Event Node Site Kind → Prop)
    (callers : ∀ e, actual e → e.origin.caller ∈ g.nodes)
    (localEvents : ∀ p e, actual e → e.origin.caller ∈ (parts p).members →
      e.target ∈ (parts p).members → g.Admits e)
    (crossing : ∀ p e, actual e → e.origin.caller ∈ (parts p).members →
      e.target ∉ (parts p).members → (parts p).Outgoing g e) :
    ∀ e, actual e → g.Admits e ∧
      ((parts (owner e.origin.caller)).Internal g e ∨
        ((parts (owner e.origin.caller)).Outgoing g e ∧ (e.target ∈ g.nodes →
          owner e.target ≠ owner e.origin.caller ∧
          (parts (owner e.target)).HasEntry (some e.origin.key) e.target))) := by
  classical
  intro e occurs
  have source := (partition e.origin.caller (owner e.origin.caller)).mpr
    ⟨callers e occurs, rfl⟩
  by_cases target : e.target ∈ (parts (owner e.origin.caller)).members
  · have admitted := localEvents _ e occurs source target
    exact ⟨admitted, .inl ⟨source, target, admitted⟩⟩
  · have outbound := crossing _ e occurs source target
    have admitted := outgoing_admitted outbound
    refine ⟨admitted, .inr ⟨outbound, ?_⟩⟩
    intro inventoried
    have different : owner e.target ≠ owner e.origin.caller := fun h =>
      target ((partition _ _).mpr ⟨inventoried, h⟩)
    have outside : e.origin.caller ∉ (parts (owner e.target)).members := fun h =>
      different ((partition _ _).mp h).2.symm
    exact ⟨different, incoming (valid _) admitted outside ((partition _ _).mpr ⟨inventoried, rfl⟩)⟩

theorem invariant_along_calls {State : Type} (invariant : State → Prop)
    (step : State → Event Node Site Kind → State → Prop)
    (classify : ∀ before e after, step before e after →
      (parts (owner e.origin.caller)).Internal g e ∨ (parts (owner e.origin.caller)).Outgoing g e)
    (localEvents : ∀ before e after, step before e after →
      (parts (owner e.origin.caller)).Internal g e → invariant before → invariant after)
    (crossing : ∀ before e after, step before e after →
      (parts (owner e.origin.caller)).Outgoing g e → invariant before → invariant after)
    {before after : State}
    (path : Relation.ReflTransGen (fun src dst => ∃ e, step src e dst) before after)
    (initial : invariant before) : invariant after := by
  induction path with
  | refl => exact initial
  | tail _ transition ih =>
    obtain ⟨event, occurs⟩ := transition
    exact (classify _ event _ occurs).elim
      (fun localStep => localEvents _ event _ occurs localStep ih)
      (fun crossingStep => crossing _ event _ occurs crossingStep ih)

end Silmaril.Semantics.CallComponent.Proofs
