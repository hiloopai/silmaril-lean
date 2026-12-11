module

public import Silmaril.Logic.Lem.Library.Word.Compatibility.Recovery.Defs
public import Silmaril.Logic.Lem.Standard.Thms
public import Silmaril.Logic.Lem.Library.Word.Agreement.Joint.Defs

public section
namespace Silmaril.Logic.Lem.Library.Word.Compatibility.Recovery.Proofs
open Core Elaboration
variable (p : Standard.Prepared .hol) {r : Rules} {op : BitOp}

theorem absent : find? .hol (Symbol.compat32 op).key = none := by
  cases op <;> (try cases ‹LogicOp›) <;> (try cases ‹Shift›) <;> decide +kernel

theorem excludes {w v s l x ty}
    (key : s.key x.val = (Symbol.compat32 op).key)
    (h : p.rules.declaration w s ⟨l, .spec x none ty⟩ (Symbol.compat32 op).publication v ∨
      ∃ cs, p.rules.declarationStep w s ⟨l, .spec x none ty⟩ (Symbol.compat32 op).publication v cs) : False := by
  have law := p.wordSpec key h
  generalize hp : (Symbol.compat32 op).publication = pub at law
  cases law with
  | symbol origin _ _ =>
    cases origin with
    | intro found _ _ _ _ _ _ _ => rw [p.selected, key, absent] at found; cases found
  | inactive => cases congrArg Publication.values hp
  | site _ empty _ => cases (congrArg Publication.values hp).trans empty

variable {fs : List Surface.File} {ops : List BitOp} {same : (rules ops p).target = r.target}
  (b : DevelopmentWith ((rules ops p).union r same) p.types fs)

theorem installed {s l x ty} (only : Delegates p r)
    (job : Job.install s ⟨l, .spec x none ty⟩ (Symbol.compat32 op).publication ∈ b.files.jobs)
    (found : find? .isabelle (s.key x.val) = some (.compat32 op)) :
    op ∈ ops ∧ s.block.all allowed ∧ Origin .isabelle s (.compat32 op) (.spec x none ty) ∧
      (Symbol.compat32 op).Realized p.backend (Standard.wordProfile p.size) p.types b.world.frame := by
  have matchKey := List.find?_some found
  have key : s.key x.val = (Symbol.compat32 op).key := (eq_of_beq (Bool.and_eq_true_iff.mp matchKey).2).symm
  obtain ⟨w, i, tail, _⟩ := b.installed job
  have hr := (i.extension.comp tail).rules_eq.symm.trans b.files.extension.rules_eq
  obtain ⟨_, reg, law⟩ := i.justified
  cases Option.some.inj (reg.symm.trans hr)
  rcases law with (law | other) | ⟨cs, no | other, _⟩
  · obtain ⟨o, mem, guard, origin, _, _, value⟩ := law
    have e : o = op := by
      cases origin with
      | intro k _ _ _ _ _ _ _ => exact Symbol.compat32.inj (Option.some.inj (k.symm.trans found))
    subst o
    exact ⟨mem, guard, origin, value.map tail⟩
  · exact (excludes p key (only _ _ _ _ _ _ _ key (.inl other))).elim
  · exact no.elim
  · exact (excludes p key (only _ _ _ _ _ _ _ key (.inr ⟨cs, other⟩))).elim

theorem supplied (only : Delegates p r)
    (h : b.files.jobs.any (Agreement.declares .isabelle (.compat32 op))) :
    op ∈ ops ∧ (Symbol.compat32 op).Realized p.backend (Standard.wordProfile p.size) p.types b.world.frame := by
  obtain ⟨_, hj, hs⟩ := List.any_eq_true.mp h
  unfold Agreement.declares at hs
  split at hs
  · obtain ⟨rfl, found⟩ := of_decide_eq_true hs
    obtain ⟨mem, _, _, value⟩ := installed p b only hj found
    exact ⟨mem, value⟩
  · cases hs

theorem isa {q : Standard.Prepared .isabelle} {k fs} (d : DevelopmentWith k q.types fs)
    (only : Delegates q k) (h : d.files.jobs.any (Agreement.declares .isabelle (.compat32 op))) :
    (Symbol.compat32 op).Realized q.backend (Standard.wordProfile q.size) q.types d.world.frame := by
  obtain ⟨_, hj, hs⟩ := List.any_eq_true.mp h
  unfold Agreement.declares at hs
  split at hs
  · obtain ⟨rfl, found⟩ := of_decide_eq_true hs
    have hit := List.find?_some found
    have eq := (eq_of_beq (Bool.and_eq_true_iff.mp hit).2).symm
    exact (q.wordIn d hj found (fun _ _ h => only _ _ _ _ _ _ _ eq h)).2
  · cases hs

theorem native {u P D A r fs path} {e : Symbol} {d : DevelopmentWith r A fs}
    (v : Shallow.Value d path e.scheme) (k : v.key = e.key)
    (h : Symbol.Realized u P D e d.world.frame) (δ : TyEnv e.scheme.arity) :
    HEq (v.apply δ) (e.meaning u P D δ) := by
  obtain ⟨hd, rest⟩ := h
  have eq : A = P.types D := d.files.extension.types_eq.symm.trans hd
  subst A
  exact heq_of_eq (Symbol.shallow_eq v k ⟨hd, rest⟩ δ)

end Silmaril.Logic.Lem.Library.Word.Compatibility.Recovery.Proofs
