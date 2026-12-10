module

public import Silmaril.Proofs.Calculi.ForspITree.Observe
public import Silmaril.Calculi.Forsp.Thms

/-! # Connect a tree body to the independent step rules -/

@[expose] public section
namespace Silmaril.Calculi.ForspITree.Proofs
open Forsp Elgot
open ForspTyped.Partial (result)

variable {S D P W : Type}

theorem classifyResult (v : Outcome S D P W) : classify (result v) = .inl v := by
  cases v with
  | ok => rfl
  | error e => cases e; rfl

theorem classifyInj : Function.Injective (@classify S D P W) := by
  intro r t he
  cases r <;> cases t <;> simp_all [classify]

variable [DecidableEq S] (g : Rules S W)

/-- A deterministic local round independent of all primitive interpretations. -/
def Local (c : ListConfig S D P W) (r : ListResult S D P W) : Prop :=
  body g c = ITree.ret (classify r) ∧ ∀ spec t, Step g spec c t ↔ r = t

/-- Every possible answer, including faults, is represented by a continuation. -/
def Request (c : ListConfig S D P W) (p : P)
    (k : Reply S D P W → ListResult S D P W) : Prop :=
  body g c = ITree.vis (.prim p c.store) (fun a => ITree.ret (classify (k a))) ∧
    ∀ spec t, Step g spec c t ↔ ∃ a, spec p c.store a ∧ k a = t

theorem layer (c : ListConfig S D P W) :
    (∃ r, Local g c r) ∨ ∃ p k, Request g c p k := by
  cases hd : dispatch g c with
  | transition r =>
    exact .inl ⟨r, by rw [body, hd], fun _ _ => step_transition_iff hd⟩
  | request p rest =>
    exact .inr ⟨p, Forsp.resume rest c.kont, by rw [body, hd], fun _ _ => step_request_iff hd⟩

theorem bodyIff (spec : PrimSpec S D P W) (c : ListConfig S D P W) (r : ListResult S D P W) :
    Returns spec (body g c) (classify r) ↔ Step g spec c r := by
  rcases layer g c with ⟨t, he, hs⟩ | ⟨p, k, he, hs⟩
  · rw [he, returnsRet, hs, classifyInj.eq_iff]
  · rw [he, returnsVis, hs]
    simp only [returnsRet, classifyInj.eq_iff]

theorem unfoldTree (c : ListConfig S D P W) :
    denote g c = (body g c >>= Sum.elim ITree.ret (denote g)) :=
  congrFun (ITree.iterate_fixpoint (body g)) c

theorem residualResult (v : Outcome S D P W) : residual g (result v) = ITree.ret v := by
  rw [residual, classifyResult]; rfl

variable {g} {c d : ListConfig S D P W} {r : ListResult S D P W}
variable {p : P} {k : Reply S D P W → ListResult S D P W}

theorem Local.tree (h : Local g c r) : denote g c = residual g r := by
  rw [unfoldTree, h.1]
  exact pure_bind _ _

theorem Request.tree (h : Request g c p k) :
    denote g c = ITree.vis (.prim p c.store) (fun a => residual g (k a)) := by
  rw [unfoldTree, h.1, ITree.vis_bind]
  congr 1
  funext a
  exact pure_bind _ _

theorem silentStep (h : Step g (fun _ _ _ => False) c r) : denote g c = residual g r := by
  rcases layer g c with ⟨_, hl⟩ | ⟨_, _, ha⟩
  · rw [hl.tree, (hl.2 _ _).mp h]
  · obtain ⟨_, hf, _⟩ := (ha.2 _ _).mp h
    exact hf.elim

theorem forcePrim (p : P) (rest : Obj S D P) (st : ListStore S D P W)
    (frames : List (Obj S D P × Env S D P)) :
    denote g ⟨.force (.prim p) rest, st, frames⟩ =
      ITree.vis (.prim p st) (fun a => residual g (Forsp.resume rest frames a)) := by
  apply Request.tree
  exact ⟨rfl, fun _ _ => step_dispatch_iff⟩

def Quiet (g : Rules S W) (c d : ListConfig S D P W) : Prop := Local g c (.more d)

def Ready (g : Rules S W) (c : ListConfig S D P W) : Prop :=
  (∃ v, Local g c (result v)) ∨ ∃ p k, Request g c p k

theorem readyOrQuiet (g : Rules S W) (c : ListConfig S D P W) :
    Ready g c ∨ ∃ d, Quiet g c d := by
  rcases layer g c with ⟨r, hr⟩ | h
  · cases r with
    | more d => exact .inr ⟨d, hr⟩
    | done s => exact .inl (.inl ⟨.ok s, hr⟩)
    | error e s => exact .inl (.inl ⟨.error (e, s), hr⟩)
  · exact .inl (.inr h)

end Silmaril.Calculi.ForspITree.Proofs
