module

public import Silmaril.Calculi.ForspTyped.Defs
public import Silmaril.Calculi.ForspTyped.Partial.Thms
import Silmaril.Proofs.Calculi.ForspTyped.Representation
import Silmaril.Proofs.Calculi.ForspTyped.Primitives

/-! # Fundamental lemma for lexical Forsp stack transformations -/

namespace Silmaril.Calculi.ForspTyped.Proofs

open Forsp.Reference
open Forsp (Runs Step graph)

variable {Γ Δ : Ctx} {s t : Shape} {body rest : Value} {st : State}
variable {x : Env Γ × s.Meaning}

/-- Deliver the result of a typed prefix to its suffix. This also handles
the invocation of a closure whose entire body is the prefix. -/
private theorem deliver (p : Code Γ s Δ t) (hb : Relabel (p.emit rest) body)
    (h : Related Γ s x st) :
    ∃ k out n, Relabel rest k ∧ Silent st.world out.world ∧
      Related Δ t (p.denote x) out ∧
      Runs rules (graph handler) n ⟨.code body, st, []⟩ (.more ⟨.code k, out, []⟩) := by
  induction p generalizing body rest st with
  | skip => exact ⟨body, st, 0, hb, silent_refl _, h, .zero⟩
  | seq f g ih ig =>
    obtain ⟨k, mid, n, hk, hw, hm, run⟩ := ih hb h
    obtain ⟨k', out, m, hk', hw', ho, run'⟩ := ig hk hm
    exact ⟨k', out, n + m, hk', silent_trans hw hw', ho, run.append run'⟩
  | num n =>
    cases hb with
    | pair hl hk =>
      cases hl
      exact ⟨_, ⟨st.env, .data n :: st.stack, st.world⟩, 1, hk, silent_refl _,
        ⟨h.1, _, _, rfl, rfl, h.2⟩, (Step.literal rfl).single⟩
  | quote lit =>
    cases hb with
    | pair hq htail =>
      cases hq
      cases htail with
      | pair hl hk =>
        exact ⟨_, ⟨st.env, _ :: st.stack, st.world⟩, 1, hk, silent_refl _,
          ⟨h.1, _, _, rfl, literal_rel lit hl, h.2⟩, Step.quote.single⟩
  | bind key ok =>
    cases hb with
    | pair hq htail =>
      cases hq
      cases htail with
      | pair hx htail =>
        cases hx
        cases htail with
        | pair hp hk =>
          cases hp
          obtain ⟨e, vs, w⟩ := st
          obtain ⟨he, v, tail, rfl, hv, ht⟩ := h
          have pop : Forsp.lookup "pop" e = some (.prim .pop) :=
            (lookup_reserved he (by decide)).trans rfl
          exact ⟨_, ⟨(key, v) :: e, tail, w⟩, 3, hk, silent_refl w,
            ⟨⟨ok, _, _, rfl, hv, he⟩, ht⟩,
            .step .quote (.step (.resolve (by decide) pop) (Step.next rfl).single)⟩
  | @get Γ s key a ref =>
    cases hb with
    | pair hq htail =>
      cases hq
      cases htail with
      | pair hx htail =>
        cases hx
        cases htail with
        | pair hp hk =>
          cases hp
          obtain ⟨_, v, find, hv⟩ := read_ref ref h.1
          have push : Forsp.lookup "push" st.env = some (.prim .push) :=
            (lookup_reserved h.1 (by decide)).trans rfl
          refine ⟨_, ⟨st.env, v :: st.stack, st.world⟩, 3, hk, silent_refl _,
            ⟨h.1, _, _, rfl, hv, h.2⟩, .step .quote (.step (.resolve (by decide) push)
            (Step.next ?_).single)⟩
          simp [graph, handler, Forsp.pushName, find]
  | word ref ok =>
    cases hb with
    | pair hx hk =>
      cases hx
      obtain ⟨ne, v, find, hv⟩ := read_ref ref h.1
      exact ⟨_, ⟨st.env, v :: st.stack, st.world⟩, 2, hk, silent_refl _,
        ⟨h.1, _, _, rfl, hv, h.2⟩, .step (.resolve ne find) (Step.passive (passive ok hv)).single⟩
  | thunk block ih =>
    cases hb with
    | @pair _ code _ _ _ _ hc hk =>
      have spine := (relabel_spine hc).trans (emit_spine block rfl)
      refine ⟨_, ⟨st.env, .closure code st.env st.world.fresh :: st.stack,
        (rules.alloc st.world).2⟩, 1, hk, silent_alloc _, ⟨h.1, _, _, rfl, ?_, h.2⟩,
        (Step.thunk spine).single⟩
      refine ⟨code, st.env, _, rfl, ?_⟩
      intro args stack w hs
      obtain ⟨k, out, n, hk, hw, ho, run⟩ :=
        ih (x := (x.1, args)) (st := ⟨st.env, stack, w⟩) hc ⟨h.1, hs⟩
      cases hk
      exact ⟨out, Partial.adequacy.mpr ⟨n + 1, run.append (.done .done)⟩, hw, ho.2⟩
  | call ref =>
    cases hb with
    | pair hx hk =>
      cases hx
      obtain ⟨ne, _, find, code, captured, label, rfl, fn⟩ := read_ref ref h.1
      obtain ⟨out, result, hw, hs⟩ := fn x.2 st.stack st.world h.2
      obtain ⟨n, run⟩ := Partial.adequacy.mp result
      exact ⟨_, { out with env := st.env }, n + 2, hk, hw, ⟨h.1, hs⟩,
        .step (.resolve ne find) (.step .call (run.returnTo _ st.env []))⟩
  | op prim =>
    cases hb with
    | pair hx hk =>
      cases hx
      obtain ⟨ne, op, out, find, reply, hw, ho⟩ := op_contract prim h.1 h.2
      exact ⟨_, out, 2, hk, hw, ho, .step (.resolve ne find) (Step.next reply).single⟩

public theorem prefix_run (p : Code Γ s Δ t) (hb : Relabel (p.emit rest) body)
    (h : Related Γ s x st) (frames : List (Value × List (String × Value))) :
    ∃ k out n, Relabel rest k ∧ Silent st.world out.world ∧
      Related Δ t (p.denote x) out ∧
      Runs rules (graph handler) n ⟨.code body, st, frames⟩ (.more ⟨.code k, out, frames⟩) := by
  obtain ⟨k, out, n, hk, hw, ho, run⟩ := deliver p hb h
  exact ⟨k, out, n, hk, hw, ho, run.save_more frames⟩

public theorem fundamental (p : Code Γ s Δ t) (hb : Relabel p.erase body)
    (h : Related Γ s x st) :
    ∃ out, Partial.denote rules (graph handler) body st (.ok out) ∧
      Silent st.world out.world ∧ Related Δ t (p.denote x) out := by
  obtain ⟨k, out, n, hk, hw, ho, run⟩ := deliver p hb h
  cases hk
  exact ⟨out, Partial.adequacy.mpr ⟨n + 1, run.append (.done .done)⟩, hw, ho⟩

end Silmaril.Calculi.ForspTyped.Proofs
