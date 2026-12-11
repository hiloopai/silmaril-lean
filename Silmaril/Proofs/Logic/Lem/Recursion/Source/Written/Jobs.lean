module

public import Silmaril.Logic.Lem.Recursion.Source.Written.Defs
import Silmaril.Proofs.Logic.Lem.Recursion.Source.Written.Scope
import Silmaril.Proofs.Logic.Lem.Recursion.Source.Written.Meaning

public section
namespace Silmaril.Logic.Lem.Recursion.Source.Written.Proofs
open Core
open Elaboration (Scope World Namespace)

variable {ps : List String} {w : World} {env : Scope} {bs : List Binding} {h : Header w env bs ps} {I : TypeModel}
  {src : Binding} {g : Group w.frag h.sig} (rows : ∀ i, Rows h (h.bindings i) (g.rules i))
  {i : Fin h.names.length} {δ : TyEnv ps.length}

private theorem row_source {p : Pattern (h.sig.dom i)} (r : Row h src p (h.sig.cod i)) :
    (∀ t ∈ src.annotation, Elaboration.Annotation.Fits env.visible ps t (h.sig.cod i)) ∧
    Nonempty (Plain h p.locals p.ctx src.body r.rhs.term) := by
  obtain ⟨u, hu⟩ := checked r.rhs
  obtain ⟨ann, t, ht⟩ := unannotate src.annotation src.body u
  exact ⟨ann, ⟨t, ht.trans hu⟩⟩

private theorem match_source {a b} (c : Cases h src a b) :
    Nonempty (Plain h [c.param] (one (.list a)) c.base c.nil.rhs.term) ∧
    Nonempty (Plain h [c.tl, c.hd, c.param] (stepCtx a) c.step c.cons.rhs.term) := by
  obtain ⟨z, hz⟩ := checked c.nil.rhs
  obtain ⟨v, hv⟩ := checked c.cons.rhs
  exact ⟨⟨z, hz⟩, ⟨v, hv⟩⟩

private theorem mem_pair {α β : Type} {R : α → β → Prop} {xs ys}
    (h : List.Forall₂ R xs ys) {x : α} (hx : x ∈ xs) : ∃ y ∈ ys, R x y := by
  obtain ⟨j, rfl⟩ := List.get_of_mem hx
  exact ⟨_, List.get_mem _ _, h.get j.isLt (lt_of_lt_of_eq j.isLt h.length_eq)⟩

include rows in
theorem covered (hs : src ∈ bs) : Nonempty (Job h g src) := by
  obtain ⟨i, hi⟩ := List.get_of_mem (h.covers src hs)
  have hb : src ∈ h.bindings i := List.mem_filter.mpr ⟨hs, beq_iff_eq.mpr hi.symm⟩
  rcases rows i with direct | ⟨t, _, e, c, single, hr⟩
  · obtain ⟨_, hc, p, r, rfl⟩ := direct.elim (fun z => mem_pair z hb)
      (fun z => mem_pair z (List.mem_reverse.mpr hb))
    obtain ⟨ann, ⟨u⟩⟩ := row_source r
    exact ⟨i, hi.symm, _, _, .row p r hc ann u⟩
  · rw [single, List.mem_singleton] at hb
    subst t
    obtain ⟨⟨z⟩, ⟨v⟩⟩ := match_source c
    exact ⟨i, hi.symm, _, _, .cases e c hr z v⟩

private theorem pattern_env {a b} (r : Rules w.frag h.sig a b) (v : Val δ a)
    (c : Clause w.frag h.sig a b) (hc : c = (r.select δ v).toClause) :
    ∃ ρ, c.pattern.eval builtinModel δ ρ = v := by
  subst c
  exact ⟨_, r.pattern_select δ v⟩

private theorem input_surj {a d : Ty ps.length} (e : .list a = d) (v : Val δ d) :
    ∃ xs, Cases.input e δ xs = v := by
  cases e; exact ⟨v, rfl⟩

include rows in
theorem reaches (x : Key h.sig δ) :
    ∃ src ∈ bs, ∃ (j : Job h g src) (ρ : Env δ j.ctx), ⟨j.member, j.rhs.input δ ρ⟩ = x := by
  obtain ⟨i, arg⟩ := x
  rcases rows i with direct | ⟨src, _, e, c, single, hr⟩
  · have hm := (g.rules i).select_mem δ arg
    have hit : ∃ src ∈ h.bindings i, Corresponds h src ((g.rules i).select δ arg).toClause := by
      rcases direct with z | z
      · exact mem_pair z.flip hm
      · obtain ⟨src, hs, hp⟩ := mem_pair z.flip hm
        exact ⟨src, List.mem_reverse.mp hs, hp⟩
    obtain ⟨src, hs, p, r, hc⟩ := hit
    obtain ⟨hb, hn⟩ := List.mem_filter.mp hs
    obtain ⟨ann, ⟨u⟩⟩ := row_source r
    obtain ⟨ρ, hv⟩ := pattern_env _ arg r.clause hc
    exact ⟨src, hb, ⟨i, eq_of_beq hn, _, _, .row p r (hc.symm ▸ hm) ann u⟩, ρ, congrArg (Sigma.mk i) hv⟩
  · have hs : src ∈ h.bindings i := by rw [single]; exact List.mem_singleton_self _
    obtain ⟨hb, hn⟩ := List.mem_filter.mp hs
    obtain ⟨⟨z⟩, ⟨v⟩⟩ := match_source c
    obtain ⟨xs, he⟩ := input_surj e arg
    exact ⟨src, hb, ⟨i, eq_of_beq hn, _, _, .cases e c hr z v⟩,
      (emptyEnv δ).push (a := .list _) xs, congrArg (Sigma.mk i) he⟩

include rows in
theorem equations_iff (ns : Namespace) (N : Model (w.frag.sum h.sig.fragment))
    (data : (N.reduct Hom.left).reduct w.data = Data.model)
    (lists : (N.reduct Hom.left).reduct w.lists = Lists.model) :
    Equations ns g N ↔ g.Valid N := by
  rw [g.valid_iff]
  constructor
  · intro eq δ
    funext x
    obtain ⟨src, hs, j, ρ, rfl⟩ := reaches rows x
    exact (unfolding data lists δ j.rhs ρ).symm.trans (eq src hs j δ ρ).symm
  · intro sol src _ j δ ρ
    exact (congrFun (sol δ) ⟨j.member, j.rhs.input δ ρ⟩).symm.trans (unfolding data lists δ j.rhs ρ).symm

end Silmaril.Logic.Lem.Recursion.Source.Written.Proofs
