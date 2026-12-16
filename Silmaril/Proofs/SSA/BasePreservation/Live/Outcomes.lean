module

public import Silmaril.SSA.BasePreservation.Live.Defs

/-! Outcomes of a one-name producer. Uses Neel Krishnaswami's sound
replacement rule with the forwarding continuation. -/

public section

namespace SSA.BasePreservation.Live.Proofs

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard Escape SepAlg
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Δ : Ctx sig} (s : Site N)

variable {γ : (model N).env s.Γ} {p f w : Heap N}

theorem outcomes (d : s.produce.Valid) (h : p ∈ s.P.sat γ) (j : Join p f w) :
    (model N).M.OutIs (s.c.den γ) w (specOut s.Q γ f) := by
  let ret : RTm (model N) (s.A :: s.Γ) (.arr s.A) .reg := .app .stoup (.var .z)
  have e := AgreeReg.replace (F := .emp) Std.equivariant Std.noInvent Heap.w1
    (fun x => ⟨x, rfl⟩) d s.nb s.exactPre s.uniquePost ret
  rw [SSA.Std.star_emp] at e
  have he := e γ p h f w j
  have hr : (RTm.lam ret).den γ = Tree.ret := by
    funext x
    simp only [ret, RTm.den, Model.val, Model.var]
  change (model N).M.out (Tree.bind (s.c.den γ) ((RTm.lam ret).den γ)) w =
    (model N).M.out ((RTm.specTm s.P s.Q).den γ) w at he
  rw [hr, Tree.bind_ret] at he
  obtain ⟨hf, hd, hx⟩ := outIs_specTm (Q := s.Q) Std.equivariant Std.noInvent Heap.w1 s.exactPre γ h j
  obtain ⟨ff, eq⟩ := Machine.out_eq_iff.mp he.symm
  exact ⟨fun a => hf (ff.mpr a), fun a => hd ((eq hf).2.mpr a), fun o => ((eq hf).1 o).symm.trans (hx o)⟩

private theorem unique (o o' : Res N ((model N).ty s.A × Heap N))
    (h : o ∈ specOut s.Q γ f) (h' : o' ∈ specOut s.Q γ f) : o = o' := by
  obtain ⟨_, _, _, _, hy, hyf, hv, j, rfl⟩ := specOut_canon Heap.w1 s.uniquePost h
  obtain ⟨_, _, _, _, hz, hzf, hu, k, rfl⟩ := specOut_canon Heap.w1 s.uniquePost h'
  exact spec_unique Heap.w1 s.uniquePost hy hyf hz hzf hv j hu k

theorem exists_unique (d : s.produce.Valid) (h : p ∈ s.P.sat γ) (j : Join p f w) :
    ∃! o, (model N).M.ExitsTo (s.c.den γ) w o := by
  obtain ⟨_, hd, hx⟩ := outcomes s d h j
  obtain ⟨o, ho⟩ := (((d γ).2 .nb s.nb).1 p h f w j).2.1.resolve_left hd
  exact ⟨o, ho, fun i hi => unique s i o ((hx i).mp hi) ((hx o).mp ho)⟩

theorem read_only (d : s.produce.Valid) (hr : s.ε₀.ro) : ReturnsUnbound s := by
  intro γ p hp
  have j := join_emp p
  obtain ⟨_, hd, _⟩ := outcomes s d hp j
  obtain ⟨x, hx, _⟩ := (((d γ).2 .ro hr).1 p hp emp p j).2.resolve_left (fun h => hd h.1)
  exact ⟨x, p, hx⟩

/-- An admitted pair for any fresh witness is realized, up to restriction. -/
theorem realized (d : s.produce.Valid) (hp : p ∈ s.P.sat γ) {y : N} (hy : y ∉ supp γ)
    {x : (model N).ty s.A} {q : Heap N} (hq : q ∈ s.Q.sat ((γ, y), x)) :
    (model N).M.ExitsTo (s.c.den γ) p (Res.mk {y} (x, q)) := by
  apply ((outcomes s d hp (join_emp p)).2.2 _).mpr
  apply specOut_intro s.uniquePost hy _ hq (join_comm (join_emp q))
  rw [NomSepAlg.supp_emp]
  exact Finset.notMem_empty _

/-- Supply an admitted output for any chosen fresh witness. -/
theorem at_name (d : s.produce.Valid) (hp : p ∈ s.P.sat γ) {a : N} (ha : a ∉ supp γ) :
    ∃ (x : (model N).ty s.A) (q : Heap N), q ∈ s.Q.sat ((γ, a), x) := by
  obtain ⟨o, ho, _⟩ := exists_unique s d hp (join_emp p)
  have hc := ((outcomes s d hp (join_emp p)).2.2 o).mp ho
  obtain ⟨b, x, q, _, hb, _, hq, _, _⟩ := specOut_canon Heap.w1 s.uniquePost hc
  let π := FinPerm.swap b a
  have he : π • γ = γ := smul_eq_of_fixes_supp fun c hc =>
    FinPerm.swap_apply_of_ne_of_ne (fun e => hb (e ▸ hc)) (fun e => ha (e ▸ hc))
  have hs := s.Q.smul_mem π _ q hq
  change π • q ∈ s.Q.sat ((π • γ, π b), π • x) at hs
  rw [he, show π b = a from FinPerm.swap_apply_left b a] at hs
  exact ⟨_, _, hs⟩

theorem unbound_iff (d : s.produce.Valid) (hp : p ∈ s.P.sat γ) {y : N} (hy : y ∉ supp γ)
    {x : (model N).ty s.A} {q : Heap N} (hq : q ∈ s.Q.sat ((γ, y), x)) :
    Unbound s γ p ↔ y ∉ supp (x, q) := by
  have he := realized s d hp hy hq
  constructor
  · rintro ⟨z, v, hz⟩
    have hu := (exists_unique s d hp (join_emp p)).unique he hz
    exact Finset.disjoint_singleton_left.mp (Res.eq_of_mk_eq_mk_empty hu).2
  · intro hn
    refine ⟨x, q, ?_⟩
    have eq : Res.mk {y} (x, q) = Res.mk ∅ (x, q) := Res.mk_congr fun a ha => by
      simp only [Finset.mem_singleton, Finset.notMem_empty, iff_false]
      exact fun h => hn (h ▸ ha)
    rwa [eq] at he

end SSA.BasePreservation.Live.Proofs
