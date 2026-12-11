module

public import Silmaril.Logic.Lem.Recursion.Examples.Out10.Recovery
public import Silmaril.Logic.Lem.Recursion.Nominal.Standard

namespace Silmaril.Logic.Lem.Recursion.Examples.Out10.Proofs
open Core Indreln Indreln.Source
open Elaboration (World Frame Scope Extension)
variable {w v : World} {s : Scope} {ms : List Surface.Relation} {rs : List Surface.Rule}

private def PublicBlock (s : Scope) (v : Elaboration.Frame) (same : v.types = w.types)
    {P : Comparison.Profile} (B : Block w.frag P.sig) : Prop :=
  letI := w.types
  ∀ i, ∃ z : v.frag.Const ⟨P.params, predicateTypes P.sig i⟩,
    v.lookup (s.key (B.names i)) = some ⟨_, z⟩ ∧
    ∀ δ, v.runtimeAt same _ z δ = characteristic (B.denotes w.runtime δ) i

private theorem reindex {P Q : Comparison.Profile} (e : P = Q)
    (B : Block w.frag P.sig) (same : v.types = w.types) (ok : PublicBlock s v.frame same B) :
    PublicBlock s v.frame same (Comparison.reindex e B) := by cases e; exact ok

private theorem exported {z : Symbols w} {g : Group w s ms rs}
    (agree : Matches z g) (h : Adapter.Represents g v.frame) (same : v.types = w.types) :
    PublicBlock (P := Comparison.profile (block z)) s v.frame same (block z) := by
  obtain ⟨ht, f, _, ok, hk⟩ := h
  have all : PublicBlock (P := Comparison.profile g.block) s v.frame same g.block :=
    fun i => ⟨_, hk ⟨_, .rel i⟩, ok.1 i⟩
  exact agree.clauses ▸ reindex agree.profile g.block same all

private theorem global_map {F G : Fragment} (f : Hom F G) {d : Nat} {Γ : Ctx 0 d}
    {a : Ty 0} (x : F.Const ⟨0, a⟩) :
    (Binders.global (Γ := Γ) x).map f = Binders.global (f _ x) := by
  have aux (r : Ref F 0) (t : Ty 0) (e : r.type = t) :
      (r.term (Γ := Γ) e).map f = (r.map f).term e := by cases e; rfl
  exact aux _ _ _

private theorem pair_map (f : Hom w.frag v.frag) {d : Nat} {Γ : Ctx 0 d} (a b : Term w.frag Γ tm) :
    (pair a b).map f = pair (a.map f) (b.map f) := by
  simp only [Atom.map, pair]
  congr 1; funext j; split <;> rfl

private def Keeps (a b : Elaboration.Frame) : Prop :=
  ∃ (e : b.types = a.types) (f : Hom a.frag b.frag),
    @Model.reduct a.types _ _ f (b.runtimeAt e) = a.runtime ∧ ∀ k c, a.lookup k = some c → b.lookup k = some (c.map f)

private theorem keeps (h : Extension w v) : Keeps w.frame v.frame :=
  ⟨h.types_eq, h.hom, h.runtime_reduct, fun _ _ => h.lookup⟩

private theorem map_block (f : Hom w.frag v.frag) (z : Symbols w) (u : Symbols v)
    (found : ∀ k c, w.lookup k = some c → v.lookup k = some (c.map f)) :
    (block z).map f = block u := by
  have sym {name : String} {t : Ty 0} (a : Named w name t) (b : Named v name t) :
      f _ a.sym = b.sym := eq_of_heq (Sigma.mk.inj (Option.some.inj ((found _ _ a.found).symm.trans b.found))).2
  simp only [Block.map, block, List.map_cons, List.map_nil, Rule.map, ax, left, right, Premise.map,
    pair_map, application, Term.map, global_map, sym z.lam u.lam, sym z.app u.app,
    sym z.subst u.subst, sym z.isVal u.isVal]

private theorem at_carrier (u : Symbols v) {D : TypeModel} (ht : v.types = D)
    (r : v.frag.Const ⟨0, predicateTypes sig 0⟩)
    (eq : v.runtimeAt ht _ r Fin.elim0 = characteristic ((block u).denotes (v.runtimeAt ht) Fin.elim0) 0) :
    letI := v.types
    v.runtime _ r Fin.elim0 = characteristic ((block u).denotes v.runtime Fin.elim0) 0 := by
  cases ht; exact eq

private theorem public_predicate {z : Symbols w} {g : Group w s ms rs}
    (agree : Matches z g) (known : Adapter.Represents g v.frame) (ok : Keeps w.frame v.frame)
    (path : s.path = ["Out10"]) (u : Symbols v) :
    letI := v.types
    ∃ r : Named v "reduce" reduction, r.value Fin.elim0 = characteristic ((block u).denotes v.runtime Fin.elim0) 0 := by
  let _ := w.types
  obtain ⟨same, f, red, hk⟩ := ok
  change v.types = w.types at same
  change Hom w.frag v.frag at f
  obtain ⟨r, found, val⟩ := exported agree known same (0 : Fin 1)
  change v.lookup (s.path ++ ["reduce"]) = some ⟨_, r⟩ at found
  rw [path] at found
  refine ⟨⟨r, found⟩, at_carrier u same r ?_⟩
  have eq := (block z).denotes_map f (v.runtimeAt same) Fin.elim0
  rw [map_block f z u hk] at eq
  change (v.runtimeAt same).reduct f = w.runtime at red
  rw [red] at eq
  rw [eq]
  exact val Fin.elim0

public theorem named {t d} (e : Evidence t w s d)
    (known : Adapter.Represents e.witnesses.group.linked v.frame)
    {v₀ : World} (ext : Extension v₀ v) (eq : v₀.frame = w.frame) (u : Symbols v) :
    ∃ r : Named v "reduce" reduction, Exact u r := by
  let _ := v.types
  have path : s.path = ["Out10"] := by
    have h := e.site
    unfold request at h
    split at h
    · simp only [Bool.and_eq_true] at h
      exact eq_of_beq h.1.1.1.1.1
    · cases h
  obtain ⟨r, hr⟩ := public_predicate e.witnessRules known (eq ▸ keeps ext) path u
  refine ⟨r, fun a b => ?_⟩
  rw [hr]
  exact iff_of_eq (congrArg (fun X : Relations v.types sig Fin.elim0 =>
    (fun j => if j = 0 then a else b) ∈ X 0) (relations_characteristic ((block u).denotes v.runtime Fin.elim0)))

public theorem any_named (z : Symbols w) (h : ∃ r : Named w "reduce" reduction, Exact z r)
    (s : Named w "reduce" reduction) : Exact z s := by
  obtain ⟨⟨sym, found⟩, ok⟩ := h
  cases s with
  | mk c hit =>
    have eq : c = sym := eq_of_heq (Sigma.mk.inj (Option.some.inj (hit.symm.trans found))).2
    cases eq
    exact ok

variable (z : Symbols w) (x : Name w.types) (a u : Value w.types)
public theorem beta (h : valueTest z u) :
    (fun j => if j = 0 then applyTerm z (lambda z x a) u else substitute z u x a) ∈
      (block z).denotes w.runtime Fin.elim0 0 := by
  let _ := w.types
  let ρ : Env Fin.elim0 (ax z).locals.types := Fin.cases x (Fin.cases a (fun _ => u))
  have step := (block z).closed_denotes w.runtime Fin.elim0 (ax z) (.head _) ρ
  have guard : (ax z).premise.holds w.runtime Fin.elim0 ((block z).denotes w.runtime Fin.elim0) ρ := by
    simp only [ax, Indreln.Premise.holds, Term.eval]
    exact h
  have hit := step guard
  have args : ((ax z).head.fact w.runtime Fin.elim0 ρ).2 =
      (fun j => if j = 0 then applyTerm z (lambda z x a) u else substitute z u x a) := by
    funext j
    simp only [Atom.fact, ax, pair]
    split <;> simp only [application, Term.eval]
    · erw [Nominal.read_global, Nominal.read_global]; rfl
    · erw [Nominal.read_global]; rfl
  exact args ▸ hit

end Silmaril.Logic.Lem.Recursion.Examples.Out10.Proofs
