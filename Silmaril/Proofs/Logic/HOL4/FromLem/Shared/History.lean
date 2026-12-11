module

public import Silmaril.Logic.HOL4.FromLem.Shared.Translation
import Silmaril.Proofs.Logic.HOL4.FromLem.Shared.Translation

/-! Induction along the original checked extension, in final coordinates. -/

namespace Silmaril.Logic.HOL4.FromLem.Shared.Proofs
open Lem
open Lem.ToHOL.Shared (Entry Row Site collect laws)
open Lem.Standard.VerifiedTargets (inputs keep primitivesOnly includeImports)
open Lem.Elaboration (World Extension Body)
open Lem.Indreln.Binders (global)
open Development.Target (Compilation hol)

variable {F G : Core.Fragment} {n d : Nat} {Γ : Core.Ctx n d} {a : Core.Ty n}

private theorem map_ref (f : Core.Hom F G) (r : Core.Ref F n) (h : r.type = a) :
    (r.term (Γ := Γ) h).map f = (r.map f).term h := by cases h; rfl

private theorem uses_map (D : Decl G → Prop) (f : Core.Hom F G)
    (h : ∀ s c, D ⟨s, f s c⟩) (x : Core.Term F Γ a) :
    OnUses (fun r => D (declaration r)) (x.map f) := by
  induction x with
  | var | bool => trivial
  | global r => exact h _ _
  | app _ _ ih jh => exact ⟨ih, jh⟩
  | lam _ ih => exact ih

variable {u v : World}

private def eqRow (p q : Core.Term G Γ a) : Entry G := ⟨n, .equation p q⟩

/-- Pull the retained inputs back to the start of a segment, then
propagate ordinary agreement forward across that segment. -/
private theorem propagate (D : Decl G → Prop) (e : Extension u v)
    (f : Core.Hom v.frag G) (i : Core.Hom F u.frag)
    (prim : ∀ s c, D ⟨s, f s (keep e i primitivesOnly s c)⟩)
    (step : ∀ k s (c : G.Const s) (rhs : Body G s),
      (k, eqRow (global c) rhs) ∈ Compilation.equationsInto eqRow e f →
      OnUses (fun r => D (declaration r)) rhs → D ⟨s, c⟩) :
    (∀ s c, D ⟨s, f s (e.hom s (i s c))⟩) ∧
      ((∀ s c, D ⟨s, f s (e.hom s c)⟩) → ∀ s c, D ⟨s, f s c⟩) := by
  induction e generalizing F with
  | id | note | replace => exact ⟨prim, id⟩
  | install =>
    refine ⟨fun s c => prim s (.inl c), ?_⟩
    rintro old s (c | c)
    · exact old s c
    · exact prim s (.inr c)
  | add w k s rhs _ _ =>
    refine ⟨prim, ?_⟩
    rintro old sc (c | c)
    · exact old _ c
    · cases c
      apply step k _ _ (rhs.map (Core.Hom.left.comp f))
      · simp only [Compilation.equationsInto, List.mem_singleton]
        unfold global
        erw [map_ref, Core.Term.map_comp]
        rfl
      · exact uses_map D _ old _
  | comp a b ih jh =>
    obtain ⟨p, endStep⟩ := jh f (keep a i primitivesOnly) prim
      (fun k s c rhs h => step k s c rhs (List.mem_append_right _ h))
    obtain ⟨start, midStep⟩ := ih (b.hom.comp f) i p
      (fun k s c rhs h => step k s c rhs (List.mem_append_left _ h))
    exact ⟨start, fun old => endStep (midStep old)⟩

variable {O : TypeOps} {B : Library O} {S : Signature O}
variable {t reg w fs} {b : Elaboration.Build t reg w fs} (L : Scope b B S)
  (M : Core.Interpretation b.world.frag) (N : Model S)

private theorem read_lhs (r : Core.Ref b.world.frag n) (e : r.type = a)
    (h : OnUses (covered b) (r.term (Γ := Fin.elim0) e)) (hr : covered b r) (σ : Fin n → Ty O 0) :
    HEq (((emit L (r.term e) h (Δ := []) (fun i => i.elim0)).subst σ).closed N)
      ((L ⟨declaration r, hr⟩).read N fun i => (ty B (r.args i)).subst σ) := by
  cases e
  exact leaf L N σ ⟨_, ⟨r.sym, hr⟩, r.args⟩ (Δ := []) (@HOL.emptyBoundEnv _ N.families.toHOL)

variable (std : @Standard _ M.types B N.families)
  (hs : hol.Solves b.files.extension M)
  (hn : CategoryTheory.Discrete.mk N ∈ (room S).modelsOf (presentation L).axioms)
include std hs hn

private theorem definition (s : Core.Scheme) (c : b.world.frag.Const s) (rhs : Body b.world.frag s)
    (hl : eqRow (global c) rhs ∈ (collect b).equations.map Prod.snd)
    (τ : Fin s.arity → Ty O 0) (ok : OnUses (Hit L M N τ) rhs) (h : ⟨s, c⟩ ∈ used b) :
    HEq ((L ⟨⟨s, c⟩, h⟩).read N τ) (M.terms s c (params N.families τ)) := by
  let _ := M.types
  let lhs : Body b.world.frag s := global c
  let i : Site b := ⟨eqRow lhs rhs, List.mem_append_left _ hl⟩
  have src := (ToHOL.Shared.solves_iff b M).mpr hs i hl
  have same := (Lem.ToHOL.equation_holds_iff M lhs rhs).mp src (params N.families τ) (fun j => j.elim0)
  have dst := hn _ ⟨i, hl, τ, rfl⟩
  have l : OnUses (covered b) lhs := (Mapping.onUses_iff _ lhs).mpr (fun r hr => covers i r (List.mem_append_left _ hr))
  have u : OnUses (covered b) rhs := (Mapping.onUses_iff _ rhs).mpr (fun r hr => covers i r (List.mem_append_right _ hr))
  let v : Slots B (Fin.elim0 : Core.Ctx s.arity 0) [] := fun j => j.elim0
  let η := @HOL.emptyBoundEnv _ N.families.toHOL
  have eq := (Term.denote_eq_iff ((emit L lhs l v).subst τ) ((emit L rhs u v).subst τ) N η).mp dst
  have first := read_lhs L N ⟨s, c, Core.Ty.param⟩ s.body.subst_id l h τ
  have next := eval L M N τ std rhs u ok v (fun j => j.elim0) η (fun j => j.elim0)
  exact first.symm.trans ((heq_of_eq eq).trans (next.trans ((heq_of_eq same.symm).trans
    ((Core.Ref.mk _ c Core.Ty.param).eval_term s.body.subst_id M.terms _ _))))

public theorem aligned (input : Inputs L M N) : Aligned L M N := by
  let D (k : Decl b.world.frag) := ∀ (i : Site b) r, r ∈ i.val.2.refs →
    declaration r = k → ∀ σ, Hit L M N σ r
  let f := includeImports b.files.extension
  have prim s c : D ⟨s, f s c⟩ := by
    rintro i ⟨sc, sym, args⟩ hr eq σ
    have e : sc = s := congrArg Sigma.fst eq
    subst sc
    have id : sym = f s c := eq_of_heq (Sigma.mk.inj eq).2
    subst sym
    exact ⟨covers i _ hr, input i ⟨_, c, args⟩ hr σ⟩
  have all : ∀ s c, D ⟨s, c⟩ := by
    suffices both : (∀ s c, D ⟨s, b.files.extension.hom s c⟩) ∧
        ((∀ s c, D ⟨s, b.files.extension.hom s c⟩) → ∀ s c, D ⟨s, c⟩) from both.2 both.1
    apply propagate D b.files.extension (.id _) (.id _) prim
    intro k s c rhs mem ready
    have hl : eqRow (global c) rhs ∈ (collect b).equations.map Prod.snd := List.mem_map_of_mem mem
    let site : Site b := ⟨_, List.mem_append_left _ hl⟩
    have ok (τ : Fin s.arity → Ty O 0) : OnUses (Hit L M N τ) rhs :=
      (Mapping.onUses_iff _ _).mpr fun r hr =>
        (Mapping.onUses_iff _ _).mp ready r hr site r (List.mem_append_right _ hr) rfl τ
    rintro i ⟨sc, sym, args⟩ hr eq σ
    cases eq
    exact ⟨covers i _ hr, definition L M N std hs hn sc sym rhs hl _ (ok _) _⟩
  exact fun i r hr => all _ _ i r hr rfl

end Silmaril.Logic.HOL4.FromLem.Shared.Proofs
