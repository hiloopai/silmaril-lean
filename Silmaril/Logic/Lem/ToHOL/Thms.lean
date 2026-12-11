module

public import Silmaril.Logic.Lem.ToHOL.Defs
import Silmaril.Proofs.Logic.Lem.ToHOL.Compiler

/-! # Lem to the induced family of standard HOL sequent rooms -/

@[expose] public section

namespace Silmaril.Logic.Lem.ToHOL

open Core

variable {F G : Fragment} {n d : Nat} {Γ : Ctx n d} {a : Ty n} {l : Layout n}

theorem refs_map (f : Hom F G) (t : Term F Γ a) : refs (t.map f) = (refs t).map (Ref.map f) :=
  Proofs.refs_map f t

theorem domains_map (f : Hom F G) (t : Term F Γ a) : domains (t.map f) = domains t :=
  Proofs.domains_map f t

/-- Validate a custom allocator using syntax alone. -/
theorem represents_emit (b : Binding F l) (slot : Nat → Ref F n → Nat) (k start : Nat)
    (t : Term F Γ a) (hc : ∀ a ∈ domains t, Covers l.types a)
    (hr : ∀ i r, (refs t)[i]? = some r → b.refs[slot (start + i) r]? = some r) :
    Represents b k t (emit l.types slot k start t) :=
  Proofs.represents_emit b slot k start t hc hr

/-- In a common table with decidable instance equality, use the first matching slot. -/
theorem represents_shared [DecidableEq (Ref F n)] (b : Binding F l) (t : Term F Γ a)
    (hc : ∀ a ∈ domains t, Covers l.types a) (hr : refs t ⊆ b.refs) :
    Represents b 0 t (emit l.types (fun _ r => b.refs.idxOf r) 0 0 t) :=
  represents_emit b _ _ _ t hc (fun _ _ hi => List.getElem?_idxOf (hr (List.mem_of_getElem? hi)))

theorem represents_term (t : Term F Γ a) : Represents (binding t) 0 t (term t) :=
  represents_emit _ _ _ _ t (fun _ h => makeLayout_covers (List.mem_append_right _ h))
    (fun i _ hi => by simpa only [binding, Nat.zero_add] using hi)

def checked (t : Term F Γ a) : HOLLight.Checked (layout t).sig [] (ty (layout t).types a) :=
  Represents.checked (Δ := []) (represents_term t) (fits t)

/-- Read the automatically compiled syntax in the existing shallow embedding. -/
theorem checked_denote {tm : TypeModel} (t : Term F Γ a) (M : Model F)
    (δ : TyEnv n) (ρ : HOLLight.TypeValuation.{0}) (ν : HOLLight.FreeEnv ((binding t).model M δ) ρ) :
    (checked t).denote ((binding t).model M δ) ρ ν .empty =
      encode tm δ ρ ((represents_term t).covers (fits t).covers)
        (t.eval M δ (pull (binding t) M δ ρ (fits t) ν .empty)) :=
  Represents.denote (Δ := []) M δ ρ (represents_term t) (fits t) ν .empty

def sequent (p : Sentence F) : Institution.Metatheory.HOL.Seq (layout p.body).sign :=
  (represents_term p.body).sequent (fits p.body)

def sentence (p : Sentence F) : family.Assertion F :=
  family.atBinding (binding p.body) (sequent p)

theorem sentence_map (f : Hom F G) (p : Sentence F) :
    sentence (p.map f) = family.map f (sentence p) :=
  Proofs.assertion_ext (Proofs.layout_map f p.body) (Proofs.refs_map f p.body)
    rfl (Proofs.term_map f p.body)

theorem sat_iff (M : Interpretation F) (p : Sentence F) :
    family.holds M (sentence p) ↔ p.holds M :=
  forall_congr' fun δ => (represents_term p.body).sat_iff (fits p.body) M.terms δ

/-- The actual target institution includes arbitrary HOL sequents at each
binding. Its models are coherent families indexed by source interpretations. -/
def lower : Silmaril.Inst.Comorphism Core.institution institution :=
  family.lower sentence sentence_map sat_iff

theorem lower_modelExpansive : lower.ModelExpansive :=
  family.lower_modelExpansive sentence sentence_map sat_iff

/-- Consequence between arbitrary sets of assertions, even with unrelated
contexts, layouts and parameter counts. Both sides share a model across premises. -/
theorem entails_iff (ps : Set (Sentence F)) (q : Sentence F) :
    (Core.plain.room F).Entails ps q ↔ (family.plain.room F).Entails (sentence '' ps) (sentence q) :=
  Silmaril.Inst.Comorphism.entails_iff lower lower_modelExpansive F ps q

/-- A sorted certificate gives semantic consequence in the induced rooms.
The source hypotheses are universally closed. -/
theorem entails_of_proves {ps : List (Term F Γ .bool)} {q : Term F Γ .bool}
    (proof : HOL.Proves (Core.ToHOL.ctx F Γ) (ps.map fun p => Core.ToHOL.term p.erase)
      (Core.ToHOL.term q.erase)) :
    (family.plain.room F).Entails (sentence '' {p | p ∈ ps.map Term.close}) (sentence q.close) :=
  (entails_iff _ _).mp (Core.ToHOL.entails_of_proves proof)

namespace Equation

variable (p q : Term F Γ a)

theorem represents_left : Represents (binding p q) 0 p (left p q) :=
  represents_emit _ _ _ _ p
    (fun _ h => makeLayout_covers (List.mem_append_right _ (List.mem_append_left _ h)))
    (fun _ _ hi => by simpa only [binding, Nat.zero_add,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1] using hi)

theorem represents_right : Represents (binding p q) 0 q (right p q) :=
  represents_emit _ _ _ _ q
    (fun _ h => makeLayout_covers (List.mem_append_right _ (List.mem_append_right _ h)))
    (fun i _ hi => by simpa only [binding, List.getElem?_append_right (Nat.le_add_right _ i),
      Nat.add_sub_cancel_left] using hi)

def sequent : Institution.Metatheory.HOL.Seq (layout p q).sign :=
  (represents_left p q).equation (represents_right p q) (fits p q)

end Equation

/-- Universal closure of an equation. No Boolean equality symbol is
required in the Lem fragment. -/
def equation (p q : Term F Γ a) : family.Assertion F :=
  family.atBinding (Equation.binding p q) (Equation.sequent p q)

universe w

theorem Representation.compiled_equation_iff {p q : Term F Γ a} {tm : TypeModel}
    {M : Model F} {δ : TyEnv n} {N : HOLLight.Model.{w} (Equation.layout p q).sig}
    (R : Representation (Equation.binding p q) M δ N) :
    (Institution.Metatheory.HOL.room (Equation.layout p q).sign).Sat (.mk N) (Equation.sequent p q) ↔
      ∀ ξ, p.eval M δ ξ = q.eval M δ ξ :=
  R.equation_iff (Equation.fits p q) (Equation.represents_left p q) (Equation.represents_right p q)

theorem equation_holds_iff (M : Interpretation F) (p q : Term F Γ a) :
    letI := M.types
    family.holds M (equation p q) ↔ ∀ δ ξ, p.eval M.terms δ ξ = q.eval M.terms δ ξ :=
  forall_congr' fun δ => ((Equation.binding p q).representation M.terms δ).compiled_equation_iff

theorem equation_map (f : Hom F G) (p q : Term F Γ a) :
    equation (p.map f) (q.map f) = family.map f (equation p q) :=
  Proofs.assertion_ext (Proofs.equation_layout_map f p q)
    ((congrArg₂ (· ++ ·) (Proofs.refs_map f p) (Proofs.refs_map f q)).trans List.map_append.symm) rfl
    (Proofs.equality_map f p q)

section Composition

open CategoryTheory
open Institution.Metatheory.HOL (room)

variable (T : Targets.Family.{w + 1, w + 1}) (index : ∀ {n}, Layout n → T.Layout n)
  (link : ∀ {n F} {l : Layout n}, Binding F l → T.Bind F (index l))
  (c : ∀ {n} (l : Layout n), room.{w} l.sign ⟶ T.room (index l))

/-- Forward the sequent along a component corridor. -/
def forward (s : family.Assertion F) : T.Assertion F :=
  T.atBinding (link s.binding) ((c s.layout).sen s.sentence)

variable (natural : ∀ {n F G} {l : Layout n} (f : Hom F G) (b : Binding F l),
  link (b.map f) = T.rename f (link b))

include natural in
theorem forward_map (f : Hom F G) (s : family.Assertion F) :
    forward T index link c (family.map f s) = T.map f (forward T index link c s) :=
  congrArg (fun b => T.atBinding b ((c s.layout).sen s.sentence)) (natural f s.binding)

variable (represented : ∀ {F} (p : Sentence F) (M : Interpretation F) δ,
  Nonempty (Representation (binding p.body) M.terms δ
    ((c (layout p.body)).mod.obj (T.induce (link (binding p.body)) M δ)).as))

include represented in
/-- The reduct need only represent the used slots, at compiled bindings. -/
theorem forward_sat_iff (M : Interpretation F) (p : Sentence F) :
    T.holds M (forward T index link c (sentence p)) ↔ p.holds M :=
  forall_congr' fun δ => (represented p M δ).elim fun R =>
    ((c (layout p.body)).sat _ (sequent p)).trans (R.sat_iff (represents_term p.body) (fits p.body))

/-- Compose on the Lem image. No equivalence for arbitrary HOL sequents
or equality with the canonical model is required. -/
def lowerVia : Silmaril.Inst.Comorphism Core.institution T.institution :=
  T.lower (fun p => forward T index link c (sentence p))
    (fun f p => (congrArg (forward T index link c) (sentence_map f p)).trans
      (forward_map T index link c natural f (sentence p)))
    (forward_sat_iff T index link c represented)

theorem lowerVia_modelExpansive : (lowerVia T index link c natural represented).ModelExpansive :=
  T.lower_modelExpansive _ _ _

end Composition

end Silmaril.Logic.Lem.ToHOL
