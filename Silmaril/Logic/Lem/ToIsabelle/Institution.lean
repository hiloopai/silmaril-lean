module

public import Silmaril.Logic.Lem.ToIsabelle.Assertions

@[expose] public section

/-! # The institution of coherent finite Isabelle/HOL specializations -/

namespace Silmaril.Logic.Lem.ToIsabelle

open CategoryTheory Core Isabelle

variable {F G : Fragment} {n : Nat}

section
variable (T : Core.TypeModel)

/-- A primitive table in the shallow target carriers. The assignment is
pointed, as in Lem. No entry is indexed by a sentence. -/
abbrev Table (F : Fragment) :=
  ∀ s, F.Const s → (δ : TyEnv s.arity) → Native T δ s.body

variable {T}

def Table.reduct (f : Hom F G) (N : Table T G) : Table T F :=
  fun s c => N s (f s c)

def decodeTable (N : Table T F) : Model F :=
  fun s c δ => (nativeEquiv T δ s.body).symm (N s c δ)

def encodeTable (M : Model F) : Table T F :=
  fun s c δ => nativeEquiv T δ s.body (M s c δ)

@[simp] theorem decodeTable_encodeTable (M : Model F) : decodeTable (encodeTable M) = M :=
  funext fun _ => funext fun _ => funext fun _ => Equiv.symm_apply_apply _ _

@[simp] theorem encodeTable_decodeTable (N : Table T F) : encodeTable (decodeTable N) = N :=
  funext fun _ => funext fun _ => funext fun _ => Equiv.apply_symm_apply _ _

/-- Each finite view is a model in the existing Isabelle/HOL room. A
schematic slot is instantiated on the source carriers before re-encoding. -/
def Frame.instanceModel (L : Frame F n) (N : Table T F) (δ : TyEnv n) :
    ((rooms.{0} Isabelle.HOL.axioms).obj L.sig).Mod :=
  Isabelle.HOL.model (L.model (decodeTable N) δ)

@[simp] theorem Frame.sig_map (f : Hom F G) (L : Frame F n) : (L.map f).sig = L.sig := rfl

theorem Frame.instanceModel_map (f : Hom F G) (L : Frame F n) (N : Table T G) (δ : TyEnv n) :
    (L.map f).instanceModel N δ = L.instanceModel (N.reduct f) δ := rfl

/-- Arbitrary closed Pure syntax over a finite view, including meta-level
connectives and object formulas outside the image of the compiler. -/
structure Judgment (F : Fragment) where
  params : Nat
  view : Frame F params
  formula : Pure.Formula
  wf : formula.WellFormed view.sig []

def Judgment.map (f : Hom F G) (q : Judgment F) : Judgment G :=
  ⟨q.params, q.view.map f, q.formula, q.wf⟩

def Judgment.valid (N : Table T F) (q : Judgment F) : Prop :=
  ∀ δ, ((rooms.{0} Isabelle.HOL.axioms).obj q.view.sig).Sat
    (q.view.instanceModel N δ) ⟨q.formula, q.wf⟩

end

/-- Nominal type interpretations vary along with the primitive table. -/
structure Target (F : Fragment) where
  types : Core.TypeModel
  table : Table types F

def Target.reduct (f : Hom F G) (N : Target G) : Target F :=
  ⟨N.types, N.table.reduct f⟩

def restrict (N : Target F) : Core.Interpretation F :=
  ⟨N.types, decodeTable N.table⟩

def expand (M : Core.Interpretation F) : Target F :=
  ⟨M.types, encodeTable M.terms⟩

@[simp] theorem restrict_expand (M : Core.Interpretation F) : restrict (expand M) = M :=
  congrArg (Core.Interpretation.mk M.types) (decodeTable_encodeTable M.terms)

@[simp] theorem expand_restrict (N : Target F) : expand (restrict N) = N :=
  congrArg (Target.mk N.types) (encodeTable_decodeTable N.table)

def Judgment.holds (N : Target F) (q : Judgment F) : Prop :=
  q.valid N.table

/-- The signature map relinks the primitive table. Deep indices stay
fixed, even if two different global identities map to the same symbol. -/
def plain : Silmaril.Inst.Plain Fragment where
  Sen := Judgment
  map := Judgment.map
  map_id _ _ := rfl
  map_comp _ _ _ := rfl
  Mod := Target
  reduct := Target.reduct
  reduct_id _ _ := rfl
  reduct_comp _ _ _ := rfl
  Sat := Judgment.holds
  sat_map _ _ _ := Iff.rfl

abbrev institution := plain.toInst

def translate (p : Core.Sentence F) : Judgment F :=
  let q := (fits p.body).sentence
  ⟨p.params, frame p.body, q.val, q.property⟩

theorem translate_map (f : Hom F G) (p : Core.Sentence F) :
    translate (p.map f) = (translate p).map f := by
  simp only [translate, Judgment.map, Core.Sentence.map, Frame.Fits.sentence, Frame.Fits.checked,
    frame_map, term_map, Frame.map]

theorem satisfaction (N : Target F) (p : Core.Sentence F) :
    (translate p).holds N ↔ p.holds (restrict N) :=
  forall_congr' fun δ => (fits p.body).valid_iff (decodeTable N.table) δ

/-- Target signatures index coherent families of finite HOL signatures.
An unrestricted HOL model of one frame need not have a Lem reduct. -/
def comorphism : Silmaril.Inst.Comorphism Core.institution institution :=
  Silmaril.Inst.Comorphism.ofPlain (𝟭 Fragment) (fun _ => translate) (fun _ => restrict)
    (fun _ => satisfaction) translate_map (fun _ _ => rfl)

theorem modelExpansive (F : Fragment) :
    Institution.Corridor.ModelExpansive (comorphism.ρ.app F) :=
  fun M => ⟨expand M, restrict_expand M⟩

/-- Equivalence of consequence in the coherent family, for arbitrary premise sets. -/
theorem entails_iff (ps : Set (Core.Sentence F)) (q : Core.Sentence F) :
    (Core.plain.room F).Entails ps q ↔ (plain.room F).Entails (translate '' ps) (translate q) :=
  (comorphism.ρ.app F).entails_map_iff (modelExpansive F) ps q

end Silmaril.Logic.Lem.ToIsabelle
