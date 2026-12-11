module

public import Silmaril.Logic.Lem.ToIsabelle.Family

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
    (L.map f).instanceModel N δ = L.instanceModel (N.reduct f) δ :=
  family.induce_rename f L.binding ⟨T, decodeTable N⟩ δ

/-- Arbitrary closed Pure syntax over a finite view, including meta-level
connectives and object formulas outside the image of the compiler. -/
structure Judgment (F : Fragment) where
  params : Nat
  view : Frame F params
  formula : Pure.Formula
  wf : formula.WellFormed view.sig []

def Judgment.map (f : Hom F G) (q : Judgment F) : Judgment G :=
  ⟨q.params, q.view.map f, q.formula, q.wf⟩

/-- Repackage a judgment with the layout and binding exposed separately. -/
def Judgment.toAssertion (q : Judgment F) : family.Assertion F :=
  family.atBinding q.view.binding ⟨q.formula, q.wf⟩

def Judgment.ofAssertion (p : family.Assertion F) : Judgment F :=
  ⟨p.params, ⟨p.layout, p.binding⟩, p.sentence.val, p.sentence.property⟩

def judgments (F : Fragment) : Judgment F ≃ family.Assertion F :=
  ⟨Judgment.toAssertion, Judgment.ofAssertion, fun _ => rfl, fun _ => rfl⟩

def Judgment.valid (N : Table T F) (q : Judgment F) : Prop :=
  family.holds ⟨T, decodeTable N⟩ q.toAssertion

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
  map_id F q := congrArg Judgment.ofAssertion (family.plain.map_id F q.toAssertion)
  map_comp f g q := congrArg Judgment.ofAssertion (family.plain.map_comp f g q.toAssertion)
  Mod := Target
  reduct := Target.reduct
  reduct_id _ _ := rfl
  reduct_comp _ _ _ := rfl
  Sat := Judgment.holds
  sat_map f N q := family.plain.sat_map f (restrict N) q.toAssertion

abbrev institution := plain.toInst

def translate (p : Core.Sentence F) : Judgment F :=
  let q := (fits p.body).sentence
  ⟨p.params, frame p.body, q.val, q.property⟩

theorem translate_map (f : Hom F G) (p : Core.Sentence F) :
    translate (p.map f) = (translate p).map f := by
  simp only [translate, Judgment.map, Core.Sentence.map, Frame.Fits.sentence, Frame.Fits.checked,
    Lem.ToHOL.Represents.checked, frame_map, term_map, Frame.map]

theorem satisfaction (N : Target F) (p : Core.Sentence F) :
    (translate p).holds N ↔ p.holds (restrict N) :=
  forall_congr' fun δ => (fits p.body).valid_iff (decodeTable N.table) δ

/-- The explicit-binder lowering into the shared family. -/
def lower : Silmaril.Inst.Comorphism Core.institution family.institution :=
  family.lower (fun p => (translate p).toAssertion)
    (fun f p => congrArg Judgment.toAssertion (translate_map f p))
    (fun M p => forall_congr' fun δ => (fits p.body).valid_iff M.terms δ)

theorem lower_expansive : lower.ModelExpansive := fun _ M => ⟨M, rfl⟩

/-- Change only the presentation of sentences and primitive tables. -/
def nativePresentation : Silmaril.Inst.Comorphism family.institution institution :=
  Silmaril.Inst.Comorphism.ofPlain (𝟭 Fragment) (fun _ => Judgment.ofAssertion) (fun _ => restrict)
    (fun _ _ _ => Iff.rfl) (fun _ _ => rfl) (fun _ _ => rfl)

theorem nativePresentation_expansive : nativePresentation.ModelExpansive :=
  fun _ M => ⟨expand M, restrict_expand M⟩

def comorphism : Silmaril.Inst.Comorphism Core.institution institution :=
  Silmaril.Inst.Comorphism.comp lower nativePresentation

theorem comorphism_sentence (p : Core.Sentence F) : (comorphism.ρ.app F).sen p = translate p := rfl

theorem comorphism_reduct (N : Target F) : (comorphism.ρ.app F).mod.obj N = restrict N := rfl

theorem modelExpansive : comorphism.ModelExpansive :=
  Silmaril.Inst.Comorphism.ModelExpansive.comp lower_expansive nativePresentation_expansive

/-- Equivalence of consequence in the coherent family, for arbitrary premise sets. -/
theorem entails_iff (ps : Set (Core.Sentence F)) (q : Core.Sentence F) :
    (Core.plain.room F).Entails ps q ↔ (plain.room F).Entails (translate '' ps) (translate q) :=
  (comorphism.ρ.app F).entails_map_iff (modelExpansive F) ps q

end Silmaril.Logic.Lem.ToIsabelle
