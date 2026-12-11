module

public import Silmaril.Logic.Lem.Numeric.Shallow.Targets
public import Silmaril.Logic.Lem.Numeric.Vector.Church.Elimination

/-! # Selector compilation and readback of entire admitted families -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Scheme
open Core (Fragment Hom TypeModel Model TyEnv Term Val)
open Vector.Church (Inline relation translate Stable Plain SlotFree)
open HOL4.FromLem.Family (Vocabulary)

variable {T U : TypeModel} {F G : Fragment} {n k : Nat} (s : Scheme n k)

/-- Ordinary type parameters stay polymorphic. Every member has syntax
at its translated type. Admission is exactly that of the source scheme. -/
abbrev Code (G : Fragment) := (ν : Assignment k) → Satisfies s.ranges ν →
  Term G Fin.elim0 (translate (s.body.erase ν))

/-- A parent may implement just the references used by each member. -/
abbrev Uses (G : Fragment) (D : Hom Core.Data.fragment F) (V : Hom Vector.fragment F)
    (e : s.Body F) :=
  (ν : Assignment k) → (ok : Satisfies s.ranges ν) → Inline.On G (Lem.ToHOL.refs (e.lower D V ν ok))

def onCode {D : Hom Core.Data.fragment F} {V : Hom Vector.fragment F} {e : s.Body F}
    (code : s.Uses G D V e) : s.Code G :=
  fun ν ok => Inline.onTerm (fun i => i.elim0) (e.lower D V ν ok) (code ν ok)

def inlineCode (f : Inline F G) (D : Hom Core.Data.fragment F) (V : Hom Vector.fragment F)
    (e : s.Body F) : s.Code G :=
  fun ν ok => f.closed (e.lower D V ν ok)

def Readable (T U : TypeModel) : Prop :=
  ∀ ν, Satisfies s.ranges ν → ∀ δ, (relation T U δ (s.body.erase ν)).readable

theorem readable (T : TypeModel) (h : ∀ ν, Satisfies s.ranges ν → Stable (s.body.erase ν)) :
    s.Readable T T :=
  fun ν ok δ => Vector.Church.readable T δ _ (h ν ok)

variable {s} (h : s.Readable T U)

def readCode (ν : Assignment k) (ok : Satisfies s.ranges ν) (δ : TyEnv n)
    (x : @Val _ U δ (translate (s.body.erase ν))) : (@Ty.denote _ _ (Vector.types T) ν δ s.body).carrier :=
  letI := Vector.types T
  cast (congrArg HOL.Pointed.carrier (s.body.denote_erase ν δ))
    (((relation T U δ (s.body.erase ν)).back (h ν ok δ)).read x)

def nativeCode (c : s.Code G) (N : @Model U G) : s.Values (Vector.types T) :=
  letI := U
  fun ν ok δ => readCode h ν ok δ ((c ν ok).value N δ)

noncomputable def hol4Code (v : Vocabulary n) (stem : String) (c : s.Code G) (N : @Model U G) :
    s.Values (Vector.types T) :=
  letI := U
  fun ν ok δ => readCode h ν ok δ (HOL4.FromLem.Family.read v (c ν ok) stem N δ)

noncomputable def isabelleCode (c : s.Code G) (N : @Model U G) : s.Values (Vector.types T) :=
  letI := U
  fun ν ok δ => readCode h ν ok δ ((ToIsabelle.nativeEquiv U δ _).symm
    (ToIsabelle.value (ToIsabelle.encodeTable N) (c ν ok) δ))

theorem hol4Code_eq (v : Vocabulary n) (stem : String) (c : s.Code G) (N : @Model U G) :
    hol4Code h v stem c N = nativeCode h c N := by
  let _ := U
  funext ν ok δ
  exact congrArg (readCode h ν ok δ) (HOL4.FromLem.Family.read_eq v _ stem N δ)

theorem isabelleCode_eq (c : s.Code G) (N : @Model U G) :
    isabelleCode h c N = nativeCode h c N := by
  let _ := U
  funext ν ok δ
  simp only [isabelleCode, nativeCode, ToIsabelle.value_eq, ToIsabelle.decodeTable_encodeTable, Equiv.symm_apply_apply]

variable {M : @Model (Vector.types T) F} {N : @Model U G} {f : Inline F G}
  (D : @Pattern.Includes (Vector.types T) _ _ M (@Core.Data.model (Vector.types T)))
  (V : @Pattern.Includes (Vector.types T) _ _ M (Vector.model T))

/-- No obligations for the rest of the linker's world, or for
specializations of an imported symbol absent from these bodies. -/
theorem onCode_eq (e : s.Body F)
    (code : letI := Vector.types T; s.Uses G D.hom V.hom e)
    (hs : ∀ ν ok δ, Inline.On.Sound (code ν ok) M N δ) :
    nativeCode h (s.onCode code) N = s.denote M e := by
  let _ := Vector.types T
  funext ν ok δ
  exact congrArg (cast (congrArg HOL.Pointed.carrier (s.body.denote_erase ν δ)))
    ((((relation T U δ _).back (h ν ok δ)).recovers
      (Inline.eval_onTerm δ _ (code ν ok) (hs ν ok δ) (fun i => i.elim0))).trans (s.eval_instance D V e ν ok δ))

/-- The equality is between whole dependent functions. The logical
relation for each import suffices even at a higher-order interface. -/
theorem inline_eq (hf : f.Sound M N) (e : s.Body F) :
    letI := Vector.types T
    nativeCode h (s.inlineCode f D.hom V.hom e) N = s.denote M e :=
  onCode_eq h D V e (fun _ _ r _ => f r) (fun _ _ δ r _ => hf δ r)

/-- The compiler for the initial numeric language has only the
ordinary data primitives as its target signature. -/
abbrev initial := Core.Data.fragment.sum Vector.fragment

def initialModel (T : TypeModel) : @Model (Vector.types T) initial :=
  letI := Vector.types T; Core.Data.model.sum (Vector.model T)

def eliminate (e : s.Body initial) : s.Code Core.Data.fragment :=
  s.inlineCode Vector.Church.data.withVectors Hom.left Hom.right e

theorem eliminate_free (e : s.Body initial) (ν : Assignment k) (ok : Satisfies s.ranges ν) :
    Plain (translate (s.body.erase ν)) ∧ SlotFree (eliminate e ν ok) :=
  Inline.Clean.closed (Inline.Clean.withVectors Vector.Church.data_clean) _

theorem eliminate_eq (e : s.Body initial) :
    nativeCode h (eliminate e) (@Core.Data.model U) = s.denote (initialModel T) e :=
  letI := Vector.types T
  inline_eq (M := initialModel T) h ⟨Hom.left, rfl⟩ ⟨Hom.right, rfl⟩ (Inline.Sound.withVectors (Vector.Church.data_sound T U)) e

theorem eliminate_targets (e : s.Body initial) (v : Vocabulary n) (stem : String) :
    hol4Code h v stem (eliminate e) (@Core.Data.model U) = s.denote (initialModel T) e ∧
    isabelleCode h (eliminate e) (@Core.Data.model U) = s.denote (initialModel T) e := by
  rw [hol4Code_eq, isabelleCode_eq, eliminate_eq]
  exact ⟨rfl, rfl⟩

end Silmaril.Logic.Lem.Numeric.Scheme

namespace Silmaril.Logic.Lem
open Numeric (Scheme Family)
open Numeric.Vector.Church (Inline)

variable {T U : Core.TypeModel} {F G : Core.Fragment} {M : @Core.Model (Numeric.Vector.types T) F}
  {N : @Core.Model U G}
  (D : @Pattern.Includes (Numeric.Vector.types T) _ _ M (@Core.Data.model (Numeric.Vector.types T)))
  (V : @Pattern.Includes (Numeric.Vector.types T) _ _ M (Numeric.Vector.model T))

/-- Compile a checked family reference at both substitutions. Admission
of the callee follows from the match for the entire caller domain. -/
theorem Numeric.Adapter.Match.inline_eq {m l} {g : Family F} {cs : List (Constraint l)}
    {obs : Observations g.arity g.lengths m l} (u : Match g.scheme cs obs)
    (h : (Scheme.mk cs (g.scheme.body.subst u.types u.sizes)).Readable T U)
    (code : letI := Vector.types T
            (Scheme.mk cs (g.scheme.body.subst u.types u.sizes)).Uses G D.hom V.hom
              (g.global u.types u.sizes u.admitted).expr)
    (hs : ∀ ν ok δ, Inline.On.Sound (code ν ok) M N δ) :
    letI := Vector.types T
    let s := Scheme.mk cs (g.scheme.body.subst u.types u.sizes)
    Scheme.nativeCode h (s.onCode code) N =
      Scheme.Values.pull (g.denote M) u.types u.sizes u.admitted :=
  (Scheme.onCode_eq h D V _ code hs).trans (g.denote_pull _ _ _)

/-- Use the linker's realization and canonical key, including after
conservative extension. The caller supplies implementations for the
parent's imports, never an equation for the newly installed family. -/
theorem Shallow.FamilyValue.inline_eq {t reg w fs} {b : Elaboration.Build t reg w fs}
    {path p} (v : FamilyValue b path p) {e : p.scheme.Body F} (hd : b.world.types = Numeric.Vector.types T)
    (i : Numeric.Adapter.Realization M p.scheme e (b.world.runtimeAt hd))
    (found : b.world.familyAt v.key = some i.family) (h : p.scheme.Readable T U)
    (code : letI := Numeric.Vector.types T; p.scheme.Uses G D.hom V.hom e)
    (hs : ∀ ν ok δ, Inline.On.Sound (code ν ok) M N δ) :
    letI := Numeric.Vector.types T
    Scheme.nativeCode h (p.scheme.onCode code) N = v.atModel hd :=
  (Scheme.onCode_eq h D V e code hs).trans (v.realized hd i found).symm

end Silmaril.Logic.Lem
