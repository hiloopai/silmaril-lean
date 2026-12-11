module

public import Silmaril.Logic.Lem.Sugar.Examples.PPC.Defs
public import Silmaril.Logic.Lem.Library.Lists.Unfoldr.Adapter
import Silmaril.Proofs.Logic.Lem.Sugar.Examples.PPC

/-! # PPC filter and guarded image membership in the two induced readings -/

public section
namespace Silmaril.Logic.Lem.Sugar.Examples.PPC
open Core Elaboration Library.Collections

section
variable {D : TypeModel} {F : Fragment} {M : @Model D F}
  (i : Inputs M) (δ : TyEnv 1) (h : Carriers D) (off : Op.fold.Value D)

/-- Only the two primitive instances actually used by this body are required. -/
theorem body_eq (insert : M _ i.insert δ = lift .insert h.insert δ)
    (fold : M _ i.fold (params (D := D) δ) = h.fold off (params (D := D) δ)) :
    (body i).value M δ = filter h off δ :=
  Proofs.body_eq i δ h off insert fold

theorem mem (d : Bool) (f : (δ 0).carrier → Bool) (xs : Val δ xsTy)
    (fin : (h.elts δ elt xs).Finite) (y : (δ 0).carrier) :
    y ∈ h.elts δ elt (filter h off δ d f xs) ↔ y ∈ h.elts δ elt xs ∧ f y = true :=
  Proofs.mem δ h off d f xs fin y

end

namespace Guarded
open Pattern.Partial.Linked

variable {D : TypeModel} {O : @Pattern.Observations D} {F : Fragment} {M : @Model D F}
  (i : Image.Inputs (O := O) M) (δ : TyEnv 2)

theorem body_eq (d : Bool) : (body i).value M δ d = (Image.body i).value M δ :=
  Recursion.Spine.Ordered.weaken_eval M δ ((show Env δ Fin.elim0 from fun j => j.elim0).push (a := .bool) d)
    (Image.body i)

/-- The unused method dictionary cannot change the guarded image. Even
an infinite input needs no enumeration or convention for failed projections. -/
theorem mem (d : Bool) (f : Val δ Image.A → Val δ Image.Opt)
    (xs : Val δ (set Image.A)) (y : Val δ Image.B) :
    i.codec.members δ Image.B ((body i).value M δ d f xs) y = true ↔
      ∃ x, i.codec.members δ Image.A xs x = true ∧ f x = i.just.1.value M δ y := by
  rw [body_eq]
  exact Image.mem i δ f xs y

variable {t : Surface.Target} {p : Standard.Prepared t} {r : Rules} {inc : Component p.rules r p.types}
  {fs : List Surface.File} {b : DevelopmentWith r p.types fs} (c : Verified p inc b)

/-- Transport the entire qualified function to the final carrier table. -/
theorem Verified.exported :
    HEq (c.code.ref.apply δ)
      (fun _ : Bool => @Term.value _ b.world.types _ _ b.world.runtime (Image.body c.inputs.val) δ) :=
  (c.code.value δ).trans (heq_of_eq (funext (body_eq c.inputs.val δ)))

private theorem runtime_eq {w : World} {D : TypeModel} (h : w.types = D)
    (v : w.frag.Const profile.lower) :
    HEq (w.runtime _ v δ) (w.runtimeAt h _ v δ) := by cases h; rfl

/-- Apply the exported symbol directly in the final model, where its
allocated constructor and set representation are available. -/
theorem Verified.mem (d : Bool) (f : @Val 2 b.world.types δ Image.A → @Val 2 b.world.types δ Image.Opt)
    (xs : @Val 2 b.world.types δ (set Image.A)) (y : @Val 2 b.world.types δ Image.B) :
    c.inputs.val.codec.members δ Image.B (b.world.runtime _ c.code.ref.symbol δ d f xs) y = true ↔
      ∃ x, c.inputs.val.codec.members δ Image.A xs x = true ∧
        f x = @Term.value _ b.world.types _ _ b.world.runtime c.inputs.val.just.1 δ y := by
  erw [eq_of_heq ((runtime_eq δ b.files.extension.types_eq c.code.ref.symbol).trans (c.exported δ))]
  exact Image.mem c.inputs.val δ f xs y

/-- Unlike Isabelle's emitted finite fold, the linked guarded image
of Just on all naturals contains every natural number. -/
theorem Verified.all_naturals (d : Bool) (y : Nat) :
    letI := b.world.types
    let δ : TyEnv 2 := fun _ => ⟨Nat,0⟩
    let i := c.inputs.val
    let xs := cast (Sugar.Sets.carrier i.codec.realizes δ Image.A).symm (fun _ : Nat => true)
    i.codec.members δ Image.B
      (b.world.runtime _ c.code.ref.symbol δ d (i.just.1.value b.world.runtime δ) xs) y = true := by
  dsimp only
  refine (c.mem _ _ _ _ _).mpr ⟨y, ?_, rfl⟩
  erw [Sugar.Sets.Codec.members, cast_cast, cast_eq]

theorem Verified.targets (V : HOL4.FromLem.Family.Vocabulary 2) (stem : String) :
    let g := fun _ : Bool => @Term.value _ b.world.types _ _ b.world.runtime (Image.body c.inputs.val) δ
    HEq (c.code.ref.readHOL4 c.code.saved V stem δ) g ∧ HEq (c.code.ref.readIsabelle c.code.saved δ) g :=
  ⟨(c.code.ref.readHOL4_eq ..).heq.trans (c.exported δ),
    (c.code.ref.readIsabelle_eq ..).heq.trans (c.exported δ)⟩

end Guarded

variable {t : Surface.Target} {fs : List Surface.File}

open Library.Lists in
/-- Unfoldr and partial case expressions cannot replace collection specifications. -/
theorem imports (p : Standard.Prepared t)
    (b : DevelopmentWith ((Unfoldr.rules t).union p.pointRules rfl) p.types fs) : Client.Schemas.Imports p b :=
  Proofs.imports p b

open Library.Lists in
/-- The HOL4 ordered-list supplement only changes its own slot. -/
theorem orderedImports (p : Standard.Prepared .hol) (arb : Ordered.Arbitrary)
    (b : DevelopmentWith ((Unfoldr.rules .hol).union (Pattern.Partial.rules p.patterns (Ordered.policy p arb)) rfl)
      p.types fs) : Client.Schemas.Imports p b :=
  Proofs.orderedImports p arb b

variable {p : Standard.Prepared t} {r : Rules} {inc : Component p.rules r p.types}
  {b : DevelopmentWith r p.types fs} (c : Verified p inc b) (lib : Client.Schemas.Imports p b)

/-- Lookup identifies the exact public symbol governed by this installation. -/
theorem Installed.meaning {o : Op} (a : Installed p b o) {f : o.Value p.types}
    (ok : Realized o f b.world.frame) (δ : TyEnv o.profile.plain.arity) :
    a.ref.apply δ = @lift p.types o f δ :=
  Proofs.meaning a ok δ

include lib

/-- The body, dictionary and both arguments are accounted for even
when the finite-domain hypothesis does not hold. -/
theorem Verified.exported :
    ∃ off, p.collections?.bind (fun m => m.off p.types .fold) = some off ∧
      ∀ δ, c.code.ref.apply δ = filter p.carriers off δ :=
  Proofs.exported c lib

variable (δ : TyEnv 1) (d : Bool) (f : (δ 0).carrier → Bool) (xs : @Val 1 p.types δ xsTy)
  (fin : (p.carriers.elts δ elt xs).Finite) (y : (δ 0).carrier)

include fin

theorem Verified.mem :
    y ∈ p.carriers.elts δ elt (c.code.ref.apply δ d f xs) ↔ y ∈ p.carriers.elts δ elt xs ∧ f y = true := by
  obtain ⟨off, _, eq⟩ := c.exported lib
  erw [eq]
  exact PPC.mem δ p.carriers off d f xs fin y

theorem Verified.targets (V : HOL4.FromLem.Family.Vocabulary 1) (stem : String) :
    (y ∈ p.carriers.elts δ elt (c.code.ref.readHOL4 c.code.saved V stem δ d f xs) ↔
      y ∈ p.carriers.elts δ elt xs ∧ f y = true) ∧
    (y ∈ p.carriers.elts δ elt (c.code.ref.readIsabelle c.code.saved δ d f xs) ↔
      y ∈ p.carriers.elts δ elt xs ∧ f y = true) := by
  erw [Shallow.Value.readHOL4_eq, Shallow.Value.readIsabelle_eq]
  exact ⟨c.mem lib δ d f xs fin y, c.mem lib δ d f xs fin y⟩

end Silmaril.Logic.Lem.Sugar.Examples.PPC
