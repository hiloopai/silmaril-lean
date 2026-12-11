module

public import Silmaril.Logic.Lem.Library.Word.Agreement.Defs
public import Silmaril.Logic.Lem.Library.Word.Laws
public import Silmaril.Logic.Lem.Library.Word.StandardValues
import Silmaril.Proofs.Logic.Lem.Library.Word.Agreement

/-! # Exact agreement of independently linked HOL4 and Isabelle word primitives -/

public section
namespace Silmaril.Logic.Lem.Library.Word
open Core Elaboration
variable {w v : Nat}

/-- For this input, only bits above the HOL4 endpoint can cause disagreement. -/
theorem extract_agree_iff (c : HolIndex) (n lo hi : Nat) (x : BitVec w) :
    (Backend.hol c).extract n lo hi x = Backend.isabelle.extract n lo hi x ↔
      ∀ i, i < n → hi < lo+i → x.getLsbD (lo+i) = false :=
  Proofs.extract_agree_iff c n lo hi x

/-- The result can see at most the remaining input width. All subtractions are natural. -/
theorem extract_uniform_iff (c : HolIndex) (n lo hi : Nat) :
    (∀ x : BitVec w, (Backend.hol c).extract n lo hi x = Backend.isabelle.extract n lo hi x) ↔
      min n (w-lo) ≤ hi+1-lo :=
  Proofs.extract_uniform_iff c n lo hi

/-- Exactly the same number of replacement and field bits must be visible.
There is no ordering or in-bounds hypothesis. -/
theorem update_uniform_iff (c : HolIndex) (lo hi : Nat) (pos : 0 < v) :
    (∀ (x : BitVec w) (y : BitVec v), (Backend.hol c).update x lo hi y = Backend.isabelle.update x lo hi y) ↔
      min v (w-lo) = min (hi+1-lo) (w-lo) :=
  Proofs.update_uniform_iff c lo hi pos

/-- Compare the two catalogue interpretations at an arbitrary assignment.
Use the installation theorem below to ensure the symbol exists on both targets. -/
theorem Symbol.agree_iff (P : Profile) (D E : TypeModel) (c : HolIndex) (e : Symbol) (δ : TyEnv e.scheme.arity) :
    HEq (e.meaning (.hol c) P D δ) (e.meaning .isabelle P E δ) ↔ e.FieldBound P δ :=
  Proofs.agree_iff P D E c e δ

/-- Recover each symbol independently. Application at the formal parameters
ranges over every pointed carrier assignment. After transporting the
Isabelle value back to the source carrier, the values agree exactly under
the width condition. No equality of the two developments or datatype
allocations is assumed. -/
theorem standard_cross_target {hs isrc sh si lh li xh xi ah ai} {e : Symbol}
    (h : Standard.Linked .hol hs) (i : Standard.Linked .isabelle isrc)
    (jobH : Job.install sh ⟨lh, .spec xh none ah⟩ e.publication ∈ h.development.files.jobs)
    (jobI : Job.install si ⟨li, .spec xi none ai⟩ e.publication ∈ i.development.files.jobs)
    (findH : find? .hol (sh.key xh.val) = some e) (findI : find? .isabelle (si.key xi.val) = some e)
    (size : h.prepared.size = i.prepared.size) :
    let P := Standard.wordProfile h.prepared.size
    let Q := Standard.wordProfile i.prepared.size
    let D := P.types h.prepared.types
    let E := Q.types i.prepared.types
    let u := h.development.world.frame
    let v := i.development.world.frame
    ∃ (hd : u.types = D) (di : v.types = E) (a : u.frag.Const e.scheme) (b : v.frag.Const e.scheme),
      u.lookup e.key = some ⟨_, a⟩ ∧ v.lookup e.key = some ⟨_, b⟩ ∧
      ∀ (V : HOL4.FromLem.Family.Vocabulary e.scheme.arity) (δ : TyEnv e.scheme.arity),
        let hol := HOL4.FromLem.Family.read V (.global ⟨_,a,Ty.param⟩) e.name (u.runtimeAt hd) δ
        let isa := ToIsabelle.value (ToIsabelle.encodeTable (v.runtimeAt di)) (.global ⟨_,b,Ty.param⟩) δ
        HEq hol ((ToIsabelle.nativeEquiv E δ _).symm isa) ↔ e.FieldBound P δ :=
  Proofs.standard_cross_target h i jobH jobI findH findI size

end Silmaril.Logic.Lem.Library.Word
