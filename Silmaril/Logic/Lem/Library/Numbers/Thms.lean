module

public import Silmaril.Logic.Lem.Library.Numbers.Defs
public import Silmaril.Logic.Lem.Library.Thms
import Silmaril.Proofs.Logic.Lem.Library.Numbers.Install
import Silmaril.Proofs.Logic.Lem.Library.Numbers.Integral

/-! # Numerical specifications, installed values and target satisfaction -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers
open Core Elaboration HOL4.FromLem

/-- Uniqueness as well as existence for the specified part of signed division. -/
theorem Profile.division_iff (p : Profile) (x y q r : Int) (hy : y ≠ 0) :
    (p.quotient x y = q ∧ p.remainder x y = r) ↔
      x = q * y + r ∧ (if 0 < y then 0 ≤ r ∧ r < y else y < r ∧ r ≤ 0) := by
  cases p <;> simp only [Profile.quotient, Profile.remainder, ite_eq_right hy]
  all_goals exact Proofs.floor_iff x y q r hy

theorem isabelle_zero (x : Int) :
    Profile.isabelle.quotient x 0 = 0 ∧ Profile.isabelle.remainder x 0 = x :=
  ⟨Int.fdiv_zero x, Int.fmod_zero x⟩

theorem hol_zero (q r : Int → Int) (x : Int) :
    (Profile.hol q r).quotient x 0 = q x ∧ (Profile.hol q r).remainder x 0 = r x :=
  ⟨rfl, rfl⟩

/-- HOL4 s2n followed by l2n, including non-decimal input. -/
theorem toNum_eq (s : List UInt8) :
    toNum s = (s.reverse.map unhex).foldr (fun d k => d % 10 + 10 * k) 0 := by
  rw [List.foldr_map, List.foldr_reverse]; rfl

/-- The formula in the ordinary int32FromInteger and int64FromInteger
bodies agrees with modular word_of_int at every width. -/
theorem signedMagnitude (w : Nat) (i : Int) :
    (if i < 0 then -BitVec.ofNat w i.natAbs else BitVec.ofNat w i.natAbs) = BitVec.ofInt w i := by
  split
  · rw [← BitVec.ofInt_natCast, ← BitVec.ofInt_neg, show -(i.natAbs : Int) = i by omega]
  · rw [← BitVec.ofInt_natCast, Int.ofNat_natAbs_of_nonneg (by omega)]

/-- The signed view used by the comparison and conversion primitives. -/
theorem signedWord (w k : Nat) :
    (BitVec.ofNat w k).toInt =
      let r := k % 2^w
      if 2 * r < 2^w then (r : Int) else (r : Int) - (2^w : Nat) := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]

/-- DIV and MOD act on unsigned representatives and include the
zero-divisor cases of HOL4 and Isabelle. -/
theorem wordDivision {w} (x y : BitVec w) :
    (x.udiv y).toNat = x.toNat / y.toNat ∧ (x.umod y).toNat = x.toNat % y.toNat :=
  ⟨BitVec.toNat_udiv, BitVec.toNat_umod⟩

variable {D : TypeModel} {C : Catalogue D} {e : Op D}

theorem Op.Realized.map {w v : World} (h : e.Realized w.frame) (f : Extension w v) :
    e.Realized v.frame := Proofs.realized f h

theorem installed {inputs s d} (b : DevelopmentWith C.rules D inputs)
    (job : Job.install s d e.publication ∈ b.files.jobs) (found : C.lookup (s.key e.name) = some e) :
    Specifies C s e d.val ∧ e.Realized b.world.frame :=
  Proofs.installed b (fun _ _ h => h.resolve_right fun ⟨_, bad⟩ => bad) job found

/-- In a composed policy only the competing rules for this particular
specification must be ruled out. The rest of the chain is unrestricted. -/
def Excludes (r : Rules) (s : Scope) (d : Surface.Decl) (pub : Publication) : Prop :=
  ∀ w v, ¬ r.declaration w s d pub v ∧ ∀ cs, ¬ r.declarationStep w s d pub v cs

theorem Excludes.union {a b : Rules} {s d pub} (ha : Excludes a s d pub)
    (hb : Excludes b s d pub) (ht : a.target = b.target) : Excludes (a.union b ht) s d pub :=
  fun w v => ⟨fun h => h.elim (ha w v).1 (hb w v).1,
    fun cs h => h.elim ((ha w v).2 cs) ((hb w v).2 cs)⟩

theorem scalar_excludes {base t s span x ty pub}
    (other : s.key x.val ∉ Adapter.externals.map Adapter.Symbol.key) :
    Excludes (Adapter.rules t base) s ⟨span, .spec x none ty⟩ pub :=
  fun _ _ => ⟨Proofs.scalar_excluded other, fun _ h => h⟩

theorem installedIn {r T inputs s d ht} (b : DevelopmentWith (C.rules.union r ht) T inputs)
    (other : Excludes r s d e.publication)
    (job : Job.install s d e.publication ∈ b.files.jobs) (found : C.lookup (s.key e.name) = some e) :
    Specifies C s e d.val ∧ e.Realized b.world.frame := by
  refine Proofs.installed b (fun w v h => ?_) job found
  exact h.elim (fun dec => dec.resolve_right (other w v).1)
    fun ⟨cs, step⟩ => (step.resolve_right ((other w v).2 cs)).elim

namespace Op

theorem shallow_eq {r inputs path} {b : DevelopmentWith r D inputs}
    (u : Shallow.Value b path e.scheme) (key : u.key = e.key) (h : e.Realized b.world.frame) :
    u.apply Fin.elim0 = e.value := by
  obtain ⟨_, c, found, law⟩ := h
  have eq := Option.some.inj (u.found.symm.trans ((congrArg b.world.lookup key).trans found))
  cases eq_of_heq (Sigma.mk.inj eq).2; exact law _

/-- An equation on a closed export also suffices for preservation and
observation, even if the function was defined by an ordinary source body. -/
theorem realized_iff {r inputs path} {b : DevelopmentWith r D inputs}
    (u : Shallow.Value b path e.scheme) (key : u.key = e.key) :
    e.Realized b.world.frame ↔ u.apply Fin.elim0 = e.value := by
  refine ⟨shallow_eq u key, fun h => ⟨b.files.extension.types_eq, u.symbol, ?_, fun δ => ?_⟩⟩
  · exact (congrArg b.world.lookup key.symm).trans u.found
  · cases show δ = Fin.elim0 from funext fun i => i.elim0
    exact h

/-- Resolve a closed export at the given scheme and canonical key.
The proposed value in `e` is not used for lookup or evaluation. -/
def read? {r inputs} (e : Op D) (b : DevelopmentWith r D inputs) :
    Option (@Val 0 D Fin.elim0 e.ty) := do
  let u ← Shallow.value? b e.key e.scheme
  guard (u.key = e.key)
  return u.apply Fin.elim0

theorem realized_of_read {r inputs} {b : DevelopmentWith r D inputs}
    (h : e.read? b = some e.value) : e.Realized b.world.frame := by
  obtain ⟨u, _, hu⟩ := Option.bind_eq_some_iff.mp h
  by_cases hk : u.key = e.key
  · exact (realized_iff u hk).mpr (Option.some.inj (by simpa [hk] using hu))
  · simp [hk] at hu

variable {v : Frame} (hd : v.types = D) (c : v.frag.Const e.scheme)
  (test : Term v.frag Fin.elim0 (.arr e.ty .bool))

theorem observe_iff (h : e.Realized v) (lookup : v.lookup e.key = some ⟨e.scheme, c⟩) :
    letI := D
    (observe c test).close.holds ⟨D, v.runtimeAt hd⟩ ↔
      test.value (v.runtimeAt hd) Fin.elim0 e.value = true :=
  Proofs.observe_iff hd c test h lookup

theorem hol4_iff (V : Family.Supply) (h : e.Realized v) (lookup : v.lookup e.key = some ⟨e.scheme, c⟩) :
    letI := D
    Family.family.holds ⟨D, v.runtimeAt hd⟩ (Family.sentence V (observe c test).close) ↔
      test.value (v.runtimeAt hd) Fin.elim0 e.value = true :=
  (Family.sat_iff ..).trans (observe_iff hd c test h lookup)

theorem isabelle_iff (h : e.Realized v) (lookup : v.lookup e.key = some ⟨e.scheme, c⟩) :
    letI := D
    (ToIsabelle.translate (observe c test).close).holds (ToIsabelle.expand ⟨D, v.runtimeAt hd⟩) ↔
      test.value (v.runtimeAt hd) Fin.elim0 e.value = true := by
  rw [ToIsabelle.satisfaction, ToIsabelle.restrict_expand, observe_iff hd c test h lookup]

end Op
end Silmaril.Logic.Lem.Library.Numbers
