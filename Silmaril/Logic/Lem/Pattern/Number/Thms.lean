module

public import Silmaril.Logic.Lem.Pattern.Number.Methods
import Silmaril.Proofs.Logic.Lem.Pattern.Number.Matching

/-! # Ordered numeric patterns in arbitrary enclosing environments -/

public section
namespace Silmaril.Logic.Lem.Pattern.Number
open Core

/-- Below the sign bit a successful modular subtraction is exact in ℤ. -/
theorem int32_exact (k : Nat) (x : BitVec 32) (hk : k < 2^31) :
    let q := BitVec.ofNat 32 k
    (q.sle x = true ↔ (k : Int) ≤ x.toInt) ∧
      (q.sle x = true → (x - q).toInt = x.toInt - k) :=
  Proofs.int32_exact k x hk

/-- The signed order is precisely the sign-bit equation of HOL4 WORD_LE. -/
theorem hol4_word_le {w} (k x : BitVec w) :
    k.sle x = true ↔ (k.msb = x.msb ∧ k.toNat ≤ x.toNat) ∨ (k.msb = true ∧ x.msb = false) :=
  Proofs.hol4_word_le k x

section
variable {T : TypeModel} {O : @Observations T} {n : Nat} {F : Fragment} {M : Model F} {a b : Ty n}
  (P : Includes M Primitives.model) (δ : TyEnv n) (l : Locals n) (ρ : Env δ l.ctx)
  (name : String)

theorem Offset.matches_iff (o : Offset M a) (x : Val δ a) (σ : Env δ (l.ctx.push a)) :
    (o.pat P name).Matches δ x l ρ σ ↔
      o.atLeast.get.value M δ x = true ∧ ρ.push (o.subtract.get.value M δ x) = σ :=
  Proofs.matches_iff P δ l ρ name o x σ

theorem Ops.subtract_value (o : Ops F a) (x : Val δ a) :
    (o.offset (M := M)).subtract.get.value M δ x = o.sub.value M δ x (o.numeral.value M δ) :=
  Proofs.subtract_value δ o x

/-- Order takes the threshold first. Subtraction takes the input first.
The outer environment survives unchanged below the new nearest binder. -/
theorem Ops.matches_iff (o : Ops F a) (x : Val δ a) (σ : Env δ (l.ctx.push a)) :
    (o.offset.pat P name).Matches δ x l ρ σ ↔
      o.le.value M δ (o.numeral.value M δ) x = true ∧ ρ.push (o.sub.value M δ x (o.numeral.value M δ)) = σ := by
  rw [Offset.matches_iff, Ops.subtract_value]; rfl

/-- Specialization to a signed word interpretation. The numeral is
converted before the comparison, even when it wraps past the sign bit. -/
theorem Ops.matches_word (o : Ops F a) (x : Val δ a) (σ : Env δ (l.ctx.push a))
    {w : Nat} (bits : Val δ a ≃ BitVec w) (k : Nat)
    (num : bits (o.numeral.value M δ) = BitVec.ofNat w k)
    (le : ∀ u v, o.le.value M δ u v = (bits u).sle (bits v))
    (sub : ∀ u v, bits (o.sub.value M δ u v) = bits u - bits v) :
    (o.offset.pat P name).Matches δ x l ρ σ ↔
      (BitVec.ofNat w k).toInt ≤ (bits x).toInt ∧ ρ.push (bits.symm (bits x - BitVec.ofNat w k)) = σ := by
  rw [Ops.matches_iff, le, ← num, ← sub, Equiv.symm_apply_apply]
  exact and_congr_left fun _ => BitVec.sle_iff_toInt_le

/-- The body wins at index zero, regardless of any overlapping tail. -/
theorem Ops.first_hit (o : Ops F a) (x : Val δ a) (body : Term F (l.ctx.push a) b)
    (cs : List (Clause M l a b)) (h : o.le.value M δ (o.numeral.value M δ) x = true) :
    First δ ρ x (o.offset.clause P name body :: cs) 0
      (body.eval M δ (ρ.push (o.sub.value M δ x (o.numeral.value M δ)))) :=
  First.hit ((Ops.matches_iff P δ l ρ name o x _).mpr ⟨h, rfl⟩)

theorem Ops.first_skip (o : Ops F a) (x : Val δ a) (body : Term F (l.ctx.push a) b)
    {cs : List (Clause M l a b)} {i : Nat} {y : Val δ b}
    (h : o.le.value M δ (o.numeral.value M δ) x ≠ true) (next : First δ ρ x cs i y) :
    First δ ρ x (o.offset.clause P name body :: cs) (i + 1) y :=
  First.skip (fun ⟨σ, hit⟩ => h ((Ops.matches_iff P δ l ρ name o x σ).mp hit).1) next

theorem nat_agrees (k x : Nat) (σ : Env δ (l.ctx.push .nat)) :
    ((Offset.nat P k).pat P name).Matches δ x l ρ σ ↔
      (Pat.via (View.offset P k) (.bind name)).Matches δ x l ρ σ :=
  Proofs.nat_agrees P δ l ρ name k x σ

/-- A hit wins even if later rows also match. A miss resumes the unchanged
tail, including its original fallback when the tail is empty or misses. -/
theorem Ops.compile_cons (o : Ops F a) (D : Includes M Data.model)
    (u : Term F l.ctx a) (other : Term F l.ctx b) (body : Term F (l.ctx.push a) b)
    (cs : List (Clause M l a b)) :
    (compile D u other (o.offset.clause P name body :: cs)).value.eval M δ ρ =
      if (show Bool from o.le.value M δ (o.numeral.value M δ) (u.eval M δ ρ))
      then body.eval M δ (ρ.push (o.sub.value M δ (u.eval M δ ρ) (o.numeral.value M δ)))
      else (compile D u other cs).value.eval M δ ρ := by
  rw [Proofs.compile_cons, Ops.subtract_value]; rfl

variable (R : Resolver M n) (s : Surface.Span) (x : Surface.Name) (k : Nat)

theorem resolve_nat :
    R.resolve l ⟨s, .add x k⟩ .nat =
      .ok ⟨.via (View.offset R.primitives k) (.bind x.val), by change [x.val].Nodup; simp⟩ :=
  Proofs.resolve_nat l R s x k

/-- Preserve any supplied inverse, independently of the arithmetic hook. -/
theorem resolve_shift (h : a ≠ .nat) {v : Shift M a} (hv : R.offset? k a = some v) :
    R.resolve l ⟨s, .add x k⟩ a = .ok ⟨.via v.2 (.bind x.val), by change [x.val].Nodup; simp⟩ := by
  rw [Proofs.resolve_other l R s x k h, hv]

theorem resolve_missing (h : a ≠ .nat) (hv : R.offset? k a = none) (ho : R.number? k a = none) :
    R.resolve l ⟨s, .add x k⟩ a = .error ⟨s, "unresolved numeric offset"⟩ := by
  rw [Proofs.resolve_other l R s x k h, hv, ho]

/-- Even zero needs a resolved number type. The pin then treats it as a variable. -/
theorem resolve_number (h : a ≠ .nat) (hv : R.offset? k a = none)
    {o : Offset M a} (ho : R.number? k a = some o) :
    R.resolve l ⟨s, .add x k⟩ a =
      if k = 0 then .ok ⟨.bind x.val, by change [x.val].Nodup; simp⟩
      else .ok ⟨o.pat R.primitives x.val, by change [x.val].Nodup; simp⟩ := by
  rw [Proofs.resolve_other l R s x k h, hv, ho]

end

variable {n : Nat} {a : Ty n} (k : Nat) {f : Elaboration.Frame} {obs : @Observations f.types}
  (r : @Resolver f.types obs _ f.runtime n) (ns : Elaboration.Namespace)

theorem extend_none : extend none ns r = r := rfl

theorem extend_declines (support : Support f) (h : support.operators ns k a = none) :
    letI := f.types
    letI := obs
    (extend (some support) ns r).number? k a = r.number? k a := by
  simp [extend, h]

theorem extend_keeps (support : Support f) {o : @Offset f.types obs _ _ f.runtime a} :
    letI := f.types
    letI := obs
    r.number? k a = some o → (extend (some support) ns r).number? k a = some o := by
  intro h; simp [extend, h]

/-- A new offset can come only from a certificate at this frame and scope. -/
theorem extend_authorized (support : Support f) {o : @Offset f.types obs _ _ f.runtime a} :
    letI := f.types
    letI := obs
    r.number? k a = none → (extend (some support) ns r).number? k a = some o →
    ∃ u : Ops f.frag a, Authorized ns k a f u ∧ u.offset = o := by
  intro old hit; simp only [extend, old] at hit
  obtain ⟨p, _, eq⟩ := Option.map_eq_some_iff.mp hit
  exact ⟨p.val, p.property, eq⟩

/-- For a given component there is no existential choice of the history
projection. It is the same one used by ordinary class expressions. -/
theorem Support.ofWorld_selected {w : Elaboration.World} {policy base} (hr : w.rules = some policy)
    (m : Elaboration.NoteMap Classes.Adapter.Note policy.Note) {hd : w.types = Library.Scalar.types base}
    (lib : Library.Adapter.Imports base w hd) {out}
    (h : (Support.ofWorld hr m lib).operators ns k a = some out) :
    Selected lib (Classes.Adapter.inventory ((w.notesFor hr).filterMap m.get?) ns).context ns k out.val := by
  obtain ⟨⟨o, sel⟩, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact sel

end Silmaril.Logic.Lem.Pattern.Number
