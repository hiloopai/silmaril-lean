module

public import Silmaril.Semantics.SparcTso.Footprint.Defs
import Silmaril.Proofs.Semantics.SparcTso.Footprint.Basic
import Silmaril.Proofs.Semantics.SparcTso.Footprint.Env
import Silmaril.Proofs.Semantics.SparcTso.Footprint.Examples

/-!
# SPARC TSO: laws of buffered states and footprints

Kavanagh–Brookes (arXiv:1711.00931v4) §3.4.

* `(V × ℕ)/≈` is presented exactly by `BEntry` (`BEntry.quotientEquiv`).
* `◁` is associative with unit `{([ ],[ ])}` on footsteps and on footprints
  (the paper: "This lifts to an associative operation on `Σ × Σ`"), and
  `⟦L₁ ++ L₂⟧* = ⟦L₁⟧* ◁ ⟦L₂⟧*`.
* The unions the paper writes in `[σ|τ]` and in `◁` are unions of consistent
  states (`compat_sdiff_self`, `compat_of_seqOk`).
* The parallel operator `∥` of Prop. 3.8 is commutative and associative.
* Every footprint here consists of finite states (`FiniteFp`), i.e. lies in `Σ × Σ`.
* Prop. 3.9 for environment footprints `⟦Λ⟧*`.
* A read after a buffered write reads the buffered value (`seqFp_read_buffered`),
  and the worked example of §3.4, including a correction to its displayed
  intermediate footprint `⟦P₁⟧_{Λ₁}` (`Example34`).

Proofs are in `Silmaril.Proofs.Semantics.SparcTso.Footprint`.
-/

public section

namespace Silmaril.Semantics.SparcTso

open BState Footstep

universe v w

variable {Loc : Type v} {Val : Type w}

/-! ## Buffer entries `(V × ℕ)/≈` -/

theorem BEntry.rel_equivalence : Equivalence (BEntry.Rel (Val := Val)) :=
  Proofs.Semantics.SparcTso.Footprint.rel_equivalence

/-- `≈` as a setoid on `V × ℕ`. -/
def BEntry.setoid : Setoid (Val × ℕ) := ⟨BEntry.Rel, BEntry.rel_equivalence⟩

theorem BEntry.mk_eq_mk_iff (v v' : Val) (n m : ℕ) :
    BEntry.mk v n = BEntry.mk v' m ↔ BEntry.Rel (v, n) (v', m) :=
  Proofs.Semantics.SparcTso.Footprint.mk_eq_mk_iff v v' n m

theorem BEntry.count_mk (v : Val) (n : ℕ) : (BEntry.mk v n).count = n :=
  Proofs.Semantics.SparcTso.Footprint.count_mk v n

/-- Every class is some `v_n`, once `V` is inhabited. (For empty `V` the quotient
is empty while `BEntry` still has `zero`; no footprint mentions a buffer entry
without a value, so this case never matters.) -/
theorem BEntry.mk_surjective (v₀ : Val) (e : BEntry Val) : ∃ v n, BEntry.mk v n = e :=
  Proofs.Semantics.SparcTso.Footprint.mk_surjective v₀ e

/-- `(V × ℕ)/≈ ≃ BEntry V` for inhabited `V`: `BEntry` is a set of canonical forms. -/
def BEntry.quotientEquiv [Inhabited Val] : Quotient (BEntry.setoid (Val := Val)) ≃ BEntry Val where
  toFun := Quotient.lift (fun p => BEntry.mk p.1 p.2) fun a b h =>
    (BEntry.mk_eq_mk_iff a.1 b.1 a.2 b.2).2 h
  invFun
    | .zero => Quotient.mk _ (default, 0)
    | .succ v n => Quotient.mk _ (v, n + 1)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h p =>
      obtain ⟨v, n⟩ := p
      cases n with
      | zero => exact Quotient.sound ⟨rfl, Or.inr rfl⟩
      | succ n => rfl
  right_inv e := by cases e <;> rfl

/-! ## States -/

theorem BState.upd_apply (σ τ : BState Loc Val) (l : Locs Loc) :
    upd σ τ l = (τ l).or (σ l) :=
  Proofs.Semantics.SparcTso.Footprint.upd_apply σ τ l

theorem BState.compat_symm {σ τ : BState Loc Val} (h : Compat σ τ) : Compat τ σ :=
  Proofs.Semantics.SparcTso.Footprint.compat_symm h

/-- For consistent states the union is symmetric, as a union of graphs. -/
theorem BState.union_comm {σ τ : BState Loc Val} (h : Compat σ τ) : union σ τ = union τ σ :=
  Proofs.Semantics.SparcTso.Footprint.union_comm h

/-- `[σ|τ] = (σ \ dom τ) ∪ τ` unites consistent states. -/
theorem BState.compat_sdiff_self (σ τ : BState Loc Val) : Compat (sdiff σ τ) τ :=
  Proofs.Semantics.SparcTso.Footprint.compat_sdiff_self σ τ

/-- `ζ(σ₁) ∧ ζ(σ₂) → ζ(σ₁ ∪ σ₂)`. -/
theorem BState.zeta_union {σ τ : BState Loc Val} (hσ : Zeta σ) (hτ : Zeta τ) :
    Zeta (union σ τ) :=
  Proofs.Semantics.SparcTso.Footprint.zeta_union hσ hτ

/-! ## Sequential composition `◁` -/

/-- When `[σ₁|τ₁] ⇑ σ₂`, the initial state `σ₁ ∪ (σ₂ \ dom τ₁)` unites consistent states. -/
theorem Footstep.compat_of_seqOk {s₁ s₂ : Footstep Loc Val} (h : SeqOk s₁ s₂) :
    Compat s₁.1 (sdiff s₂.1 s₁.2) :=
  Proofs.Semantics.SparcTso.Footprint.compat_of_seqOk h

theorem Footstep.seqOk_assoc (a b c : Footstep Loc Val) :
    (SeqOk a b ∧ SeqOk (a.seq b) c) ↔ (SeqOk b c ∧ SeqOk a (b.seq c)) :=
  Proofs.Semantics.SparcTso.Footprint.seqOk_assoc a b c

theorem Footstep.seq_assoc (a b c : Footstep Loc Val) : (a.seq b).seq c = a.seq (b.seq c) :=
  Proofs.Semantics.SparcTso.Footprint.seq_assoc a b c

theorem seqFp_assoc (A B C : Set (Footstep Loc Val)) :
    seqFp (seqFp A B) C = seqFp A (seqFp B C) :=
  Proofs.Semantics.SparcTso.Footprint.seqFp_assoc A B C

theorem unitFp_seqFp (S : Set (Footstep Loc Val)) : seqFp unitFp S = S :=
  Proofs.Semantics.SparcTso.Footprint.unitFp_seqFp S

theorem seqFp_unitFp (S : Set (Footstep Loc Val)) : seqFp S unitFp = S :=
  Proofs.Semantics.SparcTso.Footprint.seqFp_unitFp S

theorem seqFp_mono {A A' B B' : Set (Footstep Loc Val)} (hA : A ⊆ A') (hB : B ⊆ B') :
    seqFp A B ⊆ seqFp A' B' :=
  Proofs.Semantics.SparcTso.Footprint.seqFp_mono hA hB

/-! ## Parallel composition `∥` (Prop. 3.8) -/

theorem parFp_comm (A B : Set (Footstep Loc Val)) : parFp A B = parFp B A :=
  Proofs.Semantics.SparcTso.Footprint.parFp_comm A B

theorem parFp_assoc (A B C : Set (Footstep Loc Val)) :
    parFp (parFp A B) C = parFp A (parFp B C) :=
  Proofs.Semantics.SparcTso.Footprint.parFp_assoc A B C

/-! ## Finiteness: every footprint lies in `Σ × Σ` -/

theorem finiteFp_seqFp {A B : Set (Footstep Loc Val)} (hA : FiniteFp A) (hB : FiniteFp B) :
    FiniteFp (seqFp A B) :=
  Proofs.Semantics.SparcTso.Footprint.finiteFp_seqFp hA hB

theorem finiteFp_parFp {A B : Set (Footstep Loc Val)} (hA : FiniteFp A) (hB : FiniteFp B) :
    FiniteFp (parFp A B) :=
  Proofs.Semantics.SparcTso.Footprint.finiteFp_parFp hA hB

variable [DecidableEq Loc]

theorem Act.finiteFp_footprint (a : Act Loc Val) : FiniteFp a.footprint :=
  Proofs.Semantics.SparcTso.Footprint.finiteFp_footprint a

theorem finiteFp_envFp (L : List (Loc × Val)) : FiniteFp (envFp L) :=
  Proofs.Semantics.SparcTso.Footprint.finiteFp_envFp L

/-! ## Environment footprints `⟦L⟧*` -/

theorem envFp_append (L₁ L₂ : List (Loc × Val)) :
    envFp (L₁ ++ L₂) = seqFp (envFp L₁) (envFp L₂) :=
  Proofs.Semantics.SparcTso.Footprint.envFp_append L₁ L₂

/-- Exact description of `⟦L⟧*`: no buffer locations, initial domain the locations
written in `L` (any values), final state the last write to each location. -/
theorem mem_envFp_iff (L : List (Loc × Val)) (s : Footstep Loc Val) :
    s ∈ envFp L ↔
      (∀ x, s.1 (.buf x) = none) ∧ (∀ x, s.2 (.buf x) = none) ∧
        (∀ x, (s.1 (.glob x)).isSome ↔ x ∈ L.map Prod.fst) ∧
        (∀ x, s.2 (.glob x) = lastWrite L x) :=
  Proofs.Semantics.SparcTso.Footprint.mem_envFp_iff L s

/-- Prop. 3.9 (i): `x := v ∈ Λ` for some `v` iff `x ∈ dom σ`. -/
theorem envFp_dom_iff {L : List (Loc × Val)} {s : Footstep Loc Val} (h : s ∈ envFp L)
    (x : Loc) : (s.1 (.glob x)).isSome ↔ ∃ v, (x, v) ∈ L := by
  rw [((mem_envFp_iff L s).1 h).2.2.1 x]; simp

/-- Prop. 3.9 (ii): no buffer location is in `dom σ ∪ dom τ`. -/
theorem envFp_no_buf {L : List (Loc × Val)} {s : Footstep Loc Val} (h : s ∈ envFp L)
    (x : Loc) : s.1 (.buf x) = none ∧ s.2 (.buf x) = none :=
  ⟨((mem_envFp_iff L s).1 h).1 x, ((mem_envFp_iff L s).1 h).2.1 x⟩

/-- Prop. 3.9 (iii): `dom σ = dom τ`. -/
theorem envFp_dom_eq {L : List (Loc × Val)} {s : Footstep Loc Val} (h : s ∈ envFp L) :
    s.1.dom = s.2.dom :=
  Proofs.Semantics.SparcTso.Footprint.envFp_dom_eq h

/-- Prop. 3.9 (iv): for `x ∈ dom σ` and any `v`, `([σ|x:v], τ) ∈ ⟦Λ⟧*`. -/
theorem envFp_upd {L : List (Loc × Val)} {s : Footstep Loc Val} (h : s ∈ envFp L)
    {x : Loc} (hx : (s.1 (.glob x)).isSome) (v : Val) : (upd s.1 (gl x v), s.2) ∈ envFp L :=
  Proofs.Semantics.SparcTso.Footprint.envFp_upd h hx v

/-- Prop. 3.9 (v): if `x := v` is the maximal write to `x` in `Λ`, then `τ(x) = v`. -/
theorem envFp_last {L₁ L₂ : List (Loc × Val)} {x : Loc} {v : Val} {s : Footstep Loc Val}
    (h : s ∈ envFp (L₁ ++ (x, v) :: L₂)) (hx : x ∉ L₂.map Prod.fst) :
    s.2 (.glob x) = some v := by
  rw [((mem_envFp_iff _ s).1 h).2.2.2 x]
  exact Proofs.Semantics.SparcTso.Footprint.lastWrite_append_of_not_mem L₁ L₂ x v hx

/-- After a footstep whose effect leaves `v_{n+1}` in `x̄`, the read `x=u` succeeds only
for `u = v`. -/
theorem seqFp_read_buffered {S : Set (Footstep Loc Val)} {x : Loc} {u v : Val} {n : ℕ}
    {s : Footstep Loc Val} (hs : s ∈ seqFp S (Act.read x u).footprint)
    (h : s.2 (.buf x) = some (.succ v n)) : v = u :=
  Proofs.Semantics.SparcTso.Footprint.read_after_buffer hs h

/-! ## The worked example of §3.4

`P₁ = x̄:=2 → x:=2 → x=3` and `P₂ = x̄:=3 → x=3 → x:=3`, with the single location
`x = ()` and natural-number values, through the linear decompositions of Cor. 3.7
under `Λ₁ = [x̄:=2, x:=2, x:=3, x=3]` and `Λ₂ = [x̄:=3, x:=2, x=3, x:=3]`. -/

namespace Example34

/-- `⟦x̄:=2⟧ ◁ ⟦x:=2⟧ ◁ ⟦x:=3⟧* ◁ ⟦x=3⟧` contains `([x:v, x̄:v'₀], [x:3, x̄:2₀])`. -/
theorem c₁_mem (v : ℕ) :
    ((union (gl () v) (bf () .zero), union (gl () 3) (bf () .zero)) : Footstep Unit ℕ) ∈ C₁ :=
  Proofs.Semantics.SparcTso.Footprint.c₁_mem v

/-- Correction: the paper displays `⟦P₁⟧_{Λ₁} = {([x:v, x̄:v'_n], [x:3, x̄:2_n]) | n ∈ ℕ}`,
but only `n = 0` occurs; here `n = 1` is excluded. -/
theorem c₁_not_mem :
    ((union (gl () 0) (bf () (.mk 0 1)), union (gl () 3) (bf () (.mk 2 1))) :
      Footstep Unit ℕ) ∉ C₁ :=
  Proofs.Semantics.SparcTso.Footprint.c₁_not_mem

/-- `⟦x̄:=3⟧ ◁ ⟦x:=2⟧* ◁ ⟦x=3⟧ ◁ ⟦x:=3⟧` contains `([x:v, x̄:v'_n], [x:3, x̄:3_n])`, as
displayed. -/
theorem c₂_mem (v v' n : ℕ) :
    ((union (gl () v) (bf () (.mk v' n)), union (gl () 3) (bf () (.mk 3 n))) :
      Footstep Unit ℕ) ∈ C₂ :=
  Proofs.Semantics.SparcTso.Footprint.c₂_mem v v' n

/-- The final footstep `([x:v, x̄:v₀], [x:3, x̄:v₀])` of `⟦P⟧_Λ` arises by `∥`. -/
theorem par_mem (v : ℕ) :
    ((union (gl () v) (bf () .zero), union (gl () 3) (bf () .zero)) : Footstep Unit ℕ) ∈
      parFp C₁ C₂ :=
  Proofs.Semantics.SparcTso.Footprint.par_mem v

/-- `ζ([ ])` and `ζ([x:1, ȳ:2₀])`, but neither `ζ([x:1, x̄:2₅])` nor `ζ([ȳ:1₁])`
(`x = false`, `y = true`). -/
theorem zeta_examples :
    Zeta (empty : BState Bool ℕ) ∧ Zeta (union (gl false 1) (bf true (.mk 2 0)) : BState Bool ℕ) ∧
      ¬ Zeta (union (gl false 1) (bf false (.mk 2 5)) : BState Bool ℕ) ∧
      ¬ Zeta (bf true (.mk 1 1) : BState Bool ℕ) :=
  Proofs.Semantics.SparcTso.Footprint.zeta_examples

end Example34

end Silmaril.Semantics.SparcTso
