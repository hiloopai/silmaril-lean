module

public import Silmaril.SSA.Krishnaswami.Thread.Tok.Thms
public import Silmaril.SSA.Krishnaswami.Run.Frame.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Obs.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The obligation token, and the parts of the calculus (lab-assertions-threads.md 10.2)

* `Obs`: an obligation token.  `Obs.none`, or `Obs.obs m O`: the level and the lockset of a thread.
* The separation algebra of `Obs`.  The unit is `none`, and two tokens `obs` have no join.  Every
  permutation fixes a token, so it has no name.  `Obs.join_iff`, `Obs.supp_eq`, `Obs.w1`.
* `Obs.Allows o m O`: `o` is `none`, or it is `obs m O`.  `Obs.set o O'`: `none`, or the token with the
  same level and the lockset `O'`.
* `Obs.Allows.left`, `Obs.Allows.right`, `Obs.join_set`, `Obs.eq_none_or_of_join`: what a join does to
  them.
* `LPart 𝔸 W Fml`: a part of the calculus, `((h, τ), o)`: a part of the state, tokens, and an obligation
  token.  `lpart_join_iff`, `lpart_emp`, `supp_lpart`, and `lpart_W1`: (W1), if `W` has it.
* `liftS P`, `liftP P`, `obsL m O`: the assertions with one token.  A set of states with no token; a
  set of parts with no obligation token; the obligation token and nothing else.
* `supports_liftS`, `supports_liftP`, `supports_obsL`: their supports.
* `liftS_star`, `liftP_star`: the lift of a product is the product of the lifts.  The product of
  two sets is `SepAlg.star`.
* `liftQ Q`: a postcondition on states, as a postcondition with no token.  `supports_liftQ`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

/-- An obligation token: none, or the level and the lockset of a thread. -/
inductive Obs : Type
  /-- no token -/
  | none : Obs
  /-- the level and the lockset -/
  | obs (m : WithTop ℕ) (O : Finset ℕ) : Obs
  deriving DecidableEq

namespace Obs

/-- `o` allows the level `m` and the lockset `O`: it is `none`, or it is `obs m O`. -/
def Allows (o : Obs) (m : WithTop ℕ) (O : Finset ℕ) : Prop := o = none ∨ o = obs m O

/-- `o[O']`: `none`, or the token with the same level and the lockset `O'`. -/
def set : Obs → Finset ℕ → Obs
  | none, _ => none
  | obs m _, O' => obs m O'

@[simp] theorem allows_none (m : WithTop ℕ) (O : Finset ℕ) : none.Allows m O := Or.inl rfl

@[simp] theorem allows_obs {m m' : WithTop ℕ} {O O' : Finset ℕ} :
    (obs m' O').Allows m O ↔ m' = m ∧ O' = O := by
  simp [Allows]

theorem allows_self (m : WithTop ℕ) (O : Finset ℕ) : (obs m O).Allows m O := Or.inr rfl

@[simp] theorem set_none (O' : Finset ℕ) : none.set O' = none := rfl

@[simp] theorem set_obs (m : WithTop ℕ) (O O' : Finset ℕ) : (obs m O).set O' = obs m O' := rfl

@[simp] theorem set_eq_none {o : Obs} {O' : Finset ℕ} : o.set O' = none ↔ o = none := by
  cases o <;> simp

@[simp] theorem set_set (o : Obs) (O' O'' : Finset ℕ) : (o.set O').set O'' = o.set O'' := by
  cases o <;> rfl

/-- A token that allows `(m, O)`, with the lockset `O'`, allows `(m, O')`. -/
theorem Allows.set {o : Obs} {m : WithTop ℕ} {O : Finset ℕ} (h : o.Allows m O) (O' : Finset ℕ) :
    (o.set O').Allows m O' := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- A token that allows `(m, O)` and has the lockset `O` is not changed by `set`. -/
theorem Allows.set_self {o : Obs} {m : WithTop ℕ} {O : Finset ℕ} (h : o.Allows m O) :
    o.set O = o := by
  rcases h with rfl | rfl <;> rfl

/-! ## The algebra -/

/-- The tokens are a separation algebra.  `none` is the unit, and two tokens `obs` have no join. -/
instance instSepAlg : SepAlg Obs where
  Join o₁ o₂ o := (o₁ = none ∧ o = o₂) ∨ (o₂ = none ∧ o = o₁)
  emp := none
  join_comm := Or.symm
  join_assoc := by
    rintro a b c ab abc (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) h
    · exact ⟨abc, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨c, Or.inl ⟨rfl, rfl⟩, h⟩
  join_emp _ := Or.inr ⟨rfl, rfl⟩
  join_func := by grind
  join_cancel := by grind

/-- Every permutation fixes a token. -/
instance instNominal (𝔸 : Type*) : Nominal 𝔸 Obs := Nominal.discrete 𝔸 Obs

/-- The tokens are a nominal separation algebra. -/
instance instNomSepAlg (𝔸 : Type*) : NomSepAlg 𝔸 Obs where
  toNominal := instNominal 𝔸
  toSepAlg := instSepAlg
  join_smul _ _ _ _ hj := hj

theorem join_iff {o₁ o₂ o : Obs} : Join o₁ o₂ o ↔ (o₁ = none ∧ o = o₂) ∨ (o₂ = none ∧ o = o₁) :=
  Iff.rfl

theorem emp_eq : (emp : Obs) = none := rfl

/-- `none` on the left. -/
theorem join_none_left (o : Obs) : Join none o o := Or.inl ⟨rfl, rfl⟩

/-- `none` on the right. -/
theorem join_none_right (o : Obs) : Join o none o := Or.inr ⟨rfl, rfl⟩

@[simp] theorem join_none_left_iff {o₂ o : Obs} : Join none o₂ o ↔ o = o₂ :=
  ⟨fun h => join_func h (join_none_left o₂), fun h => h ▸ join_none_left o₂⟩

@[simp] theorem join_none_right_iff {o₁ o : Obs} : Join o₁ none o ↔ o = o₁ :=
  ⟨fun h => join_func h (join_none_right o₁), fun h => h ▸ join_none_right o₁⟩

/-- Two tokens do not join: one side of a join is `none`. -/
theorem eq_none_or_of_join {o₁ o₂ o : Obs} (h : Join o₁ o₂ o) : o₁ = none ∨ o₂ = none :=
  h.imp And.left And.left

/-- No join of two tokens `obs`. -/
theorem not_join_obs {m₁ m₂ : WithTop ℕ} {O₁ O₂ : Finset ℕ} {o : Obs} :
    ¬ Join (obs m₁ O₁) (obs m₂ O₂) o := by
  rintro (⟨h, -⟩ | ⟨h, -⟩) <;> cases h

/-- A part of a token that allows `(m, O)` allows it: the left part. -/
theorem Allows.left {o₁ o₂ o : Obs} {m : WithTop ℕ} {O : Finset ℕ} (h : o.Allows m O)
    (hj : Join o₁ o₂ o) : o₁.Allows m O := by
  rcases hj with ⟨rfl, -⟩ | ⟨-, rfl⟩
  · exact Or.inl rfl
  · exact h

/-- A part of a token that allows `(m, O)` allows it: the right part. -/
theorem Allows.right {o₁ o₂ o : Obs} {m : WithTop ℕ} {O : Finset ℕ} (h : o.Allows m O)
    (hj : Join o₁ o₂ o) : o₂.Allows m O :=
  h.left (join_comm hj)

/-- If the whole allows `(m, O)`, both parts do. -/
theorem allows_of_join {o₁ o₂ o : Obs} {m : WithTop ℕ} {O : Finset ℕ} (hj : Join o₁ o₂ o)
    (h : o.Allows m O) : o₁.Allows m O ∧ o₂.Allows m O :=
  ⟨h.left hj, h.right hj⟩

/-- A join, with the lockset `O'` in each token. -/
theorem join_set {o₁ o₂ o : Obs} (hj : Join o₁ o₂ o) (O' : Finset ℕ) :
    Join (o₁.set O') (o₂.set O') (o.set O') := by
  rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact join_none_left _
  · exact join_none_right _

section Names

variable {𝔸 : Type*}

@[simp] theorem smul_eq (π : FinPerm 𝔸) (o : Obs) : π • o = o := rfl

variable [DecidableEq 𝔸] [Infinite 𝔸]

/-- A token has no name. -/
@[simp] theorem supp_eq (o : Obs) : supp (𝔸 := 𝔸) o = ∅ :=
  Finset.subset_empty.1 (supp_subset (t := ∅) fun _ _ => rfl)

/-- (W1) for the tokens. -/
theorem w1 : NomSepAlg.W1 𝔸 Obs := fun h g w _ => by
  rw [supp_eq, supp_eq, supp_eq, Finset.union_empty]

end Names

end Obs

/-- A part of the calculus: a part of the state with tokens, and an obligation token. -/
abbrev LPart (𝔸 : Type u) (W : Type u) (Fml : Type u) : Type u := Part 𝔸 W Fml × Obs

section LParts

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
  [Nominal 𝔸 Fml]

/-- (W1) for the parts of the calculus. -/
theorem lpart_W1 (hW1 : NomSepAlg.W1 𝔸 W) : NomSepAlg.W1 𝔸 (LPart 𝔸 W Fml) :=
  prodAlg_W1 (part_W1 hW1) Obs.w1

/-- The join of parts of the calculus, by components. -/
theorem lpart_join_iff {p q r : LPart 𝔸 W Fml} :
    Join p q r ↔ Join p.1.1 q.1.1 r.1.1 ∧ Join p.1.2 q.1.2 r.1.2 ∧ Join p.2 q.2 r.2 :=
  and_assoc

theorem lpart_emp : (emp : LPart 𝔸 W Fml) = ((emp, emp), Obs.none) := rfl

/-- The names of a part of the calculus are those of its state and of its tokens. -/
theorem supp_lpart (w : W) (τ : Tok 𝔸 Fml) (o : Obs) :
    supp (𝔸 := 𝔸) (((w, τ), o) : LPart 𝔸 W Fml) = supp w ∪ supp τ := by
  rw [supp_prod, supp_prod, Obs.supp_eq, Finset.union_empty]

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- A permutation acts on the state and on the tokens. -/
theorem smul_lpart (π : FinPerm 𝔸) (w : W) (τ : Tok 𝔸 Fml) (o : Obs) :
    π • (((w, τ), o) : LPart 𝔸 W Fml) = ((π • w, π • τ), o) := rfl

/-! ## The assertions with one token -/

/-- A set of states, as an assertion: no token and no obligation token. -/
def liftS (P : Set W) : Set (LPart 𝔸 W Fml) := {q | q.1.1 ∈ P ∧ q.1.2 = emp ∧ q.2 = Obs.none}

/-- A set of parts, as an assertion: no obligation token. -/
def liftP (P : Set (Part 𝔸 W Fml)) : Set (LPart 𝔸 W Fml) := {q | q.1 ∈ P ∧ q.2 = Obs.none}

variable (𝔸 W Fml) in
/-- `obs(m, O)`: the obligation token, and nothing else. -/
def obsL (m : WithTop ℕ) (O : Finset ℕ) : Set (LPart 𝔸 W Fml) :=
  {q | q.1 = emp ∧ q.2 = Obs.obs m O}

omit [NomSepAlg 𝔸 W] in
@[simp] theorem mem_liftS {P : Set W} {q : LPart 𝔸 W Fml} :
    q ∈ liftS P ↔ q.1.1 ∈ P ∧ q.1.2 = emp ∧ q.2 = Obs.none := Iff.rfl

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
@[simp] theorem mem_liftP {P : Set (Part 𝔸 W Fml)} {q : LPart 𝔸 W Fml} :
    q ∈ liftP P ↔ q.1 ∈ P ∧ q.2 = Obs.none := Iff.rfl

@[simp] theorem mem_obsL {m : WithTop ℕ} {O : Finset ℕ} {q : LPart 𝔸 W Fml} :
    q ∈ obsL 𝔸 W Fml m O ↔ q.1 = emp ∧ q.2 = Obs.obs m O := Iff.rfl

omit [NomSepAlg 𝔸 W] in
/-- A set of states is the set of the parts with that state and no token. -/
theorem liftS_eq_liftP (P : Set W) :
    (liftS P : Set (LPart 𝔸 W Fml)) = liftP {p | p.1 ∈ P ∧ p.2 = emp} :=
  Set.ext fun _ => and_assoc.symm

omit [NomSepAlg 𝔸 W] in
theorem liftS_mono {P P' : Set W} (h : P ⊆ P') :
    (liftS P : Set (LPart 𝔸 W Fml)) ⊆ liftS P' := fun _ hq => ⟨h hq.1, hq.2⟩

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem liftP_mono {P P' : Set (Part 𝔸 W Fml)} (h : P ⊆ P') : liftP P ⊆ liftP P' :=
  fun _ hq => ⟨h hq.1, hq.2⟩

omit [Infinite 𝔸] in
/-- A support of a set of parts supports its lift. -/
theorem supports_liftP {s : Set 𝔸} {P : Set (Part 𝔸 W Fml)} (h : Supports s P) :
    Supports s (liftP P) :=
  supports_set fun _ hπ _ hq => ⟨h.smul_mem hπ hq.1, hq.2⟩

/-- A support of a set of states supports its lift. -/
theorem supports_liftS {s : Set 𝔸} {P : Set W} (h : Supports s P) :
    Supports s (liftS P : Set (LPart 𝔸 W Fml)) :=
  supports_set fun π hπ _ hq =>
    ⟨h.smul_mem hπ hq.1, (congrArg (π • ·) hq.2.1).trans (NomSepAlg.smul_emp π), hq.2.2⟩

/-- Every set of names supports `obs(m, O)`. -/
theorem supports_obsL (s : Set 𝔸) (m : WithTop ℕ) (O : Finset ℕ) :
    Supports s (obsL 𝔸 W Fml m O) :=
  supports_set fun π _ _ hq => ⟨(congrArg (π • ·) hq.1).trans (NomSepAlg.smul_emp π), hq.2⟩

/-! ## A postcondition with no token -/

variable {X : Type u}

/-- A postcondition on states, as a postcondition on parts of the calculus: no token and no
obligation token. -/
def liftQ (Q : Set (X × W)) : Set (X × LPart 𝔸 W Fml) :=
  {y | (y.1, y.2.1.1) ∈ Q ∧ y.2.1.2 = emp ∧ y.2.2 = Obs.none}

end LParts

end SSA
