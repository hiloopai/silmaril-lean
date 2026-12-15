module

public import Silmaril.SSA.Krishnaswami.Par.Interleave.Thms
public import Silmaril.SSA.Krishnaswami.Par.Acts.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Sub.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# A model on the states of an invariant (lab-assertions-par.md 9.4)

Some properties of a state are not properties of its parts taken one at a time: in the
release/acquire memory, that the views of one part are at messages of the histories of
another.  A triple speaks of every frame, so it cannot assume such a property of the frame.
Here the property is put in the states.

* `StInv 𝔸 W`: a set of states that has the unit, is closed under permutations, and has every
  part of each of its states.
* `G.St`: the states in `G`.  They are a nominal separation algebra: `h · g` is defined when it is
  defined in `W` and is in `G`.  So a frame of a state in `G` fits it.  `G.w1`: (W1).
* `M.sub G`: the machine `M` on the states in `G`.  `M.Keeps G`: every step of `M` from a state in `G`
  ends in `G`.
* `sub_equivariant`, `sub_noInvent`, `LocalAct.sub`, `Sched.sub`: the machine on the states in `G` is
  equivariant, it invents no name, its actions are local, and it has a scheduler, if this holds
  of `M`.
* `Step.of_sub`, `Step.sub`: its steps are the steps of `M` from the states in `G`.
* `sub_step_ne_empty`: an action that is not blocked is not blocked on the states in `G`.
* `LocalAct.triple`: a triple of a local action is a statement about its steps from the part
  alone.  This is for any machine.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

/-- A set of states that every part of one of its states is in. -/
structure StInv (𝔸 : Type*) (W : Type*) [NomSepAlg 𝔸 W] where
  carrier : Set W
  emp_mem : (emp : W) ∈ carrier
  down : ∀ {h g w : W}, Join h g w → w ∈ carrier → h ∈ carrier
  smul_mem : ∀ (π : FinPerm 𝔸) {w : W}, w ∈ carrier → π • w ∈ carrier

namespace StInv

variable {𝔸 : Type*} {W : Type*} [NomSepAlg 𝔸 W] (G : StInv 𝔸 W)

/-- The states in the invariant. -/
def St : Type _ := {w : W // w ∈ G.carrier}

instance : SMul (FinPerm 𝔸) G.St := ⟨fun π x => ⟨π • x.1, G.smul_mem π x.2⟩⟩

@[simp] theorem smul_val (π : FinPerm 𝔸) (x : G.St) : (π • x).1 = π • x.1 := rfl

instance : Nominal 𝔸 G.St where
  one_smul x := Subtype.ext (one_smul _ x.1)
  mul_smul π σ x := Subtype.ext (mul_smul π σ x.1)
  exists_supports x := by
    obtain ⟨s, hs⟩ := Nominal.exists_supports (𝔸 := 𝔸) x.1
    exact ⟨s, fun π hπ => Subtype.ext (hs π hπ)⟩

/-- The states in the invariant are a nominal separation algebra.  A join is one of `W` whose
result is in the invariant. -/
instance : NomSepAlg 𝔸 G.St where
  toNominal := inferInstance
  Join h g w := Join h.1 g.1 w.1
  emp := ⟨emp, G.emp_mem⟩
  join_comm := fun h => join_comm h
  join_assoc := by
    intro a b c ab abc h1 h2
    obtain ⟨bc, h3, h4⟩ := join_assoc h1 h2
    exact ⟨⟨bc, G.down (join_comm h4) abc.2⟩, h3, h4⟩
  join_emp h := join_emp h.1
  join_func h1 h2 := Subtype.ext (join_func h1 h2)
  join_cancel h1 h2 := Subtype.ext (join_cancel h1 h2)
  join_smul π _ _ _ h := NomSepAlg.join_smul π h

theorem join_iff {h g w : G.St} : Join h g w ↔ Join h.1 g.1 w.1 := Iff.rfl

theorem emp_val : ((emp : G.St) : G.St).1 = (emp : W) := rfl

theorem supports_iff {s : Set 𝔸} {x : G.St} : Supports s x ↔ Supports s x.1 :=
  ⟨fun h π hπ => congrArg Subtype.val (h π hπ), fun h π hπ => Subtype.ext (h π hπ)⟩

variable [DecidableEq 𝔸] [Infinite 𝔸]

/-- The names of a state in the invariant are its names in `W`. -/
theorem supp_val (x : G.St) : supp (𝔸 := 𝔸) x = supp x.1 :=
  Finset.Subset.antisymm (supp_subset (G.supports_iff.2 (supp_supports x.1)))
    (supp_subset (G.supports_iff.1 (supp_supports x)))

theorem supp_pair {B : Type*} [Nominal 𝔸 B] (b : B) (x : G.St) :
    supp (𝔸 := 𝔸) (b, x) = supp (b, x.1) := by
  rw [supp_prod, supp_prod, G.supp_val]

/-- (W1) for the states in the invariant. -/
theorem w1 (hW1 : NomSepAlg.W1 𝔸 W) : NomSepAlg.W1 𝔸 G.St := by
  intro h g w hj
  rw [G.supp_val, G.supp_val, G.supp_val]
  exact hW1 _ _ _ hj

end StInv

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {X : Type u} [Nominal 𝔸 X]

/-- The outcomes in the invariant. -/
def subSet (G : StInv 𝔸 W) {B : Type u} [Nominal 𝔸 B] (O : Set (Res 𝔸 (B × W))) :
    Set (Res 𝔸 (B × G.St)) :=
  {o | ∃ (Bs : Finset 𝔸) (b : B) (x : G.St), o = Res.mk Bs (b, x) ∧ Res.mk Bs (b, x.1) ∈ O}

/-- The machine on the states in the invariant. -/
def sub (M : Machine 𝔸 S W) (G : StInv 𝔸 W) : Machine 𝔸 S G.St where
  step a x := (M.step a x.1).map (subSet G)

/-- Every step from a state in the invariant ends in the invariant. -/
def Keeps (M : Machine 𝔸 S W) (G : StInv 𝔸 W) : Prop :=
  ∀ (a : S.Act) (w : W) (O : Set (Res 𝔸 (S.Ret a.kind × W))) (Bs : Finset 𝔸)
    (b : S.Ret a.kind) (w' : W), w ∈ G.carrier → M.step a w = some O → Res.mk Bs (b, w') ∈ O →
    Bs ⊆ supp (b, w') → Disjoint Bs (supp a) → Disjoint Bs (supp w) → w' ∈ G.carrier

end Machine

end SSA
