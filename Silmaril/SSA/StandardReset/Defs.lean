module

public import Silmaril.SSA.ResetSimulation.Thms

/-! # A derivation test on Neel Krishnaswami's standard heap

New construction for base §4.9, theory §5.5. See NOTICES/KrishnaswamiSSA
for revision 80df7eaef18731316a51ccf036a32b6eb662b033.
-/

@[expose] public noncomputable section
namespace SSA.StandardReset
open Ref Nom SepAlg
open scoped Pointwise

abbrev sig := Std.sig
abbrev W := Heap ℕ
abbrev I := Std.model ℕ
abbrev E := HeapTypicality.effects ℕ
abbrev sg := Std.specs ℕ
abbrev U : sig.Ty := .unit
abbrev Bit : sig.Ty := .sum .unit .unit
abbrev A := I.sig.Act
abbrev inh (T : sig.Ty) (F : Fam ℕ (I.ty T) W) : A := ⟨.inr (.inhale T),F⟩
abbrev exh (T : sig.Ty) (F : Fam ℕ (I.ty T) W) : A := ⟨.inr (.exhale T),F⟩

/-- A nonsingleton family of heaps with no name shared by all nonempty members. -/
def Spread (P : Set W) : Prop :=
  ¬ P.Subsingleton ∧ ∀ n : ℕ, ∃ w ∈ P, w ≠ emp ∧ n ∉ supp w

/-- The observer records only unit-returning inhales of spread families. -/
def Mark (a : A) : Prop :=
  ∃ F : Fam ℕ (I.ty U) W, a = inh U F ∧ Spread (F.sat .unit)

/-- A sticky bit. Divergence is unchanged. -/
def next (a : A) (i : Bool) : Bool := @ite _ (Mark a) (Classical.propDecidable _) true i

/-- A single exclusive cell containing a whole standard heap and an observation bit. -/
inductive World | emp | at (heap : W) (bit : Bool)

instance : Nominal ℕ World where
  smul π v := match v with | .emp => .emp | .at w i => .at (π • w) i
  one_smul := by rintro (_|⟨w,i⟩); rfl; exact congrArg (World.at · i) (one_smul _ w)
  mul_smul := by rintro π ρ (_|⟨w,i⟩); rfl; exact congrArg (World.at · i) (mul_smul π ρ w)
  exists_supports := by
    rintro (_|⟨w,i⟩)
    · exact ⟨∅,fun _ _ => rfl⟩
    · exact ⟨supp w,fun _ h => congrArg (World.at · i) (smul_eq_of_fixes_supp h)⟩

instance : NomSepAlg ℕ World where
  toNominal := inferInstance
  emp := .emp
  Join x y z := (x = .emp ∧ y = z) ∨ (y = .emp ∧ x = z)
  join_emp _ := .inr ⟨rfl, rfl⟩
  join_comm := Or.symm
  join_func := by grind
  join_cancel := by grind
  join_assoc := by
    rintro a b c ab abc (⟨rfl,rfl⟩|⟨rfl,rfl⟩) h
    · exact ⟨abc,h,.inl ⟨rfl,rfl⟩⟩
    · exact ⟨c,.inl ⟨rfl,rfl⟩,h⟩
  join_smul := by rintro π _ _ _ (⟨rfl,rfl⟩|⟨rfl,rfl⟩); exact .inl ⟨rfl,rfl⟩; exact .inr ⟨rfl,rfl⟩

def outcomes (a : A) (v : World) : Set (Res ℕ (I.sig.R a × World)) :=
  {o | ∃ w i D O x r, v = .at w i ∧ I.M.step a w = some O ∧ Res.mk D (x,r) ∈ O ∧
    o = Res.mk D (x,World.at r (next a i))}

/-- The nominal steps, with a bit appended. Faulting actions block. -/
def aux : Machine ℕ I.sig World where step a v := some (outcomes a v)

variable {X : Type} [Nominal ℕ X]

def pre (P : Set W) : Set World := {v | ∃ h g w i, h ∈ P ∧ Join h g w ∧ v = .at w i}

def post (J : Set (X × W)) : Set (X × World) := {z | z.2 ∈ pre {h | (z.1,h) ∈ J}}

def keep (c : I.T X) (P : Set World) : Prop :=
  ∀ w i, World.at w i ∈ P → ∀ D x v, aux.Exits c (.at w i) D x v → ∃ r, v = .at r i

def valid (m : Mode) (e : Fx) (D : Finset ℕ) (c : I.T X)
    (P : Set W) (J : Set (X × W)) (f : X → Fx) : Prop :=
  aux.HoldsL m e D c (pre P) (post J) f ∧ (e.nb → keep c (pre P))

def agrees (c k : I.T X) (P : Set W) : Prop := aux.Agree c k (pre P)

def Test (j : Judg I E) : Prop :=
  match j with
  | .reg m J r P ε => ∀ γ, valid m (E.fx ε) (supp γ) (r.den γ) (P.sat γ) (J.post γ) J.fx
  | .lab m J u N => ∀ γ x, valid m (N.fx x) (supp γ ∪ supp x) (u.den γ x)
      (N.at γ x) (J.post γ) J.fx
  | .eqReg _ r s P => ∀ γ, agrees (r.den γ) (s.den γ) (P.sat γ)
  | .eqLab _ u v N => ∀ γ x, agrees (u.den γ x) (v.den γ x) (N.at γ x)

open ResetSimulation Silmaril.SSA.FixIgnores

abbrev Loc : sig.Ty := .base .loc
abbrev ctx : Ctx sig := [Loc,Loc,Loc]

/-- Two cells with different values. Adjacent directed edges conflict. -/
def edge (a b : ℕ) : W := (Heap.single a (.num 0)).set b (.num 1)

theorem edge_perm (π : FinPerm ℕ) (a b : ℕ) : π • edge a b = edge (π a) (π b) := by
  unfold edge
  rw [Heap.smul_set,Heap.smul_single]
  rfl

/-- All three edges on distinct vertices. No address is on every edge. -/
def cycle (a b c : ℕ) : Set W :=
  {w | a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ (w = edge a b ∨ w = edge b c ∨ w = edge c a)}

/-- Read the vertices from the environment. The loop argument is unit. -/
def triangle : Assn I (U :: ctx) where
  sat γ := cycle γ.1.1.1.2 γ.1.1.2 γ.1.2
  smul_mem := by
    rintro π ⟨⟨⟨⟨_,a⟩,b⟩,c⟩,_⟩ w ⟨x,y,z,h⟩
    refine ⟨π.injective.ne x,π.injective.ne y,π.injective.ne z,?_⟩
    rcases h with rfl|rfl|rfl <;> rw [edge_perm] <;>
      first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)

def sample : I.env ctx := (((.unit,0),1),2)
abbrev M := inv Assn.emp triangle
abbrev K := rest (Assn.emp : Assn I (U :: ctx))
abbrev drop := remove triangle .stoup

end SSA.StandardReset
