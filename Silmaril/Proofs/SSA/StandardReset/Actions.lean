module

public import Silmaril.SSA.StandardReset.Defs

/-! Equivariance and the exact nominal quotient of the auxiliary results. -/

@[expose] public noncomputable section
namespace SSA.StandardReset.Proofs
open Ref Nom SepAlg Machine
open scoped Pointwise
variable {X : Type} [Nominal ℕ X]

theorem equivariant : I.mach.Equivariant := Std.equivariant
theorem noInvent : I.mach.NoInvent := Std.noInvent
theorem w1 : NomSepAlg.W1 ℕ W := Heap.w1

theorem nominal_sound {j : Judg I E} (h : Der sg E j) : j.Valid :=
  Der.sound equivariant noInvent w1 Std.w2 Std.specs_valid (fun _ _ _ _ h => h.elim) h

theorem world_supp (w : W) (i : Bool) : supp (𝔸 := ℕ) (World.at w i) = supp w := by
  apply Finset.Subset.antisymm
  · exact supp_subset fun _ hp => congrArg (World.at · i) (smul_eq_of_fixes_supp hp)
  · exact supp_subset fun _ hp => (World.at.inj (smul_eq_of_fixes_supp hp)).1

theorem emp_supp : supp (𝔸 := ℕ) World.emp = ∅ :=
  Finset.subset_empty.mp (supp_subset fun _ _ => rfl)

theorem spread_perm {P} (h : Spread P) (π : FinPerm ℕ) : Spread (π • P) := by
  constructor
  · intro s
    exact h.1 (fun _ a _ b => smul_left_cancel π
      (s (Set.smul_mem_smul_set a) (Set.smul_mem_smul_set b)))
  · intro n
    obtain ⟨w,hw,hn,hs⟩ := h.2 (π⁻¹ n)
    refine ⟨π • w, Set.smul_mem_smul_set hw,?_,fun e => hs (mem_supp_smul.mp e)⟩
    exact fun e => hn (smul_left_cancel π (e.trans (NomSepAlg.smul_emp π).symm))

theorem mark_perm {a : A} (h : Mark a) (π : FinPerm ℕ) : Mark (π • a) := by
  obtain ⟨F,rfl,h⟩ := h
  exact ⟨π • F,rfl,spread_perm h π⟩

theorem next_perm (π : FinPerm ℕ) (a : A) (i) : next (π • a) i = next a i := by
  have e : Mark (π • a) ↔ Mark a :=
    ⟨fun h => inv_smul_smul π a ▸ mark_perm h π⁻¹,fun h => mark_perm h π⟩
  rw [next,next,propext e]

theorem safe (c : I.T X) (v) : ¬ aux.Faults c v := by
  rintro ⟨_,_,_,_,_,_,h⟩
  exact Option.some_ne_none _ h

theorem splitRes {D F : Finset ℕ} {x y : X} {r w i j}
    (h : Res.mk D (x,World.at r i) = Res.mk F (y,World.at w j)) :
    i = j ∧ Res.mk D (x,r) = Res.mk F (y,w) := by
  obtain ⟨π,e,k⟩ := Res.mk_eq_mk.mp h
  obtain ⟨h1,h2⟩ := Prod.mk.inj e
  obtain ⟨hr,rfl⟩ := World.at.inj h2
  refine ⟨rfl,Res.mk_eq_mk.mpr ⟨π,Prod.ext h1 hr,?_⟩⟩
  simpa only [supp_prod,world_supp] using k

theorem projectRes {D F : Finset ℕ} {x y : X} {w v i}
    (h : Res.mk D (x,v) = Res.mk F (y,World.at w i)) :
    ∃ r, v = .at r i ∧ Res.mk D (x,r) = Res.mk F (y,w) := by
  cases v with
  | emp => obtain ⟨_,e,_⟩ := Res.mk_eq_mk.mp h; cases congrArg Prod.snd e
  | «at» r j => obtain ⟨rfl,e⟩ := splitRes h; exact ⟨r,rfl,e⟩

theorem liftRes {D F : Finset ℕ} {x y : X} {r w : W}
    (h : Res.mk D (x,r) = Res.mk F (y,w)) (i) :
    Res.mk D (x,World.at r i) = Res.mk F (y,World.at w i) := by
  obtain ⟨π,e,k⟩ := Res.mk_eq_mk.mp h
  obtain ⟨h1,h2⟩ := Prod.mk.inj e
  refine Res.mk_eq_mk.mpr ⟨π,Prod.ext h1 (congrArg (World.at · i) h2),?_⟩
  simpa only [supp_prod,world_supp] using k

theorem aux_noInvent : aux.NoInvent := by
  intro a v O e o h
  obtain rfl := Option.some.inj e
  obtain ⟨w,i,D,O,x,r,rfl,e,h,rfl⟩ := h
  have n := (withGhost_noInvent (El := TyDen I.base) noInvent w1) a w O e _ h
  simpa only [Res.supp_mk,supp_prod,world_supp] using n

private theorem perm (π : FinPerm ℕ) (a : A) (v : World)
    (o : Res ℕ (I.sig.R a × World)) (ho : o ∈ outcomes a v) :
    π • o ∈ outcomes (π • a) (π • v) := by
  obtain ⟨w,i,D,O,x,r,rfl,e,h,rfl⟩ := ho
  refine ⟨π • w,i,D.map π.toEmbedding,(π • ·) '' O,π • x,π • r,rfl,?_,?_,?_⟩
  · exact (withGhost_equivariant (El := TyDen I.base) equivariant π a w).trans (congrArg _ e)
  · exact ⟨_,h,rfl⟩
  · rw [next_perm]; rfl

theorem aux_equivariant : aux.Equivariant := by
  rintro π ⟨k,x⟩ v
  change some (outcomes ⟨k,π • x⟩ (π • v)) = some ((π • ·) '' outcomes ⟨k,x⟩ v)
  congr 1
  ext o
  constructor
  · intro ho
    have hh := perm π⁻¹ ⟨k,π • x⟩ (π • v) o ho
    change π⁻¹ • o ∈ outcomes ⟨k,π⁻¹ • π • x⟩ (π⁻¹ • π • v) at hh
    rw [inv_smul_smul,inv_smul_smul] at hh
    exact ⟨_,hh,smul_inv_smul _ _⟩
  · rintro ⟨y,hy,rfl⟩
    exact perm π ⟨k,x⟩ v y hy

end SSA.StandardReset.Proofs
