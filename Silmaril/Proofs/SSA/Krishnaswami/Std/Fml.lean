module

public import Silmaril.SSA.Krishnaswami.Std.Fml.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Fml.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig}

theorem proof_ptAny_eq_ex (x : Var Γ (.base .loc)) :
    ptAny (𝔸 := 𝔸) (.var x) = (pt (.var (.s x)) (.var .z)).ex :=
  Assn.ext fun γ => Set.ext fun h => by
    show h ∈ (ptAny (.var x)).sat γ ↔ ∃ a : Val 𝔸, h ∈ (pt (.var (.s x)) (.var .z)).sat (γ, a)
    rw [mem_ptAny]
    refine exists_congr fun a => ?_
    rw [mem_pt, val_var_s, val_var_z]

theorem proof_write_preAt (l : Tm sig .pure Γ (.base .loc)) (v : Tm sig .pure Γ (.base .val))
    (e : Tm sig .pure Γ .unit) :
    ((specs 𝔸).sp SEOp.write).preAt (.pair l v) e = ptAny l :=
  Assn.ext fun γ => Set.ext fun h => by
    show (∃ v', h = Heap.single ((model 𝔸).val (.pair l v) γ).1 v') ↔ _
    simp only [Model.val]
    rfl

theorem proof_write_postAt (l : Tm sig .pure Γ (.base .loc)) (v : Tm sig .pure Γ (.base .val))
    (e : Tm sig .pure Γ .unit) :
    ((specs 𝔸).sp SEOp.write).postAt (.pair l v) e = (pt l v).wk :=
  Assn.ext fun γ => Set.ext fun h => by
    show h = Heap.single ((model 𝔸).val (.pair l v) γ.1).1 ((model 𝔸).val (.pair l v) γ.1).2 ↔ _
    simp only [Model.val]
    rfl

theorem proof_read_postAt_num (l : Tm sig .pure Γ (.base .loc)) (n : ℕ) :
    ((specs 𝔸).sp SEOp.read).postAt l (numT n) =
      (isNum (.var .z) n).star (pt l (numT n)).wk :=
  Assn.ext fun γ => Set.ext fun h => by
    show (γ.2 = (model 𝔸).val (numT n) γ.1 ∧
      h = Heap.single ((model 𝔸).val l γ.1) ((model 𝔸).val (numT n) γ.1)) ↔ _
    rw [val_numT]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨emp, h, mem_isNum.2 ⟨?_, rfl⟩, ?_, join_comm (join_emp h)⟩
      · rw [val_var_z, h1]
      · show h ∈ (pt l (numT n)).sat γ.1
        rw [mem_pt, val_numT]
        exact h2
    · rintro ⟨h₁, h₂, hh₁, hh₂, hj⟩
      obtain ⟨e1, rfl⟩ := mem_isNum.1 hh₁
      have hh₂' : h₂ ∈ (pt l (numT n)).sat γ.1 := hh₂
      rw [mem_pt, val_numT] at hh₂'
      rw [val_var_z] at e1
      rw [← join_func hj (join_comm (join_emp h₂))] at hh₂'
      exact ⟨e1, hh₂'⟩

namespace BodyIn

@[local simp] theorem proof_fml_lv (b : BodyIn 𝔸 Γ) (n : ℕ) : (b.fml n).lv = n := rfl

end BodyIn

theorem proof_fml_emp_assn (n : ℕ) : ((BodyIn.emp (𝔸 := 𝔸) (Γ := Γ)).fml n).assn = Assn.emp :=
  Assn.ext fun _ => Set.ext fun q =>
    ⟨fun ⟨h1, h2⟩ => Prod.ext (Body.mem_sem_emp.1 h1) h2, fun h => by
      obtain rfl : q = SepAlg.emp := h
      exact ⟨rfl, rfl⟩⟩

theorem proof_fml_pt_assn (l : Tm sig .pure Γ (.base .loc)) (v : Tm sig .pure Γ (.base .val)) (n : ℕ) :
    ((BodyIn.pt (𝔸 := 𝔸) l v).fml n).assn = liftA (thr 𝔸) (pt l v) :=
  Assn.ext fun γ => Set.ext fun q => by
    constructor
    · rintro ⟨h1, h2⟩
      have h1' := Body.mem_sem_pt.1 h1
      exact ⟨congrArg Prod.fst h1', congrArg Prod.snd h1', h2⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨Body.mem_sem_pt.2 (Prod.ext h1 h2), h3⟩

theorem proof_fml_ptAny_assn (l : Tm sig .pure Γ (.base .loc)) (n : ℕ) :
    ((BodyIn.ptAny (𝔸 := 𝔸) l).fml n).assn = liftA (thr 𝔸) (ptAny l) :=
  Assn.ext fun γ => Set.ext fun q => by
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨v, hv⟩ := Body.mem_sem_ptAny.1 h1
      exact ⟨⟨v, congrArg Prod.fst hv⟩, congrArg Prod.snd hv, h2⟩
    · rintro ⟨⟨v, h1⟩, h2, h3⟩
      exact ⟨Body.mem_sem_ptAny.2 ⟨v, Prod.ext h1 h2⟩, h3⟩

end

end Std

end SSA
