module

public import Silmaril.SSA.KrishnaswamiDec16.Std.Fml.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/Fml.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16}

theorem proof_ptAny_eq_exD16 (x : Var Γ (.base .loc)) :
    ptAnyD16 (𝔸 := 𝔸) (.var x) = (ptD16 (.var (.s x)) (.var .z)).ex :=
  AssnD16.ext fun γ => Set.ext fun h => by
    show h ∈ (ptAnyD16 (.var x)).sat γ ↔ ∃ a : Val 𝔸, h ∈ (ptD16 (.var (.s x)) (.var .z)).sat (γ, a)
    rw [mem_ptAnyD16]
    refine exists_congr fun a => ?_
    rw [mem_ptD16, val_var_sD16, val_var_zD16]

theorem proof_write_preAtD16 (l : Tm sigD16 .pure Γ (.base .loc)) (v : Tm sigD16 .pure Γ (.base .val))
    (e : Tm sigD16 .pure Γ .unit) :
    ((specsD16 𝔸).sp SEOpD16.write).preAt (.pair l v) e = ptAnyD16 l :=
  AssnD16.ext fun γ => Set.ext fun h => by
    show (∃ v', h = Heap.single ((modelD16 𝔸).val (.pair l v) γ).1 v') ↔ _
    simp only [ModelD16.val]
    rfl

theorem proof_write_postAtD16 (l : Tm sigD16 .pure Γ (.base .loc)) (v : Tm sigD16 .pure Γ (.base .val))
    (e : Tm sigD16 .pure Γ .unit) :
    ((specsD16 𝔸).sp SEOpD16.write).postAt (.pair l v) e = (ptD16 l v).wk :=
  AssnD16.ext fun γ => Set.ext fun h => by
    show h = Heap.single ((modelD16 𝔸).val (.pair l v) γ.1).1 ((modelD16 𝔸).val (.pair l v) γ.1).2 ↔ _
    simp only [ModelD16.val]
    rfl

theorem proof_read_postAt_numD16 (l : Tm sigD16 .pure Γ (.base .loc)) (n : ℕ) :
    ((specsD16 𝔸).sp SEOpD16.read).postAt l (numTD16 n) =
      (isNumD16 (.var .z) n).star (ptD16 l (numTD16 n)).wk :=
  AssnD16.ext fun γ => Set.ext fun h => by
    show (γ.2 = (modelD16 𝔸).val (numTD16 n) γ.1 ∧
      h = Heap.single ((modelD16 𝔸).val l γ.1) ((modelD16 𝔸).val (numTD16 n) γ.1)) ↔ _
    rw [val_numTD16]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨emp, h, mem_isNumD16.2 ⟨?_, rfl⟩, ?_, join_comm (join_emp h)⟩
      · rw [val_var_zD16, h1]
      · show h ∈ (ptD16 l (numTD16 n)).sat γ.1
        rw [mem_ptD16, val_numTD16]
        exact h2
    · rintro ⟨h₁, h₂, hh₁, hh₂, hj⟩
      obtain ⟨e1, rfl⟩ := mem_isNumD16.1 hh₁
      have hh₂' : h₂ ∈ (ptD16 l (numTD16 n)).sat γ.1 := hh₂
      rw [mem_ptD16, val_numTD16] at hh₂'
      rw [val_var_zD16] at e1
      rw [← join_func hj (join_comm (join_emp h₂))] at hh₂'
      exact ⟨e1, hh₂'⟩

namespace BodyInD16

@[local simp] theorem proof_fml_lv (b : BodyInD16 𝔸 Γ) (n : ℕ) : (b.fml n).lv = n := rfl

end BodyInD16

theorem proof_fml_emp_assnD16 (n : ℕ) : ((BodyInD16.emp (𝔸 := 𝔸) (Γ := Γ)).fml n).assn = AssnD16.emp :=
  AssnD16.ext fun _ => Set.ext fun q =>
    ⟨fun ⟨h1, h2⟩ => Prod.ext (Body.mem_sem_emp.1 h1) h2, fun h => by
      obtain rfl : q = SepAlg.emp := h
      exact ⟨rfl, rfl⟩⟩

theorem proof_fml_pt_assnD16 (l : Tm sigD16 .pure Γ (.base .loc)) (v : Tm sigD16 .pure Γ (.base .val)) (n : ℕ) :
    ((BodyInD16.pt (𝔸 := 𝔸) l v).fml n).assn = liftAD16 (thrD16 𝔸) (ptD16 l v) :=
  AssnD16.ext fun γ => Set.ext fun q => by
    constructor
    · rintro ⟨h1, h2⟩
      have h1' := Body.mem_sem_pt.1 h1
      exact ⟨congrArg Prod.fst h1', congrArg Prod.snd h1', h2⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨Body.mem_sem_pt.2 (Prod.ext h1 h2), h3⟩

theorem proof_fml_ptAny_assnD16 (l : Tm sigD16 .pure Γ (.base .loc)) (n : ℕ) :
    ((BodyInD16.ptAny (𝔸 := 𝔸) l).fml n).assn = liftAD16 (thrD16 𝔸) (ptAnyD16 l) :=
  AssnD16.ext fun γ => Set.ext fun q => by
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨v, hv⟩ := Body.mem_sem_ptAny.1 h1
      exact ⟨⟨v, congrArg Prod.fst hv⟩, congrArg Prod.snd hv, h2⟩
    · rintro ⟨⟨v, h1⟩, h2, h3⟩
      exact ⟨Body.mem_sem_ptAny.2 ⟨v, Prod.ext h1 h2⟩, h3⟩

end

end Std

end SSA
