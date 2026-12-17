module

public import Silmaril.SSA.KrishnaswamiSplitS3.Thread.PoolLazyFwd.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdStart.lean
   Revision f590ad4c25f3d06f230ba6003979ce238038d957. See NOTICES/KrishnaswamiSSA. -/

public section

universe u
namespace SSA.Vf590ad4c.SC.Pool
open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt)
open _root_.SSA.Ve2a996fe.SC.Pool
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

theorem proof_fwdStartOk (E : SSA.Pool.Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (own : W → Finset 𝔸)
    (G : Finset 𝔸) (Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop)
    (τz : Zr → Z) (d : Zr → Tree (thrSigF 𝔸 Fml S).R Y) :
    FwdStartOk M sem E own G Rs F τz d := by
  intro D σr σ g o sn hR htbl hP hKl hlib htk hgf hkf hsf hfs hfit hgp hK
  have hb : bdPerm ([] : List (𝔸 × 𝔸)) = 1 := rfl
  have hsh : (LzSt.shown (LzSt.start S Y g o sn : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q))) = g :=
    LzSt.shown_start g o sn
  refine
    { fixG := fun a _ => rfl
      names := ⟨D, Finset.Subset.refl _, hK.pool, hK.state,
        fun a ha => ha⟩
      restOut := rfl
      gKnown := hP.seen.2.1.trans hP.seen.1
      st := rfl
      env := (one_smul _ _).symm
      round := by rw [one_smul]; exact hR
      proph := ?_
      every := ?_
      rest := ?_
      tbl := ?_
      restTbl := rfl
      dirty := ?_
      preFst := List.nodup_nil
      thPriv := by simp [LzSt.start, Tbl.nil, FMap.empty]
      prodR := ?_
      phase := Or.inl ⟨rfl, g, sn, rfl, hgp, hP⟩
      libFree := hlib
      tkFree := htk
      gFree := hgf
      keyFree := by
        simpa [LzSt.start, FMap.empty] using hkf
      slotFree := by rw [hsh]; exact hsf
      privTk := by simp [LzSt.start]
      freeSeen := hfs
      freeWait := by simp [LzSt.start]
      pcFreeL := fun h => absurd rfl h
      slotPriv := fun _ _ => Finset.disjoint_empty_right _
      privLk := fun _ _ _ _ _ _ => Finset.disjoint_empty_right _
      privTh := fun _ _ _ _ => Or.inl fun _ _ => Finset.disjoint_empty_right _
      cpHeld := fun ℓ R h => by simp [LzSt.start, Tbl.nil, FMap.empty] at h
      knownL := hKl
      knownR := hK
      fitL := by rw [hsh]; exact hfit
      fitR := ?_ }
  · exact ⟨fun b hb => by simp at hb, fun b hb => by simp at hb, List.nodup_nil,
      fun b hb => by simp at hb, fun c hc => by simp [LzSt.start] at hc⟩
  · intro w hw; simp [LzSt.start] at hw
  · rw [hb]
    refine ⟨?_, ?_, ?_, ⟨emp, emp, ?_, ?_, ?_⟩⟩
    · simp only [one_smul]; rfl
    · simp only [one_smul]; rfl
    · simp only [one_smul]; rfl
    · exact SepAlg.join_emp _
    · exact BigJoin.empty
    · simp only [one_smul]; exact SepAlg.join_emp _
  · rw [hb]
    have hlk : σr.lk = σ.lk := congrArg Tbl.lk htbl
    have hth : σr.th = σ.th := congrArg Tbl.th htbl
    have he1 : ((emp : Part 𝔸 W Fml).2.2.1.dom) = ∅ := rfl
    have he2 : ((emp : Part 𝔸 W Fml).2.1.dom) = ∅ := rfl
    refine ⟨fun ℓ => ?_, fun a => ?_⟩
    · simp only [one_smul, Cfg.withTbl, LzSt.start, Tbl.nil, FMap.empty, he1,
        Finset.notMem_empty, or_false, ite_false, hlk]
    · simp only [one_smul, Cfg.withTbl, LzSt.start, Tbl.nil, FMap.empty, he2,
        Finset.notMem_empty, or_false, ite_false, hth]
  · -- the real product: the rest is empty, so it is the part of the liberal environment
    show BigJoin ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y).part
      ((SSA.SC.Pool.Env.liberal M sem E F).part o))
      (⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y).slots g
    rw [← hgp, show (⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y).slots =
      insert .rest (insert .env ∅) by simp [Cfg.slots, Tbl.nil, FMap.empty]]
    have h1 : BigJoin ((⟨Tbl.nil, FMap.empty, FMap.empty, FMap.empty, emp⟩ : Cfg 𝔸 S W Fml Y).part g)
        (insert Slot.env ∅) g :=
      BigJoin.insert (r := emp) (Finset.notMem_empty _) BigJoin.empty (join_emp g)
    exact BigJoin.insert (r := g) (by simp) h1 (join_comm (join_emp g))
  · show Fits sem σr g
    obtain ⟨z, hz⟩ := hfit
    have hlk : σr.lk = σ.lk := congrArg Tbl.lk htbl
    have hth : σr.th = σ.th := congrArg Tbl.th htbl
    have hpd : σr.pool.dom = σ.pool.dom := by
      ext t; rw [FMap.mem_dom_iff, FMap.mem_dom_iff, hR.pool t]; cases σr.pool.val t <;> simp
    have hod : σr.out.dom = σ.out.dom := by
      ext t; rw [FMap.mem_dom_iff, FMap.mem_dom_iff, hR.out t]; cases σr.out.val t <;> simp
    have hsl : σr.slots = σ.slots := by
      unfold Cfg.slots; rw [hpd, hod, hlk, hth, hR.tok]
    have hpt : ∀ i, σr.part g i = σ.part g i := by
      intro i
      cases i with
      | thr t => simp only [Cfg.part, hR.pool t]; cases σr.pool.val t <;> rfl
      | tok t => simp only [Cfg.part, Cfg.tokPart, hR.tok]
      | lock ℓ => simp only [Cfg.part, hlk]
      | ent a => simp only [Cfg.part, hth]
      | out t => simp only [Cfg.part, hR.out t]; cases σr.out.val t <;> rfl
      | rest => simp only [Cfg.part, hR.rest]
      | env => rfl
    refine ⟨z, ⟨?_, ?_, ?_, ?_⟩⟩
    · rw [hsl]; exact hz.prod.congr fun i _ => (hpt i).symm
    · rw [htbl]; exact hz.agree
    · rw [htbl]; exact hz.good
    · rw [hpd, hod]; exact hz.out
  · intro ℓ R p h; simp [LzSt.start, Tbl.nil, FMap.empty] at h

end

end SSA.Vf590ad4c.SC.Pool
