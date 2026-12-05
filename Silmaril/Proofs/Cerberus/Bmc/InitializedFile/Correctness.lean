module

public import Silmaril.Cerberus.Bmc.InitializedFile.Defs

@[expose] public section

namespace Silmaril.Proofs.Cerberus.Bmc.InitializedFile

open Silmaril.Cerberus Core Bmc Bmc.InitializedFile Bmc.CoreVariadic

variable {σ a : Type} {M : MemoryModel} {file : File M BaseType a} {fn : Sym}
  {keys : CoreDirectData.InputKeys} {observe : Observations}

theorem select_iff (source : Selection M a) : select file fn = some source ↔ Matches file fn source := by
  constructor
  · intro h
    unfold select at h
    split at h
    · split at h
      · cases Option.some.inj h
        refine ⟨by assumption, by assumption, ⟨_, _, _, by assumption⟩, ⟨_, _, _, _, _, by assumption, by assumption⟩⟩
      · contradiction
    · contradiction
  · rintro ⟨hc, hg, ⟨loc, marker, result, hf⟩, iloc, attrs, ret, name, proto, hi, hk⟩
    simp [select, Selection.parameter, hc, hg, hf, hi, hk]

theorem select_key (f : File M BaseType a) {x y : Sym} (h : x.key = y.key) : select f x = select f y := by
  have hf : f.funs.lookup x = f.funs.lookup y := congrArg (fun k => Finmap.lookup k f.funs) h
  have hi : f.funInfo.lookup x = f.funInfo.lookup y := congrArg (fun k => Finmap.lookup k f.funInfo) h
  simp only [select, hf, hi]

theorem select_none_iff : select file fn = none ↔ ∀ source, ¬ Matches file fn source := by
  constructor
  · intro h source hs
    have he := (select_iff source).mpr hs
    rw [h] at he
    contradiction
  · intro h
    cases he : select file fn with
    | none => rfl
    | some source => exact (h source ((select_iff source).mp he)).elim

theorem compile_profile_iff (out : Compiled σ file fn keys observe) : compile σ file fn keys observe = some out ↔
    InitializedCandidate.compile σ out.source.parameter (observe out.source.parameter) keys out.source.body =
      some out.profile := by
  constructor
  · intro h
    unfold compile at h
    split at h
    · contradiction
    · obtain ⟨inner, hinner, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      exact hinner
  · cases out with
    | mk source hsource profile =>
      intro hp
      change InitializedCandidate.compile σ source.parameter (observe source.parameter) keys source.body = some profile at hp
      unfold compile
      split
      · rename_i hn
        rw [hsource] at hn
        contradiction
      · rename_i other hs
        rw [hsource] at hs
        cases hs
        rw [hp]
        rfl

private theorem initialized_some_iff (source : Selection M a) :
    (InitializedCandidate.compile σ source.parameter (observe source.parameter) keys source.body).isSome = true ↔
    (generateDirect (σ := σ) keys source.body).isSome = true := by
  unfold InitializedCandidate.compile
  have h : ScalarParamInit.project source.parameter (observe source.parameter) = some ⟨source.parameter, observe source.parameter⟩ := rfl
  split
  · rename_i hn
    rw [h] at hn
    contradiction
  · unfold DirectScalarCandidate.compile
    split <;> rename_i hg <;> simp [hg]

theorem compile_accepts_iff : (compile σ file fn keys observe).isSome = true ↔
    ∃ source, Matches file fn source ∧ (generateDirect (σ := σ) keys source.body).isSome = true := by
  constructor
  · intro h
    obtain ⟨out, ho⟩ := Option.isSome_iff_exists.mp h
    have hp := (compile_profile_iff out).mp ho
    exact ⟨out.source, (select_iff out.source).mp out.checked,
      (initialized_some_iff (observe := observe) out.source).mp (by simp [hp])⟩
  · rintro ⟨source, hs, hp⟩
    obtain ⟨profile, hprof⟩ := Option.isSome_iff_exists.mp ((initialized_some_iff (observe := observe) source).mpr hp)
    let out : Compiled σ file fn keys observe := ⟨source, (select_iff source).mpr hs, profile⟩
    exact Option.isSome_iff_exists.mpr ⟨out, (compile_profile_iff out).mpr hprof⟩

theorem compile_none_iff : compile σ file fn keys observe = none ↔
    ∀ source, Matches file fn source → generateDirect (σ := σ) keys source.body = none := by
  constructor
  · intro h source hs
    cases hg : generateDirect (σ := σ) keys source.body with
    | none => rfl
    | some g =>
      have hc := (compile_accepts_iff (σ := σ) (observe := observe) (keys := keys)).mpr ⟨source, hs, by simp [hg]⟩
      simp [h] at hc
  · intro h
    cases hc : compile σ file fn keys observe with
    | none => rfl
    | some out =>
      obtain ⟨source, hs, hp⟩ := (compile_accepts_iff (σ := σ) (file := file) (fn := fn) (observe := observe) (keys := keys)).mp (by simp [hc])
      simp [h source hs] at hp

end Silmaril.Proofs.Cerberus.Bmc.InitializedFile
