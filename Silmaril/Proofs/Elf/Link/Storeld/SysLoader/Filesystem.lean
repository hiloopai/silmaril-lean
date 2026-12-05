module

public import Silmaril.Elf.Link.Storeld.SysLoader.Defs

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 1024

namespace Silmaril.Proofs.Elf.Link.Storeld.SysLoader

open Silmaril.Elf.Link.Storeld.SysLoader
open Silmaril.Process.LPS

private def Keeps {α : Type} (fs : Fs.FileSystem) (spec : Sys α) : Prop :=
  ∀ (i : SyscallInput) (m : Model) (x : α) (next : Model) (events : List Event),
    m.fsys.image = fs → spec i m (.ok x next events) → next.fsys.image = fs

private theorem keeps_bind {α β : Type} {fs : Fs.FileSystem} {spec : Sys α} {k : α → Sys β}
    (first : Keeps fs spec) (rest : ∀ a, Keeps fs (k a)) : Keeps fs (spec >>= k) := by
  intro i m x next events hfs h
  obtain ⟨a, mid, ev₁, ev₂, h₁, h₂, _⟩ := h
  exact rest a i mid x next ev₂ (first i m a mid ev₁ hfs h₁) h₂

private theorem keeps_bind_explicit {α β : Type} {fs : Fs.FileSystem} {spec : Sys α}
    {k : α → Sys β} (first : Keeps fs spec) (rest : ∀ a, Keeps fs (k a)) :
    Keeps fs (Sys.bind spec k) := keeps_bind first rest

private theorem keeps_model_bind {β : Type} {fs : Fs.FileSystem} {k : Model → Sys β}
    (rest : ∀ m, m.fsys.image = fs → Keeps fs (k m)) : Keeps fs (Sys.getModel >>= k) := by
  intro i m x next events hfs h
  obtain ⟨a, mid, ev₁, ev₂, h₁, h₂, _⟩ := h
  cases h₁
  exact rest m hfs i m x next ev₂ hfs h₂

private theorem keeps_alt {α : Type} {fs : Fs.FileSystem} {a b : Sys α}
    (ha : Keeps fs a) (hb : Keeps fs b) : Keeps fs (Sys.alt a b) := by
  intro i m x next events hfs h
  exact h.elim (ha i m x next events hfs) (hb i m x next events hfs)

private theorem keeps_modify {fs : Fs.FileSystem} (f : Model → Model)
    (kept : ∀ m, m.fsys.image = fs → (f m).fsys.image = fs) : Keeps fs (Sys.modify f) := by
  intro i m x next events hfs h
  cases h
  exact kept m hfs

private theorem keeps_pure {α : Type} {fs : Fs.FileSystem} (x : α) : Keeps fs (Sys.pure x) := by
  intro i m a next events hfs h
  cases h
  exact hfs

private theorem keeps_primitive {α : Type} {fs : Fs.FileSystem} (P : α → Prop) :
    Keeps fs (Sys.choose P) := by
  rintro i m x next events hfs ⟨_, _, h⟩
  cases h
  exact hfs

private theorem keeps_input (fs : Fs.FileSystem) : Keeps fs Sys.input := by
  intro i m n next events hfs h
  cases h
  exact hfs

private theorem keeps_getVmmaps (fs : Fs.FileSystem) : Keeps fs Sys.getVmmaps := by
  intro i m n next events hfs h
  cases h
  exact hfs

private theorem keeps_unmodeled {α : Type} (fs : Fs.FileSystem) : Keeps fs (Sys.unmodeled : Sys α) := by
  intro i m x next events _ h
  cases h

private theorem keeps_ite {α : Type} {fs : Fs.FileSystem} {p : Prop} [Decidable p] {a b : Sys α}
    (ha : Keeps fs a) (hb : Keeps fs b) : Keeps fs (if p then a else b) := by
  split
  · exact ha
  · exact hb

local macro "solve_keeps" : tactic => `(tactic|
  repeat' first
    | with_reducible exact keeps_pure _
    | with_reducible exact keeps_primitive _
    | with_reducible exact keeps_input _
    | with_reducible exact keeps_getVmmaps _
    | with_reducible exact keeps_unmodeled _
    | (with_reducible apply keeps_modify); intro m hfs; try assumption
    | with_reducible apply keeps_alt
    | with_reducible refine keeps_model_bind (fun m hfs => ?_)
    | with_reducible refine keeps_bind ?_ (fun _ => ?_)
    | with_reducible refine keeps_bind_explicit ?_ (fun _ => ?_)
    | with_reducible apply keeps_ite
    | split)

private theorem keeps_mmap {fs : Fs.FileSystem} (a n p f d o : Word) : Keeps fs (mmapSpec a n p f d o) := by
  unfold mmapSpec mmapFixedBounds mmapRefused mmapDestroyedRefusal errnoFrom errRet retOnly
  solve_keeps
  all_goals
    simp only [withMmapReplacement, withMmapBacking]
    split <;> assumption

private theorem keeps_loaderMap {fs : Fs.FileSystem} (m : Model) (hfs : m.fsys.image = fs) (a n p : Word) (f : Bool) (bs : List Byte) :
    Keeps fs (loaderMap m a n p f bs) := by
  cases f <;> unfold loaderMap mmapRefused errnoFrom errRet retOnly <;> dsimp only <;> solve_keeps

private theorem keeps_mmapExtension {fs : Fs.FileSystem} (a n p f d o : Word) :
    Keeps fs (mmapLoaderExtension a n p f d o) := by
  unfold mmapLoaderExtension errRet retOnly
  dsimp only
  solve_keeps
  all_goals exact keeps_loaderMap _ (by assumption) _ _ _ _ _

private theorem keeps_openStoreBody {fs : Fs.FileSystem} (p : Fs.Path) (m : Model) : Keeps fs (openatStoreBody p m) := by
  unfold openatStoreBody openResultSpec errnoFrom lowestFd errRet retOnly
  solve_keeps

private theorem keeps_openat {fs : Fs.FileSystem} (p f : Word) (flags : openResidue f = 0) :
    Keeps fs (openatSpec AT_FDCWD32 p f) := by
  have mode : modeledOpenFlags f = true := by simp [modeledOpenFlags, flags]
  have noCreate : flagSet 0 O_CREAT = false := by decide
  unfold openatSpec openatCoreSpec openatBodySpec openatResolvedSpec openatSepSpec
    openatTmpSpec openatLocaltimeSpec openatDevnullSpec openatUrandomSpec
    openatReadSpec openDevnull openUrandom recordCopyins
    openResultSpec errnoFrom lowestFd errRet retOnly
  simp only [flags, mode, noCreate, Bool.not_true, Bool.false_eq_true, ite_false,
    beq_self_eq_true, ite_true]
  solve_keeps

private theorem keeps_mprotect {fs : Fs.FileSystem} (a n p : Word) : Keeps fs (mprotectSpec a n p) := by
  unfold mprotectSpec errnoFrom errRet retOnly
  solve_keeps

private theorem keeps_mprotectExtension {fs : Fs.FileSystem} (m : Model) (hfs : m.fsys.image = fs) (a n p : Word) :
    Keeps fs (mprotectLoaderExtension m a n p) := by
  unfold mprotectLoaderExtension errRet retOnly
  dsimp only
  solve_keeps
  unfold loaderProtectNext
  split <;> exact hfs

private theorem keeps_fstat {fs : Fs.FileSystem} (fd buf : Word) : Keeps fs (fstatSpecX86 fd buf) := by
  unfold fstatSpecX86 fstatSpecAt fstatFileSpecAt fstatDevnullSpecAt fstatUrandomSpecAt
    fstatChrdevSpecAt errRet retOnly
  solve_keeps

private theorem keeps_seek {fs : Fs.FileSystem} (fd off whence : Word) : Keeps fs (lseekSpec fd off whence) := by
  unfold lseekSpec lseekFile errRet retOnly
  solve_keeps

private theorem keeps_munmap {fs : Fs.FileSystem} (a n : Word) : Keeps fs (munmapSpecX86 a n) := by
  unfold munmapSpecX86 munmapSpecWith errRet retOnly
  solve_keeps

private theorem keeps_close {fs : Fs.FileSystem} (fd : Word) : Keeps fs (closeSpec fd) := by
  unfold closeSpec errRet retOnly
  solve_keeps

private theorem call_keeps (fs : Fs.FileSystem) (call : Call) : Keeps fs call.spec := by
  cases call with
  | openat p cloexec =>
    intro i m x next events hfs h
    simp only [Call.spec, openatStoreSpec] at h
    split at h
    · have flags : openResidue (if cloexec then zw O_CLOEXEC else 0) = 0 := by
        cases cloexec <;> decide
      exact keeps_openat p _ flags i m x next events hfs h
    · exact (keeps_bind (keeps_openStoreBody _ m) (fun _ => keeps_pure _)) i m x next events hfs h
  | fstat fd buf => exact keeps_fstat fd buf
  | seekEnd fd => exact keeps_seek fd 0 (zw SEEK_END)
  | mmap a n p f d o =>
    exact keeps_ite (keeps_mmap a n p f d o) (keeps_mmapExtension a n p f d o)
  | munmap a n => exact keeps_munmap a n
  | close fd => exact keeps_close fd
  | mprotect a n p =>
    intro i m x next events hfs h
    simp only [Call.spec, mprotectLoaderSpec] at h
    split at h
    · exact keeps_mprotect a n p i m x next events hfs h
    · exact keeps_mprotectExtension m hfs a n p i m x next events hfs h

theorem run_filesystem {digest : DigestFn} {ops : List Op} {es : List SyscallEffect}
    {s out : State} (run : Run digest ops es s out) : out.model.fsys.image = s.model.fsys.image := by
  induction run with
  | nil => rfl
  | cons step _ ih =>
    cases step with
    | syscall h _ _ => exact ih.trans (call_keeps _ _ _ _ _ _ _ rfl h)
    | path | statSize | probe | store | relocate => exact ih

end Silmaril.Proofs.Elf.Link.Storeld.SysLoader
