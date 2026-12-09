module

public import Silmaril.Languages.Starlark.Lists.Fnv32.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Lists.GoDictionary.TextHash

/-- The deterministic byte-to-word observation of one Go process with one
maphash seed. A Go Seed is opaque and has no portable representation. -/
structure Seed where
  maphash : ByteArray → UInt64

def fnv1a (bytes : ByteArray) : UInt32 :=
  Fnv32.word bytes

def foldWord (word : UInt64) : UInt32 :=
  (word >>> 32).toUInt32 ^^^ word.toUInt32

/-- Pinned Go dispatches on byte length. Only the long path observes the seed. -/
def hashBytes (seed : Seed) (bytes : ByteArray) : UInt32 :=
  if bytes.size < 12 then fnv1a bytes else foldWord (seed.maphash bytes)

def hashText (seed : Seed) (text : String) : UInt32 :=
  hashBytes seed text.toUTF8

end Silmaril.Languages.Starlark.Lists.GoDictionary.TextHash
