# Opt-in typed dictionary streams with linked LZ4 frames

`Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Linked.read` is an
opt-in companion to the strict typed LZ4 reader. It keeps the existing flat
UTF-8 and signed Int32 dictionary profile, full bases and record order, while
dispatching each BUFFER/LZ4_FRAME body through the linked or independent
decoder selected by the frame flags.

Dictionary and record bodies share one cumulative physical, expanded, block and
work allowance. Descriptor offsets, typed base lookup, optional index slots,
completed prefixes and exact EOS retain the existing contracts. The strict
`Values.Lz4.read` entry point remains unchanged. Indexed files, writers,
dictionary lifecycle extensions and other value types are outside this slice.

The native regression reads the original typed LZ4 producer fixture through
both readers and compares fields, bases and batches. It also checks an
aggregate zero-quota refusal. The standalone #7313 liblz4 oracle remains the
genuine cross-block-history evidence. The producer's linked flag is not
treated as proof that its matches used prior history.

## Reproduction

```sh
lake build --wfail arrow_ipc_metadata_tests \
  +Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Linked.Axioms
.lake/build/bin/arrow_ipc_metadata_tests
lake env leanchecker --fresh \
  Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Linked.Thms
/tmp/coverage-py313/bin/python -I scripts/arrow-ipc-dictionary/typed_lz4.py
python3 scripts/lz4-linked-frame-oracle/check.py
```

The PyArrow command uses the existing isolated cached environment with
PyArrow and Arrow C++ 26.0.1. It regenerates and reads the original producer
stream and the labeled literal-sentinel control.
