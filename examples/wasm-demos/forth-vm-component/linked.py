"""Call one Forth component with different Core modules using wasmtime-py."""

import argparse
from pathlib import Path
import sys

from wasmtime import Engine, Module, Store, WasmtimeError
from wasmtime.component import Component, Linker

HERE = Path(__file__).resolve().parent
engine = Engine()
component = Component.from_file(engine, HERE / "linked.wasm")


def evaluator(module):
    linker = Linker(engine)
    if module is not None:
        with linker.root() as root:
            root.add_module("dict", module)
    store = Store(engine)
    instance = linker.instantiate(store, component)
    evaluate = instance.get_func(store, "eval")

    def call(program, cell):
        value = evaluate(store, program, cell)
        evaluate.post_return(store)
        return value

    return call


def provider(name):
    return Module.from_file(engine, HERE.parent / "forth-linked" / (name + ".wasm"))


def check():
    inc = evaluator(provider("inc"))
    double = evaluator(provider("double"))
    assert inc(0x77, 10) == 12
    assert double(0x77, 10) == 40
    assert inc(0x471, 7) == 15     # dup word +
    assert double(0x471, 7) == 21
    assert inc(7, 0xFFFFFFFF) == 0
    assert double(0x711, 1) == -3
    assert inc(0x71, 1) == -4

    counter = evaluator(provider("counter"))
    assert counter(0x72, 0) == -2  # drop word, no provider call
    assert counter(0x77, 10) == 13  # +1 then +2
    assert counter(7, 10) == 13     # +3 on the same instance
    assert evaluator(provider("counter"))(7, 10) == 11
    try:
        counter(7, 0)
    except WasmtimeError as error:
        assert "unreachable" in str(error)
    else:
        raise AssertionError("provider trap did not propagate")

    for bad in (None, Module(engine, "(module)"),
                Module(engine, '(module (func (export "word") (param i32)))')):
        try:
            evaluator(bad)
        except WasmtimeError as error:
            assert "dict" in str(error)
        else:
            raise AssertionError("missing or incompatible dictionary was accepted")
    print("Linked Forth component checks passed.")


def u32(text):
    value = int(text, 0)
    if not 0 <= value < 2**32:
        raise argparse.ArgumentTypeError("expected an unsigned 32-bit integer")
    return value


if __name__ == "__main__":
    if len(sys.argv) == 1:
        check()
    else:
        parser = argparse.ArgumentParser(description=__doc__)
        parser.add_argument("dictionary", type=Path)
        parser.add_argument("program", type=u32)
        parser.add_argument("cell", type=u32)
        args = parser.parse_args()
        call = evaluator(Module.from_file(engine, args.dictionary))
        print(call(args.program, args.cell))
