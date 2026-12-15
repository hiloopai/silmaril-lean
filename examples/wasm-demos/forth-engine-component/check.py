"""Check real Component Model calls using wasmtime-py and the emitted demo files."""

import json
from math import gcd
from pathlib import Path
import sys

from wasmtime import Config, Engine, Module, Store, WasmtimeError
from wasmtime.component import Component, Linker

HERE = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).resolve().parent

# Give the test harness a safety limit in case a regression causes an infinite loop.
# This is Wasmtime fuel, separate from the engine's run(fuel) instruction budget.
config = Config()
config.consume_fuel = True
engine = Engine(config)
program = json.loads((HERE / "resident.json").read_text())
names = program["names"]


def module(name):
    return Module.from_file(engine, HERE / (name + ".wasm"))


def session(name, modules=()):
    component = Component.from_file(engine, HERE / (name + ".wasm"))
    store = Store(engine)
    store.set_fuel(50_000_000)
    linker = Linker(engine)
    with linker.root() as root:
        for i, mod in enumerate(modules):
            root.add_module(f"dict-{i}", mod)
    inst = linker.instantiate(store, component)
    assert (inst.get_func(store, "initialize") is not None) == (name == "registered")

    def call(method, *args):
        func = inst.get_func(store, method)
        result = func(store, *args)
        func.post_return(store)
        return result

    return call


def load(call, code):
    assert call("reset") == 0
    for op, imm in code:
        assert call("append", op, imm) == 0


def expect_error(action, message):
    try:
        action()
    except WasmtimeError as error:
        assert message in str(error), error
    else:
        raise AssertionError(f"expected Wasmtime error containing {message!r}")


def linked(mode, signedness):
    call = session(mode, (module(signedness), module("counter")))
    load(call, program["code"])
    assert call("push", 1071) == 0
    assert call("push", 462) == 0
    assert call("enter", program["entry"]) == 0
    assert call("run", 0) == 0 and call("pc") == program["entry"]
    assert call("run", 1) == 0 and call("pc") == names["gcd"]
    if mode == "registered":
        assert call("drive") == -8  # /mod exists but its table slot is null
        before = (call("pc"), call("depth"), call("peek", 0))
        assert call("step") == -8
        for _ in range(2):
            assert call("initialize") == 0
        assert (call("pc"), call("depth"), call("peek", 0)) == before
    assert call("drive") == 1
    assert call("depth") == 1 and call("peek", 0) == 21

    # Re-enter the same resident definition with previous results still on the stack.
    for x, y in [(37, 0), (233, 144), (2147483647, 31)]:
        assert call("push", x) == 0
        assert call("push", y) == 0
        assert call("enter", names["gcd"]) == 0
        assert call("drive") == 1 and call("peek", 0) == gcd(x, y)
    assert call("depth") == 4 and call("peek", 3) == 21
    assert call("enter", names["highest"]) == 0 and call("drive") == 1
    assert call("peek", 0) == (0x7FFFFFFF if signedness == "signed" else 0xFFFFFFFF)

    if mode == "linked":
        # The guest call stack and saved operands grow in the engine memory.
        n = 8192
        assert call("push", n) == 0
        assert call("enter", names["sum-to"]) == 0
        assert call("drive") == 1 and call("peek", 0) == n * (n + 1) // 2
        print("8192 recursive Forth calls returned the arithmetic sum")

    if mode == "registered":
        # One page. "fill" reaches the allocation limit; "tick" would need another
        # cell. Its failed reservation must occur before the provider global changes.
        assert call("enter", names["fill"]) == 0 and call("drive") == -7
        assert call("depth") == 4095
        assert call("enter", names["tick"]) == 0 and call("step") == -7
        assert call("pc") == names["tick"] and call("depth") == 4095

    # reset clears the guest, while provider globals and registered words remain.
    for n in [1, 2]:
        load(call, program["code"])
        assert call("depth") == 0 and call("peek", 0) == -1
        assert call("enter", names["tick"]) == 0
        assert call("drive") == 1 and call("peek", 0) == n

    assert call("enter", names["check-flag"]) == 0
    assert call("drive") == 1 and call("depth") == 0
    assert call("enter", names["check-flag"]) == 0
    assert call("drive") == -3  # recoverable underflow
    assert call("push", 0) == 0
    expect_error(lambda: call("drive"), "unreachable")
    expect_error(lambda: call("reset"), "cannot enter component instance")
    print(f"{mode}, {signedness}: gcd(1071, 462) = 21, persistent dictionary, trap lock")


def growth():
    # Slot zero starts after a 16-byte header. Crossing 4095 cells needs a second page.
    call = session("growing")
    for i in range(8192):
        assert call("append", 1, i) == 0  # literal
    assert call("append", 0, 0) == 0  # halt
    assert call("enter", 0) == 0
    assert call("run", 4095) == 0 and call("pc") == 4095
    assert call("drive") == 1 and call("depth") == 8192
    assert [call("peek", i) for i in (0, 4095, 8191, 8192)] == [8191, 4096, 0, -1]

    # An unbounded Forth loop, with Core memory limited to one page.
    call = session("capped")
    load(call, [(1, 42), (11, 0)])  # begin 42 again
    assert call("enter", 0) == 0 and call("drive") == -7
    assert call("push", 9) == -7
    assert call("pc") == 0 and call("depth") == 4095 and call("peek", 0) == 42
    assert call("reset") == 0 and call("push", 9) == 0

    # Configured logical bounds fail independently of the page ceiling.
    call = session("bounded")
    load(call, [(1, 42), (11, 0)])
    assert call("append", 0, 0) == -6 and call("enter", 2) == -1
    assert call("drive") == -4 and call("depth") == 2 and call("pc") == 0
    load(call, [(13, 0)])  # call itself
    assert call("drive") == -5 and call("pc") == 0
    print("8192 resident literals, allocation failure and logical limits passed")


def faults():
    call = session("bounded")
    load(call, [(0xFFFFFFFF, 0)])
    assert call("step") == -2 and call("pc") == 0
    for rhs, expected in [(0, -9), (0xFFFFFFFF, -10)]:
        load(call, [(16, 0)])  # signed division
        assert call("push", 0x80000000) == 0
        assert call("push", rhs) == 0
        assert call("step") == expected
        assert call("pc") == 0 and call("depth") == 2
        assert call("peek", 0) == rhs and call("peek", 1) == 0x80000000
    assert call("reset") == 0


def main():
    if not __debug__:
        raise RuntimeError("run these checks without python -O")
    growth()
    faults()
    linked("linked", "signed")
    linked("registered", "signed")
    linked("registered", "unsigned")
    bad = Module(engine, '(module (func (export "next!") (param i32)))')
    for providers in [(), (module("signed"),), (module("signed"), bad)]:
        expect_error(lambda: session("linked", providers), "dict-")
    print("Missing and mistyped dictionary modules rejected")


if __name__ == "__main__":
    main()
