"""Parser and policy interchange. Coordinates are scoped by the capture digest."""

import hashlib
import json
from dataclasses import dataclass, field
from typing import Callable


def digest(data):
    return hashlib.sha256(data).hexdigest()


def compact(value):
    return json.dumps(value, ensure_ascii=False, separators=(",", ":")).encode()


def write_json(path, value):
    data = compact(value) + b"\n"
    path.write_bytes(data)
    return data


def identity(value):
    return "sha256:" + digest(compact(value))


@dataclass
class Function:
    id: str
    symbol: str
    linkage: str
    link_name: str
    location: dict | None
    definition: bool
    observed: dict = field(default_factory=dict)


@dataclass
class Call:
    caller: str
    id: str
    location: dict
    designator: str
    reference: str | None
    target: str | None


@dataclass
class Inventory:
    functions: dict[str, Function]
    calls: list[Call]
    parser: str
    diagnostics: list[dict]


Parser = Callable[[bytes, dict], Inventory]
FunctionFilter = Callable[[Function], bool]
CallPolicy = Callable[[Call, str], tuple[str, str]]
EffectSummary = Callable[[Function, list[Call], Inventory], dict]
