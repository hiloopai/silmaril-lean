"""Byte and page coordinates for a fixed-fanout HDD tree."""

from dataclasses import dataclass

TOML_MAX_INT = (1 << 63) - 1


def ceil_div(n: int, d: int) -> int:
    return (n + d - 1) // d


@dataclass(frozen=True)
class Layout:
    length: int
    page_size: int
    leaf_bytes: int
    fanout: int
    mode: str

    def __post_init__(self) -> None:
        if not 0 <= self.length <= TOML_MAX_INT:
            raise ValueError("source byte size is outside the TOML integer range")
        if not 0 < self.page_size <= TOML_MAX_INT:
            raise ValueError("page size must be positive and fit in a TOML integer")
        if not self.page_size <= self.leaf_bytes <= TOML_MAX_INT or self.leaf_bytes % self.page_size:
            raise ValueError("leaf byte span must be a positive multiple of the page size")
        if not 2 <= self.fanout <= TOML_MAX_INT:
            raise ValueError("fanout must be at least two and fit in a TOML integer")
        if self.mode not in ("auto", "tiny", "hierarchical"):
            raise ValueError("layout must be auto, tiny, or hierarchical")
        if self.mode == "tiny" and self.length > self.leaf_bytes:
            raise ValueError("tiny layout requires the source to fit in one leaf")
        if self.page_count * self.page_size > TOML_MAX_INT:
            raise ValueError("padded byte size is outside the TOML integer range")

    @property
    def page_log(self) -> int:
        return self.page_size.bit_length() - 1

    @property
    def leaf_height(self) -> int:
        return self.leaf_pages.bit_length() - 1

    @property
    def fanout_log(self) -> int:
        return self.fanout.bit_length() - 1

    @property
    def effective_fanout(self) -> int:
        return 1 << self.fanout_log

    def height(self, level: int) -> int:
        return self.leaf_height + level * self.fanout_log

    @property
    def page_count(self) -> int:
        return ceil_div(self.length, self.page_size)

    @property
    def leaf_pages(self) -> int:
        return self.leaf_bytes // self.page_size

    @property
    def chosen_mode(self) -> str:
        if self.mode == "auto":
            return "tiny" if self.page_count <= self.leaf_pages else "hierarchical"
        return self.mode

    @property
    def root_level(self) -> int:
        level, span = 1, self.leaf_pages * self.effective_fanout
        while span < self.page_count:
            span *= self.effective_fanout
            level += 1
        return level

    def child_tiles(self, tile: "Tile"):
        level = tile.level - 1
        span = self.leaf_pages * self.effective_fanout ** level
        for start in range(tile.start, tile.stop, span):
            yield Tile(level, start // span, start, min(start + span, tile.stop))

    def byte_range(self, start_page: int, stop_page: int) -> tuple[int, int]:
        return start_page * self.page_size, min(self.length, stop_page * self.page_size)


@dataclass(frozen=True)
class Tile:
    level: int
    index: int
    start: int
    stop: int

    @property
    def name(self) -> str:
        if self.level == 0:
            return f"Leaf_{self.index:08d}"
        return f"Tile_{self.level:02d}_{self.index:08d}"
