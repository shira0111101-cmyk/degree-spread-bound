"""Compare the Lean sources with the recorded verification run."""

from hashlib import sha256
from pathlib import Path
import re
import sys


ROOT = Path(__file__).resolve().parents[1]


def main() -> int:
    record = (ROOT / "verification.txt").read_text(encoding="utf-8")
    pairs = re.findall(r"^([A-F0-9]{64})  ([^\n]+\.lean)$", record, re.MULTILINE)
    expected = {name: digest for digest, name in pairs}
    if len(pairs) != 20 or len(expected) != 20:
        sys.exit("Expected 20 distinct source records in verification.txt")
    files = [*ROOT.glob("*.lean"), *(ROOT / "D5").rglob("*.lean")]
    actual = {p.relative_to(ROOT).as_posix(): sha256(p.read_bytes()).hexdigest().upper()
              for p in files}
    errors = []
    for name in sorted(expected.keys() | actual.keys()):
        if name not in expected:
            errors.append(f"Unrecorded source: {name}")
        elif name not in actual:
            errors.append(f"Missing source: {name}")
        elif expected[name] != actual[name]:
            errors.append(f"Changed source: {name}")
    if errors:
        sys.exit("\n".join(errors))
    print(f"All {len(expected)} Lean source hashes match verification.txt.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
