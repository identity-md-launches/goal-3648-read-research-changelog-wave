"""Transcribe the pinned q20 terminal length rows to Lean."""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / "certificates/fors-exclusion/data/q20.json"
TARGET = Path(__file__).with_name("LengthData.lean")


def render(terminals):
    lines = [
        "import FloorStudy.ForsExclusion20.Bounds",
        "",
        "namespace FloorStudy.ForsExclusion20",
        "",
        "structure LengthRow where",
        "  length : ℕ",
        "  deficit : ℕ",
        "  radix : ℕ",
        "  signing : Bool",
        "",
        "/-- Length records in the terminal order of the pinned q20 certificate. -/",
        "def lengthRows (i : Fin 25) : List LengthRow :=",
        "  match i.val with",
    ]
    for index, terminal in enumerate(terminals):
        rows = []
        for length, deficit, radix, reason, prefix in terminal["lengths"]:
            if prefix or reason not in {"signing", "composition"} or deficit < 0:
                raise ValueError(f"Unsupported length record for terminal {index}")
            signing = str(reason == "signing").lower()
            rows.append(f"⟨{length}, {deficit}, {radix}, {signing}⟩")
        lines.append(f"  | {index} =>")
        lines.append("      [" + ",\n       ".join(rows) + "]")
    lines.extend(["  | _ => []", "", "end FloorStudy.ForsExclusion20", ""])
    return "\n".join(lines)


if __name__ == "__main__":
    TARGET.write_text(render(json.loads(DATA.read_text())["terminals"]))
