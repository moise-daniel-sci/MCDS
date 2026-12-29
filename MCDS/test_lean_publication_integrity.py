import os
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[1]


def lean_sources():
    for directory, children, files in os.walk(ROOT):
        children[:] = [
            child for child in children
            if child not in {".git", ".lake", "vendor", "__pycache__", ".pytest_cache"}
        ]
        for filename in files:
            if filename.endswith(".lean"):
                yield Path(directory) / filename


def test_all_lean_sources_have_no_admissions_or_custom_axiom_declarations():
    sources = list(lean_sources())
    assert sources
    assert ROOT / "MCDS_Complet.lean" in sources
    for path in sources:
        data = path.read_bytes()
        assert not data.startswith(b"\xef\xbb\xbf"), path
        text = data.decode("utf-8")
        assert "sorry" not in text, path
        assert not re.search(r"\baxiom\s", text), path


def test_publication_audit_imports_cover_every_lean_module():
    sources = set(lean_sources()) - {ROOT / "lakefile.lean"}
    visited = set()
    pending = [ROOT / "PublicationAudit.lean"]
    while pending:
        path = pending.pop()
        if path in visited:
            continue
        visited.add(path)
        for module in re.findall(
            r"^import\s+([\w.]+)\s*$", path.read_text(encoding="utf-8"), re.MULTILINE
        ):
            imported = ROOT.joinpath(*module.split(".")).with_suffix(".lean")
            if imported in sources:
                pending.append(imported)
    assert visited == sources, sorted(sources - visited)
