#!/usr/bin/env python3
from __future__ import annotations

import hashlib
import json
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path


SCHEMA_VERSION = "chem-credits-v2"


def git(root: Path, *args: str) -> str:
    process = subprocess.run(
        ["git", *args],
        cwd=root,
        capture_output=True,
        text=True,
        timeout=30,
    )
    return process.stdout.strip() if process.returncode == 0 else ""


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def solver_label(solver: dict) -> str:
    if solver.get("visibility") != "public":
        return "anonymous"
    name = solver.get("display_name") or "anonymous"
    username = solver.get("username")
    affiliation = solver.get("affiliation")
    parts = [name]
    if username:
        parts.append(f"@{username}")
    if affiliation:
        parts.append(affiliation)
    if solver.get("orcid_id"):
        parts.append(f"ORCID {solver['orcid_id']}")
    if solver.get("github_login"):
        parts.append(f"GitHub @{solver['github_login']}")
    return " · ".join(parts)


def model_label(disclosure: dict) -> str:
    return str(disclosure.get("model_id") or "unknown")


def harness_label(disclosure: dict) -> str:
    harness = disclosure.get("harness") or "unknown"
    version = disclosure.get("harness_version") or "unknown"
    return f"{harness} {version}"


def submission_entry(root: Path, submission_dir: Path) -> dict | None:
    manifest_path = submission_dir / "submission-manifest.json"
    solver_path = submission_dir / "solver.json"
    if not manifest_path.is_file():
        return None
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    solver = json.loads(solver_path.read_text(encoding="utf-8")) if solver_path.is_file() else {
        "visibility": "anonymous",
        "display_name": "anonymous",
        "username": None,
        "affiliation": None,
    }
    expected_hashes = manifest.get("artifact_sha256", {})
    verified = bool(expected_hashes)
    for relative, expected in expected_hashes.items():
        artifact = submission_dir / relative
        if not artifact.is_file() or sha256(artifact) != expected:
            verified = False
    relative_path = submission_dir.relative_to(root).as_posix()
    return {
        "submission_id": submission_dir.name,
        "path": relative_path,
        "git_commit": git(root, "log", "-1", "--format=%H", "--", relative_path),
        "solver": solver,
        "model": manifest.get("agent_disclosure", {}),
        "statement_hash": manifest.get("statement_hash"),
        "primary_declaration": manifest.get("primary_declaration"),
        "mathlib_revision": manifest.get("mathlib_revision"),
        "artifact_sha256": expected_hashes,
        "artifacts_verified": verified,
    }


def build(root: Path) -> dict:
    source_commit = git(root, "log", "-1", "--format=%H", "--", "theories", "archive/theories", "relations")
    source_date = git(root, "log", "-1", "--format=%cI", "--", "theories", "archive/theories", "relations")
    theories = []
    submission_count = 0
    groups = (
        (root / "theories", False),
        (root / "archive" / "theories", True),
    )
    for group_root, archived in groups:
        if not group_root.is_dir():
            continue
        for theory_dir in sorted(group_root.glob("TH-*")):
            versions = sorted(theory_dir.glob("v*"), key=lambda path: int(path.name[1:]))
            for version_dir in versions:
                card_path = version_dir / "card.json"
                if not card_path.is_file():
                    continue
                card = json.loads(card_path.read_text(encoding="utf-8"))
                submissions = []
                for submission_dir in sorted((version_dir / "submissions").glob("sub_*")):
                    entry = submission_entry(root, submission_dir)
                    if entry is None:
                        continue
                    submissions.append(entry)
                    submission_count += 1
                theories.append({
                    "theory_no": theory_dir.name,
                    "version": int(version_dir.name[1:]),
                    "path": version_dir.relative_to(root).as_posix(),
                    "archived": archived,
                    "name": card.get("name"),
                    "name_zh": card.get("name_zh"),
                    "credit": card.get("credit", {}),
                    "submissions": submissions,
                })
    # 关系的主语是一对理论：关系包放在 relations/<左端>--<右端>/submissions/，不记在任何一条理论名下。
    relations = []
    for pair_dir in sorted((root / "relations").glob("*--*")):
        left_no, right_no = pair_dir.name.split("--", 1)
        for submission_dir in sorted((pair_dir / "submissions").glob("sub_*")):
            entry = submission_entry(root, submission_dir)
            if entry is None:
                continue
            entry.update({"left_theory_no": left_no, "right_theory_no": right_no})
            relations.append(entry)
    return {
        "schema_version": SCHEMA_VERSION,
        "generated_at": source_date or datetime.now(timezone.utc).isoformat(),
        "source_commit": source_commit,
        "theory_count": len(theories),
        "submission_count": submission_count,
        "relation_count": len(relations),
        "theories": theories,
        "relations": relations,
    }


def markdown(data: dict) -> str:
    lines = [
        "# ChemLean Credits",
        "",
        "This file is generated automatically from committed theory cards, `solver.json`, and `submission-manifest.json` files.",
        "",
        f"- Schema: `{data['schema_version']}`",
        f"- Source commit: `{data['source_commit'] or 'unknown'}`",
        f"- Generated from commit date: `{data['generated_at']}`",
        f"- Theories: {data['theory_count']}",
        f"- Accepted submissions: {data['submission_count']}",
        f"- Accepted relation packages: {data.get('relation_count', len(data.get('relations', [])))}",
        "",
        "## Trust and verification",
        "",
        "- `CREDITS.json` is the canonical machine-readable record.",
        "- `CREDITS.sha256` contains the SHA-256 digest of `CREDITS.json`.",
        "- Each submission records its Git commit, statement hash, model/tool disclosure, and artifact hashes.",
        "- `artifacts_verified=true` means every submitted Lean file matches the SHA-256 values in its committed manifest.",
        "- Public identity is the ChemLean account identity chosen by the contributor; it is not independent real-world identity verification.",
        "- Anonymous contributors are not linked to a platform user ID in this repository.",
        "",
        "## Theory credits",
        "",
    ]
    for theory in data["theories"]:
        title = theory["name_zh"] or theory["name"] or theory["theory_no"]
        lines.extend([
            f"### {theory['theory_no']} · {title}",
            "",
            f"- Version: {theory['version']}",
        ])
        if theory.get("archived"):
            lines.append("- Archived: yes")
        credit = theory.get("credit") or {}
        if credit:
            lines.append(f"- Theory card credit: {json.dumps(credit, ensure_ascii=False, sort_keys=True)}")
        if not theory["submissions"]:
            lines.extend(["", "No accepted Lean submission is recorded in this repository.", ""])
            continue
        lines.extend([
            "",
            "| Submission | Solver | Model | Harness | Artifacts |",
            "|---|---|---|---|---|",
        ])
        for submission in theory["submissions"]:
            solver = solver_label(submission["solver"]).replace("|", "\\|")
            model = model_label(submission["model"]).replace("|", "\\|")
            harness = harness_label(submission["model"]).replace("|", "\\|")
            verified = "verified" if submission["artifacts_verified"] else "mismatch"
            lines.append(
                f"| `{submission['submission_id']}` | {solver} | `{model}` | `{harness}` | {verified} |"
            )
        lines.append("")
    lines.extend(["## Relation credits", ""])
    relations = data.get("relations") or []
    if not relations:
        lines.extend(["No accepted relation package is recorded in this repository.", ""])
    else:
        lines.extend([
            "| Relation | Pair | Solver | Model | Harness | Artifacts |",
            "|---|---|---|---|---|---|",
        ])
        for relation in relations:
            solver = solver_label(relation["solver"]).replace("|", "\\|")
            model = model_label(relation["model"]).replace("|", "\\|")
            harness = harness_label(relation["model"]).replace("|", "\\|")
            verified = "verified" if relation["artifacts_verified"] else "mismatch"
            pair = f"`{relation['left_theory_no']}` ↔ `{relation['right_theory_no']}`"
            lines.append(
                f"| `{relation['submission_id']}` | {pair} | {solver} | `{model}` | `{harness}` | {verified} |"
            )
        lines.append("")
    return "\n".join(lines).rstrip() + "\n"


def main() -> None:
    root = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else Path.cwd()
    data = build(root)
    canonical = json.dumps(data, ensure_ascii=False, sort_keys=True, indent=2) + "\n"
    digest = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
    (root / "CREDITS.json").write_text(canonical, encoding="utf-8")
    (root / "CREDITS.md").write_text(markdown(data), encoding="utf-8")
    (root / "CREDITS.sha256").write_text(f"{digest}  CREDITS.json\n", encoding="utf-8")
    print(json.dumps({
        "theories": data["theory_count"],
        "submissions": data["submission_count"],
        "relations": data["relation_count"],
        "credits_sha256": digest,
    }, ensure_ascii=False))


if __name__ == "__main__":
    main()
