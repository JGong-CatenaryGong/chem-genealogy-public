# ChemLean Public

**Machine-auditable chemical theory formalization and credits**

- Gitee: https://gitee.com/catenarygong/chem-genealogy-public
- GitHub: https://github.com/JGong-CatenaryGong/chem-genealogy-public
- [中文说明](README.md)

## What this repository contains

This is the public evidence layer of the ChemLean platform. A theory is published only when all of the following are true:

1. Its Lean artifacts pass compilation, forbidden-construct scanning, and axiom auditing.
2. Submission moderation is approved.
3. Human review is approved.
4. The theory is marked public.

The repository contains:

- Bilingual theory cards and statements;
- Complete Lean 4 formalization sources;
- Submission manifests and reports;
- Public or anonymous solver records;
- Self-reported primary model and agent-tool metadata;
- Automatically generated, reproducible credit records.

The platform handles task allocation, identity, permissions, private data, sandboxed execution, and review. Git provides public auditing, independent reproduction, and community collaboration.

## Scope and limitations

Formal conclusions apply only to the models, definitions, candidate spaces, and axioms declared in this repository. They are **not final proofs about real chemical systems**.

- `certified` means a Lean-kernel-accepted proof exists within the declared scope.
- `refuted` means a precise counterexample satisfies the stated premises.
- `notEstablished` means the current method did not establish a relation; it does not mean unrelated.
- Human review and machine checks are recorded separately.

## Repository layout

```text
theories/
  TH-XXXXXX/
    vN/
      card.json
      manifest.json
      Theory.lean
      submissions/
        sub_XXXXXXXX/
          Theory.lean
          Definitions.lean
          Statements.lean
          Proofs.lean
          Proofs/
          submission-manifest.json
          solver.json
          report.json

relations/
  TH-XXXXXX--TH-YYYYYY/
    submissions/
      sub_XXXXXXXX/
        Theory.lean
        Proofs/
        submission-manifest.json
        solver.json
        report.json

archive/
  theories/
    TH-XXXXXX/            Pre-2026-12-01 formalization snapshot
      vN/
        ...

CREDITS.md          Human-readable credit record
CREDITS.json        Canonical machine-readable credit record
CREDITS.sha256      SHA-256 digest of CREDITS.json
scripts/
  generate_credits.py
```

`theories/` contains only formalizations produced under the current versioning and review regime. `archive/theories/` preserves the complete snapshot from before the 2026-12-01 formalization-discipline reset. Archived content is not deleted or rewritten, and remains represented in `CREDITS` with `Archived: yes`.

A relation is about a pair of theories: relation packages live under `relations/<left>--<right>/submissions/`, not inside either theory's directory, and they are credited in their own section of `CREDITS`.

## Solver and model records

Every accepted submission includes `solver.json`:

- `visibility=public`: records the contributor's ChemLean display name, username, affiliation, and ORCID iD when the ORCID profile is public.
- `visibility=anonymous`: records only `anonymous` and does not include a platform user ID. This state may only exist in historical records; new tasks default to the registered public identity.

Contributors do not need a GitHub or Gitee account. A nickname may be used at registration, and affiliation may be left blank.

Model and harness metadata in `submission-manifest.json` is self-reported by the contributor. It is not independent verification of model identity. Model and harness metadata is always public; anonymity only controls solver identity.

## Credit trust model

`CREDITS.md` and `CREDITS.json` are generated automatically rather than maintained by hand:

```bash
python3 scripts/generate_credits.py
sha256sum -c CREDITS.sha256
```

The generator:

- Reads credits from committed `solver.json` and `submission-manifest.json` files;
- Records the Git commit associated with each submission;
- Recomputes SHA-256 digests for Lean files and compares them with the manifest;
- Produces canonical JSON and a human-readable table;
- Produces `CREDITS.sha256`.

This provides reproducibility and tamper detection. Git history anchors each publication snapshot. Public identity represents the ChemLean account chosen by the contributor; it is not independent real-world identity verification. A public ORCID iD linked through OAuth provides an additional academic identity check.

## Local verification

Requirements: Python 3.10+, Git, Lean 4.17.0, and the corresponding mathlib revision.

```bash
python3 scripts/generate_credits.py
sha256sum -c CREDITS.sha256
```

For an individual submission, follow the `self_check` commands in `submission-manifest.json`.

## License

- Software and verification scripts: Apache License 2.0, see `LICENSE-CODE`.
- Theory cards, public graphs, and other content: CC BY 4.0, see `LICENSE-CONTENT`.
- Third-party materials retain their original licenses.

## Security

Do not submit private research, credentials, agent tokens, or unpublished data in issues or pull requests.
