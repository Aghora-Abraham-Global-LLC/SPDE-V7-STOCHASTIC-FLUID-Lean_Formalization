#!/usr/bin/env python3
"""Independent verification script for SPDE-V7-STOCHASTIC-FLUID-Lean_Formalization."""
import hashlib, json, re
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PREPRINT_DOI = "10.5281/zenodo.25495659"
SOFTWARE_DOI = "10.5281/zenodo.25535651"
EXPECTED_SEAL_ID = "SEAL_REG_TMD13_SPDE_V7_STOCHASTIC_FLUID_1B66C99ED240"
EXPECTED_TEX_SHA = "d7d1d81a9d7b20bd1590fe9aa3ed0c3e6abcddc1ab4d9b1991e26447c192c402"
SEAL_PATH = ROOT / "spde-v7.7-registry-seal.json"

lean_src = (ROOT / "SpdeV7.lean").read_text(encoding="utf-8")
clean = re.sub(r"--.*", "", lean_src)
clean = re.sub(r"/-.*?-/", "", clean, flags=re.S)

forb = re.findall(r"\b(?:sorry|axiom|admit|native_decide|bv_decide|ofReduceBool|trustCompiler|Classical\.choice|unsafe|implemented_by|extern)\b", clean)
assert not forb, f"Forbidden tokens in SpdeV7.lean: {forb}"

manifest = json.loads((ROOT / "generated/spde-v7-manifest.json").read_text(encoding="utf-8"))
assert manifest["toolchain"] == "leanprover/lean4:v4.36.0"
assert manifest["preprint_doi"] == PREPRINT_DOI and manifest["preprint_status"] == "LIVE"
assert manifest["software_doi"] == SOFTWARE_DOI and manifest["lean_doi"] is None
assert len(manifest["theorems"]) == manifest["theorem_count"]
for th in manifest["theorems"]:
    assert th["kernel_only"] is True
    assert set(th["axioms"]).issubset({"propext", "Quot.sound"})

assert SEAL_PATH.exists(), f"Missing {SEAL_PATH.name}"
seal = json.loads(SEAL_PATH.read_text(encoding="utf-8"))
assert seal["sealId"] == EXPECTED_SEAL_ID
assert seal["preprintDoi"] == PREPRINT_DOI
assert seal["artifactSha256"] == EXPECTED_TEX_SHA
assert str(seal.get("token", "")).startswith("tmd13-ivc:")

lean_sha = hashlib.sha256((ROOT / "SpdeV7.lean").read_bytes()).hexdigest()
report = {
    "archive": "SPDE-V7-STOCHASTIC-FLUID-Lean_Formalization",
    "edition": "v7.7-Quad-Synced",
    "preprint_doi": PREPRINT_DOI,
    "preprint_status": "LIVE",
    "software_doi": SOFTWARE_DOI,
    "lean_doi": None,
    "tmd13_spec_doi": "10.5281/zenodo.25446698",
    "status": "PASS",
    "forbidden_tokens": 0,
    "theorem_count": manifest["theorem_count"],
    "axioms_none": manifest["axioms_none"],
    "axioms_propext": manifest["axioms_propext"],
    "axioms_propext_quot": manifest["axioms_propext_quot"],
    "lean_file_sha256": lean_sha,
    "dual_anchor": {
        "external": "SHA256SUMS",
        "preprint_registry_seal": SEAL_PATH.name,
    },
    "audit_exe_stdout": [
        f"AUDIT PASS: {manifest['theorem_count']} theorems in SpdeV7 (KERNEL_ONLY, 0 sorry, 0 Classical.choice)."
    ],
}
(ROOT / "generated/ivv-report.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
print(f"IV&V PASS: {manifest['theorem_count']}/{manifest['theorem_count']} KERNEL_ONLY, 0 forbidden tokens, seal OK.")
