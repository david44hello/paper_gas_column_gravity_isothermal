# A Column of Hard-Sphere Boltzmann Gas Under Gravity Becomes Isothermal, Even When Isolated, However Far From Equilibrium It Starts

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/HTTGF.RPXCD  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25798126  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25797131

## Abstract

Is the air in a high column colder at the top than at the bottom, if we wait long enough? Maxwell and Boltzmann concluded that a column of gas in equilibrium under gravity has the same temperature at all heights, and Loschmidt disputed it in 1876. We prove for the Boltzmann equation that a column of gas really reaches this state, however far from it the gas starts. The gas consists of hard spheres under constant gravity, and its state depends only on the height. In the old dispute the column is isolated. We let it stand above a perfect mirror. Then for every initial state with finite mass, energy and entropy there is a solution that becomes isothermal, and its final temperature is the one that belongs to its energy. This solution conserves the mass, the horizontal momentum and the energy, and it converges to the isothermal state with the same three quantities, in L¹ with the energy as a weight. The main difficulty is to exclude that a vanishing part of the gas carries energy to larger and larger velocities. If the column stands on a wall with a fixed temperature that reflects at least a small part of the particles diffusely and the other ones like a mirror, then the gas forgets its initial state except for its mass. In the end the temperature is the one of the wall at all heights, uniformly on bounded intervals of heights. Here we only suppose that the initial state is bounded, that for large energies E of a particle it decays faster than E⁻³ by a small power, and that its entropy relative to the equilibrium is finite. The column may need a long time, because fast particles fly high and meet the gas near the ground only rarely. If some particles are reflected as by a mirror and the initial state is at least a multiple of exp(−E/θ₀) with a temperature θ₀ that is higher than the one of the wall, the distance to the equilibrium in L¹ is at least exp(−C t^{2/3}) for large times t. If the initial state lies between two multiples of (1 + E)^{-p/2} with p > 7, we find the exact order of this distance, and for each wall there is exactly one critical mass at which it changes. For a lighter column it is t^{-(p-5)}. For a heavier one it is the larger order t^{-(p-q_*)}, where 5 < q_* < 6 and q_* depends only on the wall and on the mass. In a heavy column a fast particle that hits a slow one shares its energy with it, and the number of the fast particles, counted with the time that they are in the air, grows in spite of the loss of energy at the wall, as for neutrons in a reactor. Then the normalized disturbance converges to a stationary cascade that depends only on the mass and the wall. Numerically the critical mass above a completely diffuse wall is about 1.085 molecules above a piece of the ground that is as large as the cross-section of a collision.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_gas_column_gravity_isothermal/tree/main/lean (checked with Lean 4 and `lake comparator`).

This is a partial Lean 4 formalization of version 2 of the paper. Of the 20 numbered theorem statements in the paper, two are proved for the solutions in their printed finite-interval hypotheses (Theorems 1.2 and 4.1, giving the same two lower rates in physical and normalized units), 12 have conditional deductions, and six are incomplete; general existence and the uniform weighted bound remain open. Lean also proves directly the physical slab operator properties and unique critical mass threshold (Propositions 11.1 and 11.4, and the critical mass threshold of Theorem 1.7), Lemma 7.1, finite-interval uniqueness, and local mass conservation. In total, Lean checks 96 declarations in `lean/Challenge.lean` (38 direct and 58 assuming explicit unproved steps of this paper's own proof, with no cited theorems declared as axioms and no custom Lean axioms). See [`lean/README.md`](lean/README.md), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for the exact statements, hypotheses, open gaps, and verification instructions.

Theorem numbers as in version 2 of the paper.

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_gas_column_gravity_isothermal/

## Contents

- `paper/gas_column_gravity_isothermal_v2.pdf`: the paper (v2, 93 pages).
- `paper/gas_column_gravity_isothermal_v2.tex`: its LaTeX source.
- `lean/`: partial Lean 4 formalization of version 2 (see [`lean/README.md`](lean/README.md)).
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- `lean/`: Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE).
- Third-party dependencies listed in `lean/lake-manifest.json` retain their respective licenses.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_gas_column_gravity_isothermal/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_gas_column_gravity_isothermal/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 15:25:07 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982328** (`2026-12-30 16:38:35 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_gas_column_gravity_isothermal/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_gas_column_gravity_isothermal/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 15:50:07 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982328** (`2026-12-30 16:38:35 UTC`)
- **`lean_v2`** — [`timestamps/lean_v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_gas_column_gravity_isothermal/blob/main/timestamps/lean_v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_gas_column_gravity_isothermal/blob/main/timestamps/lean_v2/SHA256SUMS.txt) (473 files: lean/) | RFC 3161 (DigiCert): `2027-01-01 07:54:02 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982596** (`2027-01-01 08:29:04 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
