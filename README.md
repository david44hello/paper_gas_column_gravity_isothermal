# A Column of Hard-Sphere Boltzmann Gas Under Gravity Reaches the Ground's Temperature at Every Height, However Far From Equilibrium It Starts

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/HTTGF.RPXCD  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25797132  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25797131

## Abstract

Maxwell and Boltzmann concluded that a column of gas in equilibrium under gravity has the same temperature at all heights, and Loschmidt disputed it in 1876. We prove for the Boltzmann equation that a column of gas really reaches this state, however far from it the gas starts. The gas consists of hard spheres above a horizontal wall under constant gravity, and its state depends only on the height. It forgets its initial state except for its mass. In the end the temperature is the one of the wall at all heights, uniformly on bounded intervals of heights, and the density decreases exponentially with the height. We only suppose that the initial state is bounded, that for large energies E of a particle it decays faster than E⁻³ by a small power, and that its entropy relative to the equilibrium is finite. The wall has a fixed temperature, and it reflects at least a small part of the particles diffusely and the other ones like a mirror. (An isolated column, above a perfect mirror, is not covered.) We also show that the column may need a long time. If some particles are reflected as by a mirror and the initial state is at least a multiple of exp(−E/θ₀) with a temperature θ₀ that is higher than the one of the wall, the distance to the equilibrium in L¹ is at least exp(−C t^{2/3}) for large times t, so that it decreases more slowly than every exponential. The reason is that fast particles fly high and meet the gas near the ground only rarely. For two families of heavier tails we find how fast the column relaxes, for disturbances of any size. If the tail is a power of the energy and if we measure the disturbance with enough weight for high energies, it decreases exactly like a power of t, which depends only on the tail and on the weight. If the tail is exp(−c E^{λ/2}) with 0 < λ < 2, the disturbance is at most of the order exp(−c′ t^{λ/(1+λ)}), and this exponent is the right one if some particles are reflected as by a mirror.

## Contents

- `paper/gas_column_gravity_isothermal_v1.pdf`: the paper (v1, 27 pages).
- `paper/gas_column_gravity_isothermal_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 15:25:07 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-30 15:25 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
