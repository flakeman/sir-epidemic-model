# Discrete-Time SIR Epidemic Model Library in Lean 4 (`Mathlib4`)

[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25610831.svg)](https://doi.org/10.5281/zenodo.25610831)

An idiomatic **Lean 4 / Mathlib4** (`ℝ`) formalization of the **discrete-time SIR epidemic model** (`leanprover/lean4:v4.38.0-rc2`), accompanied by an independent Python Monte Carlo verification (`10,000` random states) and plots.

**Author:** Vladimir Kulanov (`flakeman`)  
**Domain:** Medical Sciences / `Epidemiology`

---

## Library Overview (`SIRLibrary.lean` / `Module/Proof.lean`)

**3 documented structures:** `SIRParams`, `SIRState`, `SIRStep`.

**10 verified theorems (0 `sorry`, 0 `admit`, 0 warnings):**
1. `step_conserves_pop` — exact conservation `S' + I' + R' = S + I + R`.
2. `S_le_N` — susceptible bound `S ≤ N` when `S + I + R = N`.
3. `S_nonincreasing` — susceptibles never increase (`S' ≤ S`).
4. `R_nondecreasing` — recovered count never decreases (`R ≤ R'`).
5. `reff_le_R0` — effective reproduction number `R_eff ≤ R₀`.
6. `I_nonincreasing_of_R0_le_one` — `I' ≤ I` whenever `R₀ ≤ 1`.
7. `I_strict_decrease_of_R0_lt_one` — `I' < I` whenever `R₀ < 1` and `I > 0`.
8. `herd_immunity_decay` — even if `R₀ > 1`, when `β * S < γ * N` and `I > 0`, `I' < I`.
9. `sir_counterexample_R0_gt_one` — formal proof that `R₀ > 1` admits growing infections (`I' > I`).
10. **`sir_epidemic_decay_e2e`** — end-to-end theorem combining conservation, monotonicity of `S`/`R`, and strict decay of `I`.

### Verification Status
- `lake env lean SIRLibrary.lean` → **exit code `0`** (`0` errors, `0` warnings, `0 sorry`, `0 admit`).
- `#print axioms` → `[propext, Classical.choice, Quot.sound]`.

## Numerical Verification (`simulate.py`)
- **Monte Carlo (`10,000` random subcritical states):** **`0` violations**, max conservation error `2.27e-13`.

![SIR Scenarios](sir_scenarios.png)
![R0 Threshold Sweep](sir_r0_sweep.png)

## Quick Start
```bash
git clone https://github.com/flakeman/sir-epidemic-model.git
cd sir-epidemic-model
lake env lean SIRLibrary.lean
python simulate.py
```

## Citation
```bibtex
@software{kulanov2026_sir_epidemic_model,
  author = {Kulanov, Vladimir},
  title = {Discrete-Time SIR Epidemic Model Library in Lean 4},
  version = {2.0.0},
  year = {2026},
  doi = {10.5281/zenodo.25610831},
  url = {https://github.com/flakeman/sir-epidemic-model}
}
```
