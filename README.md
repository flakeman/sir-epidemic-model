# Discrete SIR Epidemic Model and $R_0 < 1$ Threshold in Lean 4 (`Mathlib4`)

[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Machine-checked formalization of the **discrete-time SIR epidemic model** over `ℝ` (`Mathlib4`) in **Lean 4** (`leanprover/lean4:v4.38.0-rc2`), accompanied by an independent Python numerical verification and visualizations.

**Author:** Vladimir Kulanov (`flakeman`)  
**Domain:** Medical Sciences / `Epidemiology`

---

## Mathematical Model

For parameters $\beta \ge 0$, $0 < \gamma \le 1$, $N > 0$, and population state $(S, I, R) \in \mathbb{R}_{\ge 0}^3$:

$$R_0 = \frac{\beta}{\gamma}$$

$$\Delta_{\text{inf}} = \frac{\beta S I}{N}, \qquad \Delta_{\text{rec}} = \gamma I$$

$$(S', I', R') = (S - \Delta_{\text{inf}},\; I + \Delta_{\text{inf}} - \Delta_{\text{rec}},\; R + \Delta_{\text{rec}})$$

## Formalized Theorems (`Module/Proof.lean`)

1. `step_conserves_pop` — exact conservation of total population: $S' + I' + R' = S + I + R$.
2. `S_le_N` — susceptible bound: if $S + I + R = N$, then $S \le N$.
3. `I_nonincreasing_of_R0_le_one` — if $R_0 \le 1$ and $S + I + R = N$, then $I' \le I$.
4. **`sir_epidemic_decay_e2e`** (end-to-end theorem) — if $S + I + R = N$, $R_0 < 1$, and $I > 0$, then:
   $$S' + I' + R' = N \;\land\; I' < I.$$

### Verification Status
- `lake env lean SIRModel.lean` → **exit code `0`** (0 errors, 0 warnings, 0 `sorry`, 0 `admit`).
- `#print axioms sir_epidemic_decay_e2e` → standard axioms only:
  ```text
  [propext, Classical.choice, Quot.sound]
  ```

---

## Numerical Verification (`simulate.py`)

An independent Python script validates the theorem across 3 canonical scenarios (`N = 1000`, `S₀ = 990`, `I₀ = 10`, `γ = 0.2`) and **10,000 random subcritical states**:

| Scenario | $R_0$ | $I(0)$ | Peak $I(t)$ | Final $I(80)$ | Max $\|S+I+R-N\|$ | Ever increased? |
|---|---:|---:|---:|---:|---:|---|
| Subcritical | `0.75` | `10.0` | `10.0` | `0.111` | `5.68e-13` | `false` |
| Critical | `1.00` | `10.0` | `10.0` | `3.161` | `4.55e-13` | `false` |
| Supercritical | `2.00` | `10.0` | `166.338` | `0.249` | `4.55e-13` | `true` |

- **Monte Carlo (`N = 10,000` random states with $R_0 < 1$):** **`0` violations**, max conservation error `2.27e-13`.

![SIR Scenarios](sir_scenarios.png)
![R0 Threshold Sweep](sir_r0_sweep.png)

---

## Repository Structure
- `Module/Proof.lean` (and `SIRModel.lean`) — Lean 4 + Mathlib4 formalization
- `simulate.py` / `results.json` — independent Python verification
- `sir_scenarios.png` / `sir_r0_sweep.png` — generated plots
- `CITATION.cff` — citation metadata
- `lean-toolchain` / `lakefile.toml` — reproducible Lean 4 configuration

## Limitations
- Discrete-time deterministic Euler step without stochastic noise, vital dynamics (births/deaths), or incubation period (SEIR).
- Real-number theorem (`ℝ`) assumes exact arithmetic; floating-point simulations introduce rounding error $\sim 10^{-13}$.

## Quick Start
```bash
git clone https://github.com/flakeman/sir-epidemic-model.git
cd sir-epidemic-model
lake env lean Module/Proof.lean
python simulate.py
```

## Citation
```bibtex
@software{kulanov2026_sir_epidemic_model,
  author = {Kulanov, Vladimir},
  title = {Discrete SIR Epidemic Model and Basic Reproduction Threshold (R0 < 1) in Lean 4},
  year = {2026},
  url = {https://github.com/flakeman/sir-epidemic-model}
}
```
