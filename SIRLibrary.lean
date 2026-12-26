import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Discrete-Time SIR Epidemic Model Library

An idiomatic Lean 4 / Mathlib4 formalization of the discrete-time SIR epidemic model
over `ℝ`.

## Main Definitions
* `SIRParams`: Parameters `β ∈ [0, 1]`, `γ ∈ (0, 1]`, and population size `N > 0`.
* `SIRState`: Non-negative compartment state `(S, I, R)`.
* `R0`: Basic reproduction number `β / γ`.
* `Reff`: Effective reproduction number `R0 * S / N`.
* `step`: One discrete-time Euler transition `(S', I', R')`.

## Main Results
* `step_conserves_pop`: Exact conservation `S' + I' + R' = S + I + R`.
* `S_le_N`: Susceptible bound `S ≤ N` when `S + I + R = N`.
* `S_nonincreasing`: Susceptibles never increase (`S' ≤ S`).
* `R_nondecreasing`: Recovered individuals never decrease (`R ≤ R'`).
* `I_nonincreasing_of_R0_le_one`: `I' ≤ I` whenever `R₀ ≤ 1`.
* `I_strict_decrease_of_R0_lt_one`: `I' < I` whenever `R₀ < 1` and `I > 0`.
* `reff_le_R0`: `R_eff ≤ R₀` when `S + I + R = N`.
* `herd_immunity_decay`: Even for `R₀ > 0`, if `S / N < 1 / R₀` and `I > 0`, then `I' < I`.
* `sir_counterexample_R0_gt_one`: Formal proof that `R₀ > 1` admits growing infections (`I' > I`).
* `sir_epidemic_decay_e2e`: End-to-end theorem combining conservation, monotonicity of `S`/`R`,
  and strict decay of `I` when `R₀ < 1` and `I > 0`.
-/

namespace EpidemiologySIR

/-- Parameters of a discrete-time SIR epidemic model over `ℝ`. -/
structure SIRParams where
  /-- Infection transmission rate per contact step (`0 ≤ β ≤ 1`). -/
  β : ℝ
  /-- Recovery rate per step (`0 < γ ≤ 1`). -/
  γ : ℝ
  /-- Total population size (`N > 0`). -/
  N : ℝ
  hβ : 0 ≤ β
  hβ_le : β ≤ 1
  hγ : 0 < γ
  hγ_le : γ ≤ 1
  hN : 0 < N

/-- Non-negative compartment state `(S, I, R)`. -/
structure SIRState where
  /-- Susceptible individuals. -/
  S : ℝ
  /-- Infected individuals. -/
  I : ℝ
  /-- Recovered individuals. -/
  R : ℝ
  hS : 0 ≤ S
  hI : 0 ≤ I
  hR : 0 ≤ R

/-- Snapshot of one discrete transition output. -/
structure SIRStep where
  /-- Next susceptible count. -/
  S' : ℝ
  /-- Next infected count. -/
  I' : ℝ
  /-- Next recovered count. -/
  R' : ℝ

/-- Total population of a state. -/
def totalPop (st : SIRState) : ℝ := st.S + st.I + st.R

/-- Basic reproduction number `R₀ = β / γ`. -/
noncomputable def R0 (p : SIRParams) : ℝ := p.β / p.γ

/-- Effective reproduction number `R_eff = R₀ * S / N`. -/
noncomputable def Reff (p : SIRParams) (st : SIRState) : ℝ :=
  R0 p * st.S / p.N

/-- One discrete-time Euler step of the SIR model. -/
noncomputable def step (p : SIRParams) (st : SIRState) : SIRStep :=
  let newInf := p.β * st.S * st.I / p.N
  let newRec := p.γ * st.I
  ⟨st.S - newInf, st.I + newInf - newRec, st.R + newRec⟩

/-! ### Conservation & Compartment Monotonicity -/

/-- Exact conservation of total population after one step. -/
theorem step_conserves_pop (p : SIRParams) (st : SIRState) :
    let nxt := step p st
    nxt.S' + nxt.I' + nxt.R' = totalPop st := by
  dsimp only [step, totalPop]
  ring

/-- Susceptible count never exceeds `N` when total population equals `N`. -/
theorem S_le_N (p : SIRParams) (st : SIRState) (hpop : totalPop st = p.N) :
    st.S ≤ p.N := by
  dsimp only [totalPop] at hpop
  linarith [st.hI, st.hR]

/-- Susceptible count never increases on a single step. -/
theorem S_nonincreasing (p : SIRParams) (st : SIRState) :
    (step p st).S' ≤ st.S := by
  have hnew : 0 ≤ p.β * st.S * st.I / p.N :=
    div_nonneg (mul_nonneg (mul_nonneg p.hβ st.hS) st.hI) (le_of_lt p.hN)
  dsimp only [step]
  linarith

/-- Recovered count never decreases on a single step. -/
theorem R_nondecreasing (p : SIRParams) (st : SIRState) :
    st.R ≤ (step p st).R' := by
  have hrec : 0 ≤ p.γ * st.I := mul_nonneg (le_of_lt p.hγ) st.hI
  dsimp only [step]
  linarith

/-! ### Threshold Theorems & Counterexample -/

/-- Effective reproduction number never exceeds `R₀` when total population equals `N`. -/
theorem reff_le_R0 (p : SIRParams) (st : SIRState) (hpop : totalPop st = p.N) :
    Reff p st ≤ R0 p := by
  have hR0_nn : 0 ≤ R0 p := div_nonneg p.hβ (le_of_lt p.hγ)
  have hS_le : st.S ≤ p.N := S_le_N p st hpop
  dsimp only [Reff]
  rw [div_le_iff₀ p.hN]
  exact mul_le_mul_of_nonneg_left hS_le hR0_nn

/-- If `R₀ ≤ 1` and `S + I + R = N`, infected count is non-increasing. -/
theorem I_nonincreasing_of_R0_le_one (p : SIRParams) (st : SIRState)
    (hpop : totalPop st = p.N) (hR0 : R0 p ≤ 1) :
    (step p st).I' ≤ st.I := by
  have hβ_le_γ : p.β ≤ p.γ := by
    rw [R0, div_le_one p.hγ] at hR0
    exact hR0
  have hS_le : st.S ≤ p.N := S_le_N p st hpop
  have h1 : p.β * st.S * st.I / p.N ≤ p.β * st.I := by
    have hmul : p.β * st.S * st.I ≤ p.β * p.N * st.I :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS_le p.hβ) st.hI
    have hdiv : p.β * st.S * st.I / p.N ≤ p.β * p.N * st.I / p.N :=
      div_le_div_of_nonneg_right hmul (le_of_lt p.hN)
    have hsimp : p.β * p.N * st.I / p.N = p.β * st.I := by
      field_simp [ne_of_gt p.hN]
    linarith
  have h2 : p.β * st.I ≤ p.γ * st.I := mul_le_mul_of_nonneg_right hβ_le_γ st.hI
  dsimp only [step]
  linarith

/-- If `R₀ < 1` and `I > 0`, infected count strictly decreases on the next step. -/
theorem I_strict_decrease_of_R0_lt_one (p : SIRParams) (st : SIRState)
    (hpop : totalPop st = p.N) (hR0 : R0 p < 1) (hIpos : 0 < st.I) :
    (step p st).I' < st.I := by
  have hβ_lt_γ : p.β < p.γ := by
    rw [R0, div_lt_one p.hγ] at hR0
    exact hR0
  have hS_le : st.S ≤ p.N := S_le_N p st hpop
  have h1 : p.β * st.S * st.I / p.N ≤ p.β * st.I := by
    have hmul : p.β * st.S * st.I ≤ p.β * p.N * st.I :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS_le p.hβ) st.hI
    have hdiv : p.β * st.S * st.I / p.N ≤ p.β * p.N * st.I / p.N :=
      div_le_div_of_nonneg_right hmul (le_of_lt p.hN)
    have hsimp : p.β * p.N * st.I / p.N = p.β * st.I := by
      field_simp [ne_of_gt p.hN]
    linarith
  have h2 : p.β * st.I < p.γ * st.I := mul_lt_mul_of_pos_right hβ_lt_γ hIpos
  dsimp only [step]
  linarith

/-- **Herd immunity decay**: whenever `β * S < γ * N` (equivalently `R_eff < 1`) and `I > 0`,
infections strictly decrease even if `R₀ > 1`. -/
theorem herd_immunity_decay (p : SIRParams) (st : SIRState)
    (hIpos : 0 < st.I) (himm : p.β * st.S < p.γ * p.N) :
    (step p st).I' < st.I := by
  have hnew : p.β * st.S * st.I / p.N < p.γ * st.I := by
    rw [div_lt_iff₀ p.hN]
    have hmul : (p.β * st.S) * st.I < (p.γ * p.N) * st.I :=
      mul_lt_mul_of_pos_right himm hIpos
    linarith
  dsimp only [step]
  linarith

/-- **Formal counterexample for `R₀ > 1`**: there exists a valid SIR state where
`β > γ` (`R₀ > 1`) causes infected count to strictly grow (`I' > I`). -/
theorem sir_counterexample_R0_gt_one :
    ∃ (p : SIRParams) (st : SIRState),
      totalPop st = p.N ∧ 1 < R0 p ∧ st.I < (step p st).I' := by
  let p : SIRParams := ⟨0.4, 0.2, 1000, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  let st : SIRState := ⟨990, 10, 0, by norm_num, by norm_num, by norm_num⟩
  refine ⟨p, st, ?_, ?_, ?_⟩
  · dsimp only [totalPop, p, st]; norm_num
  · dsimp only [R0, p]; norm_num
  · dsimp only [step, p, st]; norm_num

/-! ### End-to-End Theorem -/

/-- **End-to-end SIR epidemic decay theorem**:
when `S + I + R = N`, `R₀ < 1`, and `I > 0`, a single step simultaneously conserves
total population, keeps `S` non-increasing and `R` non-decreasing, and strictly
decreases the infected count `I`. -/
theorem sir_epidemic_decay_e2e (p : SIRParams) (st : SIRState)
    (hpop : totalPop st = p.N) (hR0 : R0 p < 1) (hIpos : 0 < st.I) :
    let nxt := step p st
    nxt.S' + nxt.I' + nxt.R' = p.N ∧
    nxt.S' ≤ st.S ∧
    st.R ≤ nxt.R' ∧
    nxt.I' < st.I := by
  refine ⟨?_, S_nonincreasing p st, R_nondecreasing p st,
          I_strict_decrease_of_R0_lt_one p st hpop hR0 hIpos⟩
  have hcons := step_conserves_pop p st
  dsimp only [step] at hcons ⊢
  linarith

#print axioms sir_epidemic_decay_e2e
#print axioms herd_immunity_decay
#print axioms sir_counterexample_R0_gt_one

end EpidemiologySIR
