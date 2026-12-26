import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Discrete-Time SIR Epidemic Model Library

A Lean 4 / Mathlib4 formalization of the **discrete-time SIR epidemic model** over `ℝ`,
proving positive invariance of the population simplex, multi-step geometric decay of
infections, **global asymptotic extinction** via `Filter.Tendsto` whenever `R₀ < 1`,
herd-immunity decay, and a formal counterexample for `R₀ > 1`.

## Main Definitions
* `SIRParams`: Parameters `β ∈ [0, 1]`, `γ ∈ (0, 1]`, and population size `N > 0`.
* `SIRState`: Non-negative compartment state `(S, I, R)`.
* `SIRParams.R0`: Basic reproduction number `β / γ`.
* `SIRParams.Reff`: Effective reproduction number `R₀ * S / N`.
* `SIRParams.decayFactor`: Uniform contraction factor `r = 1 - (γ - β)`.
* `SIRParams.step`: One discrete-time Euler transition `SIRState → SIRState`.
* `SIRParams.iterate`: Multi-step discrete trajectory `n ↦ (S_n, I_n, R_n)`.

## Main Results
* `step_conserves_pop`: Exact conservation `S' + I' + R' = S + I + R`.
* `iterate_conserves_pop`: Conservation `S_n + I_n + R_n = N` for all `n : ℕ` (by induction).
* `S_nonincreasing` / `R_nondecreasing`: Monotonicity of `S` and `R` along every step.
* `R0_lt_one_iff`: Exact threshold equivalence `R₀ < 1 ↔ β < γ`.
* `I_le_decayFactor_mul`: One-step bound `I' ≤ (1 - (γ - β)) * I` when `S + I + R = N`.
* `I_le_geometric`: Multi-step geometric bound `I_n ≤ (1 - (γ - β))^n * I_0` for all `n : ℕ`.
* `tendsto_infected_zero`: **Global epidemic extinction** — if `R₀ < 1` and `S_0 + I_0 + R_0 = N`,
  then `Tendsto (fun n => (p.iterate n st).I) atTop (𝓝 0)`.
* `herd_immunity_decay`: Even when `R₀ > 1`, `β * S < γ * N` and `I > 0` imply `I' < I`.
* `sir_counterexample_R0_gt_one`: Formal counterexample where `R₀ > 1` yields `I' > I`.
-/

open Filter Topology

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
  /-- Susceptible individuals (`S ≥ 0`). -/
  S : ℝ
  /-- Infected individuals (`I ≥ 0`). -/
  I : ℝ
  /-- Recovered individuals (`R ≥ 0`). -/
  R : ℝ
  hS : 0 ≤ S
  hI : 0 ≤ I
  hR : 0 ≤ R

/-- Total population of a state `S + I + R`. -/
def SIRState.totalPop (st : SIRState) : ℝ := st.S + st.I + st.R

namespace SIRParams

/-- Basic reproduction number `R₀ = β / γ`. -/
noncomputable def R0 (p : SIRParams) : ℝ := p.β / p.γ

/-- Effective reproduction number `R_eff = R₀ * S / N`. -/
noncomputable def Reff (p : SIRParams) (st : SIRState) : ℝ :=
  p.R0 * st.S / p.N

/-- Uniform one-step infection decay factor `r = 1 - (γ - β)`. -/
def decayFactor (p : SIRParams) : ℝ := 1 - (p.γ - p.β)

/-- Raw next susceptible count after one Euler step. -/
noncomputable def nextS (p : SIRParams) (st : SIRState) : ℝ :=
  st.S - p.β * st.S * st.I / p.N

/-- Raw next infected count after one Euler step. -/
noncomputable def nextI (p : SIRParams) (st : SIRState) : ℝ :=
  st.I + p.β * st.S * st.I / p.N - p.γ * st.I

/-- Raw next recovered count after one Euler step. -/
def nextR (p : SIRParams) (st : SIRState) : ℝ :=
  st.R + p.γ * st.I

/-- One discrete-time step mapping `SIRState → SIRState` when `S + I + R = N`. -/
noncomputable def step (p : SIRParams) (st : SIRState) (hpop : st.totalPop = p.N) : SIRState where
  S := p.nextS st
  I := p.nextI st
  R := p.nextR st
  hS := by
    have hI_le : st.I ≤ p.N := by dsimp only [SIRState.totalPop] at hpop; linarith [st.hS, st.hR]
    have hβI_le : p.β * st.I ≤ p.N := by
      calc p.β * st.I ≤ 1 * st.I := mul_le_mul_of_nonneg_right p.hβ_le st.hI
        _ = st.I := one_mul _
        _ ≤ p.N := hI_le
    dsimp only [nextS]
    have hnew : p.β * st.S * st.I / p.N ≤ st.S := by
      rw [div_le_iff₀ p.hN]
      nlinarith [st.hS, hβI_le]
    linarith
  hI := by
    have hnew : 0 ≤ p.β * st.S * st.I / p.N :=
      div_nonneg (mul_nonneg (mul_nonneg p.hβ st.hS) st.hI) p.hN.le
    dsimp only [nextI]
    nlinarith [p.hγ_le, st.hI]
  hR := by
    have hrec : 0 ≤ p.γ * st.I := mul_nonneg p.hγ.le st.hI
    dsimp only [nextR]
    linarith [st.hR]

/-- Exact conservation of total population on one step. -/
lemma step_conserves_pop (p : SIRParams) (st : SIRState) (hpop : st.totalPop = p.N) :
    (p.step st hpop).totalPop = p.N := by
  dsimp only [SIRState.totalPop, step, nextS, nextI, nextR] at hpop ⊢
  linarith

/-- Discrete trajectory of a valid population-conserving SIR state after `n` steps. -/
noncomputable def iterate (p : SIRParams) (st : SIRState) (hpop : st.totalPop = p.N) :
    ℕ → { s : SIRState // s.totalPop = p.N }
  | 0 => ⟨st, hpop⟩
  | n + 1 =>
    let cur := p.iterate st hpop n
    ⟨p.step cur.1 cur.2, p.step_conserves_pop cur.1 cur.2⟩

/-! ### Threshold Equivalence & Compartment Monotonicity -/

theorem R0_lt_one_iff (p : SIRParams) : p.R0 < 1 ↔ p.β < p.γ := by
  dsimp only [R0]
  exact div_lt_one p.hγ

lemma S_le_N (p : SIRParams) (st : SIRState) (hpop : st.totalPop = p.N) :
    st.S ≤ p.N := by
  dsimp only [SIRState.totalPop] at hpop
  linarith [st.hI, st.hR]

theorem S_nonincreasing (p : SIRParams) (st : SIRState) (hpop : st.totalPop = p.N) :
    (p.step st hpop).S ≤ st.S := by
  have hnew : 0 ≤ p.β * st.S * st.I / p.N :=
    div_nonneg (mul_nonneg (mul_nonneg p.hβ st.hS) st.hI) p.hN.le
  dsimp only [step, nextS]
  linarith

theorem R_nondecreasing (p : SIRParams) (st : SIRState) (hpop : st.totalPop = p.N) :
    st.R ≤ (p.step st hpop).R := by
  have hrec : 0 ≤ p.γ * st.I := mul_nonneg p.hγ.le st.hI
  dsimp only [step, nextR]
  linarith

/-! ### Geometric Decay & Global Extinction (`Tendsto`) -/

lemma decayFactor_nonneg (p : SIRParams) : 0 ≤ p.decayFactor := by
  dsimp only [decayFactor]
  linarith [p.hβ, p.hγ_le]

lemma decayFactor_lt_one (p : SIRParams) (hR0 : p.R0 < 1) : p.decayFactor < 1 := by
  have hlt : p.β < p.γ := (p.R0_lt_one_iff).mp hR0
  dsimp only [decayFactor]
  linarith

/-- One-step uniform contraction bound on infected count:
`I' ≤ (1 - (γ - β)) * I` whenever `S + I + R = N`. -/
theorem I_le_decayFactor_mul (p : SIRParams) (st : SIRState) (hpop : st.totalPop = p.N) :
    (p.step st hpop).I ≤ p.decayFactor * st.I := by
  have hS_le : st.S ≤ p.N := p.S_le_N st hpop
  have h1 : p.β * st.S * st.I / p.N ≤ p.β * st.I := by
    have hmul : p.β * st.S * st.I ≤ p.β * p.N * st.I :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS_le p.hβ) st.hI
    have hdiv : p.β * st.S * st.I / p.N ≤ p.β * p.N * st.I / p.N :=
      div_le_div_of_nonneg_right hmul p.hN.le
    have hsimp : p.β * p.N * st.I / p.N = p.β * st.I := by
      field_simp [p.hN.ne']
    linarith
  dsimp only [step, nextI, decayFactor]
  linarith

/-- **Multi-step geometric decay**: for every `n : ℕ`,
`I_n ≤ (1 - (γ - β))^n * I_0`. -/
theorem I_le_geometric (p : SIRParams) (st : SIRState) (hpop : st.totalPop = p.N) (n : ℕ) :
    (p.iterate st hpop n).1.I ≤ p.decayFactor ^ n * st.I := by
  induction n with
  | zero => simp [iterate]
  | succ k ih =>
    dsimp only [iterate]
    have hstep := p.I_le_decayFactor_mul (p.iterate st hpop k).1 (p.iterate st hpop k).2
    have hmul : p.decayFactor * (p.iterate st hpop k).1.I ≤
        p.decayFactor * (p.decayFactor ^ k * st.I) :=
      mul_le_mul_of_nonneg_left ih p.decayFactor_nonneg
    rw [pow_succ']
    linarith

/-- **Global asymptotic extinction**: when `R₀ < 1`, the infected compartment
converges to `0` (`Tendsto I_n atTop (𝓝 0)`) from every valid initial state. -/
theorem tendsto_infected_zero (p : SIRParams) (hR0 : p.R0 < 1)
    (st : SIRState) (hpop : st.totalPop = p.N) :
    Tendsto (fun n => (p.iterate st hpop n).1.I) atTop (𝓝 0) := by
  have hnn : 0 ≤ p.decayFactor := p.decayFactor_nonneg
  have hlt : p.decayFactor < 1 := p.decayFactor_lt_one hR0
  have hpow : Tendsto (fun n : ℕ => p.decayFactor ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hnn hlt
  have hupper : Tendsto (fun n : ℕ => p.decayFactor ^ n * st.I) atTop (𝓝 0) := by
    simpa using hpow.mul_const st.I
  exact squeeze_zero
    (fun n => (p.iterate st hpop n).1.hI)
    (fun n => p.I_le_geometric st hpop n)
    hupper

/-! ### Herd Immunity & Sharp Counterexample -/

/-- **Herd immunity decay**: whenever `β * S < γ * N` (equivalently `R_eff < 1`) and `I > 0`,
infections strictly decrease even when `R₀ > 1`. -/
theorem herd_immunity_decay (p : SIRParams) (st : SIRState) (hpop : st.totalPop = p.N)
    (hIpos : 0 < st.I) (himm : p.β * st.S < p.γ * p.N) :
    (p.step st hpop).I < st.I := by
  have hnew : p.β * st.S * st.I / p.N < p.γ * st.I := by
    rw [div_lt_iff₀ p.hN]
    have hmul : (p.β * st.S) * st.I < (p.γ * p.N) * st.I :=
      mul_lt_mul_of_pos_right himm hIpos
    linarith
  dsimp only [step, nextI]
  linarith

/-- **Counterexample for `R₀ > 1`**: there exists a valid SIR state with `R₀ > 1`
where infections strictly grow on the next step (`I' > I`). -/
theorem sir_counterexample_R0_gt_one :
    ∃ (p : SIRParams) (st : SIRState) (hpop : st.totalPop = p.N),
      1 < p.R0 ∧ st.I < (p.step st hpop).I := by
  let p : SIRParams := ⟨0.4, 0.2, 1000, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  let st : SIRState := ⟨990, 10, 0, by norm_num, by norm_num, by norm_num⟩
  have hpop : st.totalPop = p.N := by dsimp only [SIRState.totalPop, p, st]; norm_num
  refine ⟨p, st, hpop, ?_, ?_⟩
  · dsimp only [R0, p]; norm_num
  · dsimp only [step, nextI, p, st]; norm_num

end SIRParams

#print axioms SIRParams.tendsto_infected_zero
#print axioms SIRParams.I_le_geometric
#print axioms SIRParams.sir_counterexample_R0_gt_one

end EpidemiologySIR
