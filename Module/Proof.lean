import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace EpidemiologySIR

/-- Parameters of a discrete-time SIR epidemic model over `ℝ`. -/
structure SIRParams where
  β : ℝ          -- infection rate
  γ : ℝ          -- recovery rate
  N : ℝ          -- total population
  hβ : 0 ≤ β
  hγ : 0 < γ
  hγ_le : γ ≤ 1
  hN : 0 < N
  hβN : β ≤ 1

/-- State of the population at time step `t`. -/
structure SIRState where
  S : ℝ
  I : ℝ
  R : ℝ
  hS : 0 ≤ S
  hI : 0 ≤ I
  hR : 0 ≤ R

/-- Total population of a state. -/
def totalPop (st : SIRState) : ℝ := st.S + st.I + st.R

/-- Basic reproduction number `R₀ = β / γ`. -/
noncomputable def R0 (p : SIRParams) : ℝ := p.β / p.γ

/-- One discrete-time Euler step of the SIR model. -/
noncomputable def step (p : SIRParams) (st : SIRState) : ℝ × ℝ × ℝ :=
  let newInf := p.β * st.S * st.I / p.N
  let newRec := p.γ * st.I
  (st.S - newInf, st.I + newInf - newRec, st.R + newRec)

/-- Conservation of total population after one step. -/
theorem step_conserves_pop (p : SIRParams) (st : SIRState) :
    let (S', I', R') := step p st
    S' + I' + R' = totalPop st := by
  dsimp only [step, totalPop]
  ring

/-- Susceptible fraction never exceeds 1 when total population equals `N`. -/
theorem S_le_N (p : SIRParams) (st : SIRState) (hpop : totalPop st = p.N) :
    st.S ≤ p.N := by
  dsimp only [totalPop] at hpop
  linarith [st.hI, st.hR]

/-- If `R₀ ≤ 1` and `S + I + R = N`, infected count is non-increasing. -/
theorem I_nonincreasing_of_R0_le_one (p : SIRParams) (st : SIRState)
    (hpop : totalPop st = p.N) (hR0 : R0 p ≤ 1) :
    (step p st).2.1 ≤ st.I := by
  have hβ_le_γ : p.β ≤ p.γ := by
    rw [R0, div_le_one p.hγ] at hR0
    exact hR0
  have hS_le : st.S ≤ p.N := S_le_N p st hpop
  have hnew : p.β * st.S * st.I / p.N ≤ p.γ * st.I := by
    have h1 : p.β * st.S ≤ p.β * p.N := mul_le_mul_of_nonneg_left hS_le p.hβ
    have h2 : p.β * st.S * st.I ≤ p.β * p.N * st.I := mul_le_mul_of_nonneg_right h1 st.hI
    have h3 : p.β * st.S * st.I / p.N ≤ p.β * p.N * st.I / p.N :=
      div_le_div_of_nonneg_right h2 (le_of_lt p.hN)
    have h4 : p.β * p.N * st.I / p.N = p.β * st.I := by
      field_simp [ne_of_gt p.hN]
    have h5 : p.β * st.I ≤ p.γ * st.I := mul_le_mul_of_nonneg_right hβ_le_γ st.hI
    linarith
  dsimp only [step]
  linarith

/-- End-to-end theorem: when `R₀ < 1` and `I > 0`, a valid step both
conserves total population and strictly decreases the infected count. -/
theorem sir_epidemic_decay_e2e (p : SIRParams) (st : SIRState)
    (hpop : totalPop st = p.N) (hR0 : R0 p < 1) (hIpos : 0 < st.I) :
    let (S', I', R') := step p st
    S' + I' + R' = p.N ∧ I' < st.I := by
  constructor
  · have hcons := step_conserves_pop p st
    dsimp only [step] at hcons ⊢
    linarith
  · have hβ_lt_γ : p.β < p.γ := by
      rw [R0, div_lt_one p.hγ] at hR0
      exact hR0
    have hS_le : st.S ≤ p.N := S_le_N p st hpop
    have h1 : p.β * st.S * st.I / p.N ≤ p.β * st.I := by
      have hmul1 : p.β * st.S ≤ p.β * p.N := mul_le_mul_of_nonneg_left hS_le p.hβ
      have hmul2 : p.β * st.S * st.I ≤ p.β * p.N * st.I :=
        mul_le_mul_of_nonneg_right hmul1 st.hI
      have hdiv : p.β * st.S * st.I / p.N ≤ p.β * p.N * st.I / p.N :=
        div_le_div_of_nonneg_right hmul2 (le_of_lt p.hN)
      have hsimp : p.β * p.N * st.I / p.N = p.β * st.I := by
        field_simp [ne_of_gt p.hN]
      linarith
    have h2 : p.β * st.I < p.γ * st.I := mul_lt_mul_of_pos_right hβ_lt_γ hIpos
    linarith

#print axioms sir_epidemic_decay_e2e

end EpidemiologySIR
