import os
import json
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

OUT_DIR = os.path.dirname(os.path.abspath(__file__))

def simulate_sir(beta, gamma, N, S0, I0, R0_init, steps=80):
    S, I, R = [S0], [I0], [R0_init]
    for _ in range(steps):
        s, i, r = S[-1], I[-1], R[-1]
        new_inf = beta * s * i / N
        new_rec = gamma * i
        S.append(s - new_inf)
        I.append(i + new_inf - new_rec)
        R.append(r + new_rec)
    return np.array(S), np.array(I), np.array(R)

def main():
    N = 1000.0
    S0, I0, R0_init = 990.0, 10.0, 0.0
    gamma = 0.2

    # 3 canonical scenarios: R0 < 1, R0 = 1, R0 > 1
    scenarios = {
        "subcritical_R0_0.75": (0.15, gamma),
        "critical_R0_1.00": (0.20, gamma),
        "supercritical_R0_2.00": (0.40, gamma),
    }
    res = {}
    fig, ax = plt.subplots(figsize=(8.2, 4.6), dpi=150)
    colors = ["#2ca02c", "#ff7f0e", "#d62728"]
    t = np.arange(81)
    for (name, (beta, gam)), col in zip(scenarios.items(), colors):
        S, I, R = simulate_sir(beta, gam, N, S0, I0, R0_init, steps=80)
        max_pop_err = float(np.max(np.abs((S + I + R) - N)))
        step_inc = bool(np.any(np.diff(I) > 1e-12))
        res[name] = {
            "R0": round(beta / gam, 3),
            "I_initial": float(I[0]),
            "I_peak": round(float(I.max()), 3),
            "I_final": round(float(I[-1]), 3),
            "max_pop_err": max_pop_err,
            "ever_increased": step_inc,
        }
        ax.plot(t, I, color=col, linewidth=2.2, label=f"{name} (R₀={beta/gam:.2f}, пик={I.max():.1f})")
    ax.set_xlabel("Шаг времени t")
    ax.set_ylabel("Инфицированные I(t)")
    ax.set_title("Дискретная SIR-модель (N=1000, I₀=10, γ=0.2)")
    ax.grid(True, linestyle=":", alpha=0.5)
    ax.legend()
    plt.tight_layout()
    plt.savefig(os.path.join(OUT_DIR, "sir_scenarios.png"))
    plt.close(fig)

    # Monte Carlo sweep: 10,000 random valid states with R0 < 1
    rng = np.random.default_rng(42)
    M = 10000
    violations = 0
    pop_max_err = 0.0
    for _ in range(M):
        gam = float(rng.uniform(0.05, 1.0))
        bet = float(rng.uniform(0.0, gam * 0.9999))
        s = float(rng.uniform(0.0, N))
        i = float(rng.uniform(1e-6, N - s))
        r = N - s - i
        new_inf = bet * s * i / N
        new_rec = gam * i
        s1, i1, r1 = s - new_inf, i + new_inf - new_rec, r + new_rec
        if not (i1 < i):
            violations += 1
        pop_max_err = max(pop_max_err, abs((s1 + i1 + r1) - N))

    # R0 sweep curve for peak infected
    r0_vals = np.linspace(0.2, 3.0, 40)
    peaks = []
    for r0_v in r0_vals:
        _, I, _ = simulate_sir(r0_v * gamma, gamma, N, S0, I0, R0_init, steps=120)
        peaks.append(float(I.max()))
    fig, ax = plt.subplots(figsize=(8.0, 4.4), dpi=150)
    ax.plot(r0_vals, peaks, color="#1f77b4", linewidth=2.2)
    ax.axvline(1.0, color="#d62728", linestyle="--", linewidth=1.8, label="Порог R₀ = 1 (Lean 4)")
    ax.axhline(I0, color="#2ca02c", linestyle=":", linewidth=1.6, label=f"Начальное I₀ = {int(I0)}")
    ax.set_xlabel("Базовое репродуктивное число R₀ = β / γ")
    ax.set_ylabel("Пик инфицированных max I(t)")
    ax.set_title("Фазовый переход у порога R₀ = 1")
    ax.grid(True, linestyle=":", alpha=0.5)
    ax.legend()
    plt.tight_layout()
    plt.savefig(os.path.join(OUT_DIR, "sir_r0_sweep.png"))
    plt.close(fig)

    summary = {
        "scenarios": res,
        "monte_carlo_subcritical": {
            "N": M,
            "violations": violations,
            "max_pop_conservation_error": pop_max_err,
        },
    }
    with open(os.path.join(OUT_DIR, "results.json"), "w", encoding="utf-8") as f:
        json.dump(summary, f, ensure_ascii=False, indent=2)
    print(json.dumps(summary, ensure_ascii=False, indent=2))

if __name__ == "__main__":
    main()
