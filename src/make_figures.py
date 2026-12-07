#!/usr/bin/env python3
"""
Generate 3 publication-grade Type-42 vector PDF figures for Cycle #11
(ARR-2026-28PKHZ4FTCZTSVC5):
  - figs/fig1_hord_coercivity_and_x_orbit.pdf
  - figs/fig2_zero_quadrature_cw_proof.pdf
  - figs/fig3_confining_crossover_and_l8_qmc.pdf
"""
import json
from pathlib import Path
import sys
import numpy as np
import sympy as sp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

plt.rcParams.update({
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "font.family": "serif",
    "font.size": 9.5,
    "axes.labelsize": 10,
    "axes.titlesize": 10.5,
    "legend.fontsize": 8.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.spines.top": False,
    "axes.spines.right": False,
})

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))
import verify_zero_float as vzf

FIGS = ROOT / "figs"
FIGS.mkdir(exist_ok=True)


def eval_hord(H_ord, p):
    M = np.zeros((12, 12), dtype=complex)
    for i in range(12):
        for j in range(12):
            s = 0j
            for sh, v in H_ord[i][j].items():
                s += v * np.exp(1j * (p[0] * sh[0] + p[1] * sh[1] + p[2] * sh[2] + p[3] * sh[3]))
            M[i, j] = s
    return np.linalg.eigvalsh(M)


def make_fig1(ctx):
    H_ord = ctx["H_ord"]
    # High-symmetry 4D D_4 BZ path: Gamma -> X -> M -> W -> K -> Gamma
    pts = [
        (r"$\Gamma$", np.array([0.0, 0.0, 0.0, 0.0])),
        (r"$X$", np.array([np.pi, np.pi, 0.0, 0.0])),
        (r"$M$", np.array([np.pi, np.pi, np.pi, 0.0])),
        (r"$W$", np.array([np.pi, np.pi / 2, np.pi / 2, 0.0])),
        (r"$K$", np.array([np.pi / 2, np.pi / 2, np.pi / 2, np.pi / 2])),
        (r"$\Gamma$", np.array([0.0, 0.0, 0.0, 0.0])),
    ]
    n_seg = 90
    xs, ratios, l2s, l12s = [], [], [], []
    ticks = [0.0]
    labels = [pts[0][0]]
    cur = 0.0
    for s in range(len(pts) - 1):
        p0, p1 = pts[s][1], pts[s + 1][1]
        for k in range(n_seg):
            t = k / n_seg
            if s == 0 and k == 0:
                t = 1e-3
            if s == len(pts) - 2 and k == n_seg - 1:
                t = 1.0 - 1e-3
            p = (1 - t) * p0 + t * p1
            evs = eval_hord(H_ord, p)
            delta = 2.0 * sum(1.0 - np.cos(float(np.dot(p, e))) for e in vzf.POS_ROOTS)
            xs.append(cur + t)
            ratios.append(evs[1] / delta if delta > 1e-12 else 1.0 / 3.0)
            l2s.append(evs[1])
            l12s.append(evs[-1])
        cur += 1.0
        ticks.append(cur)
        labels.append(pts[s + 1][0])

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.8))
    ax1.plot(xs, ratios, color="#005f73", lw=1.8, label=r"$\lambda_2(H_{\mathrm{ord}}(p))/\Delta_{D_4}(p)$")
    ax1.axhline(1.0 / 3.0, color="#ae2012", ls="--", lw=1.3, label=r"Certified global floor $1/3$ (Thm. 3.2)")
    ax1.fill_between(xs, 0.0, 1.0 / 3.0, color="#ae2012", alpha=0.07)
    for tk in ticks:
        ax1.axvline(tk, color="#cccccc", lw=0.7, zorder=0)
    ax1.set_xticks(ticks)
    ax1.set_xticklabels(labels)
    ax1.set_ylim(0.25, 0.85)
    ax1.set_ylabel(r"Acoustic coercivity ratio $\lambda_2/\Delta_{D_4}$")
    ax1.set_title("(a) Sharp global IR coercivity along 4D $D_4$ BZ path")
    ax1.legend(loc="upper right", frameon=True, framealpha=0.92)

    ax2.plot(xs, l12s, color="#0a9396", lw=1.8, label=r"$\lambda_{12}(H_{\mathrm{ord}}(p))$ (top mode)")
    ax2.plot(xs, l2s, color="#ee9b00", lw=1.5, ls="-.", label=r"$\lambda_{2}(H_{\mathrm{ord}}(p))$ (lowest physical)")
    ax2.axhline(48.0, color="#9b2226", ls="--", lw=1.3, label=r"Certified global ceiling $48$ (Thm. 3.1)")
    ax2.scatter([1.0], [48.0], color="#9b2226", s=45, zorder=5, label=r"Unique 3-pt triality $X$-orbit")
    for tk in ticks:
        ax2.axvline(tk, color="#cccccc", lw=0.7, zorder=0)
    ax2.set_xticks(ticks)
    ax2.set_xticklabels(labels)
    ax2.set_ylim(-1.5, 52.0)
    ax2.set_ylabel(r"Eigenvalues of $H_{\mathrm{ord}}(p)$")
    ax2.set_title(r"(b) Exact upper envelope $\lambda_{12} \leq 48$ & $X$-orbit saturation")
    ax2.legend(loc="lower right", frameon=True, framealpha=0.92)

    fig.tight_layout()
    fig.savefig(FIGS / "fig1_hord_coercivity_and_x_orbit.pdf", bbox_inches="tight")
    plt.close(fig)


def make_fig2():
    # Compute degree-6 Hermite-Rolle polynomials P_hi (H_alt) and P_lo (H_ord)
    def fit_hr6_poly(nodes_dbl, ep):
        rows, rhs = [], []
        for x in nodes_dbl:
            rows.append([float(x)**k for k in range(7)])
            rhs.append(np.log(float(x)))
            rows.append([float(k) * float(x)**(k - 1) if k > 0 else 0.0 for k in range(7)])
            rhs.append(1.0 / float(x))
        rows.append([float(ep)**k for k in range(7)])
        rhs.append(np.log(float(ep)))
        return np.linalg.solve(np.array(rows), np.array(rhs))

    c_hi = fit_hr6_poly((12, 30, 50), 72)
    c_lo = fit_hr6_poly((12, 26, 42), 1)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.9))
    lam_hi = np.linspace(8.0, 72.0, 400)
    lam_lo = np.linspace(1.0, 48.0, 400)
    poly = lambda c, x: sum(c[k] * (x**k) for k in range(7))

    ax1.plot(lam_hi, poly(c_hi, lam_hi) - np.log(lam_hi), color="#ae2012", lw=1.8,
             label=r"$P_{\mathrm{hi}}(\lambda)-\ln\lambda \geq 0$ on $[8,72]$ ($H_{\mathrm{alt}}$)")
    ax1.plot(lam_lo, poly(c_lo, lam_lo) - np.log(lam_lo), color="#005f73", lw=1.8,
             label=r"$P_{\mathrm{lo}}(\lambda)-\ln\lambda \leq 0$ on $[1,48]$ ($H_{\mathrm{ord}}$)")
    ax1.axhline(0.0, color="#333333", lw=0.9, ls=":")
    ax1.set_xlabel(r"Eigenvalue $\lambda$")
    ax1.set_ylabel(r"Hermite–Rolle remainder $P(\lambda) - \ln\lambda$")
    ax1.set_ylim(-0.08, 0.08)
    ax1.set_title("(a) Exact degree-6 Hermite–Rolle envelopes")
    ax1.legend(loc="upper right", frameon=True, framealpha=0.92)

    # Inset: Bernstein control polygon on [0, 1] proving P_lo <= 0 on [0, 1]!
    ins = ax1.inset_axes([0.52, 0.14, 0.44, 0.36])
    lam01 = np.linspace(0.0, 1.0, 100)
    ins.plot(lam01, poly(c_lo, lam01), color="#005f73", lw=1.5, label=r"$P_{\mathrm{lo}}(\lambda)$")
    # Compute Bernstein coeffs b_0..b_6
    comb = lambda n, k: int(sp.binomial(n, k))
    b_ctrl = [sum(c_lo[k] * comb(j, k) / comb(6, k) for k in range(j + 1)) for j in range(7)]
    ins.plot(np.linspace(0, 1, 7), b_ctrl, "o--", color="#ca6702", ms=3.5, lw=1.1, label=r"Bernstein $b_j \leq 0$")
    ins.axhline(0.0, color="#333333", lw=0.7, ls=":")
    ins.set_title(r"$[0,1]$ Bernstein cert.", fontsize=8)
    ins.tick_params(labelsize=7)
    ins.legend(loc="lower right", fontsize=6.5, frameon=False)

    # Panel (b): Exact rational budget proving delta_CW <= -0.017446 < -17/1000 < 0
    # Reference BZ integrals from Cycle #9 (ARR-2026-7NN1GPAPAZ9TVB4H) shown for context only.
    labels = [
        r"$\langle\ln\det' H_{\mathrm{alt}}\rangle$" + "\n(Cycle #9 BZ)",
        r"Deg-6 $P_{\mathrm{hi}}$" + "\nupper bound",
        r"Deg-6 $P_{\mathrm{lo}} - I_{\mathrm{IR}}$" + "\nlower bound",
        r"$\langle\ln\det' H_{\mathrm{ord}}\rangle$" + "\n(Cycle #9 BZ)",
    ]
    vals = [34.625820, 34.637066, 34.654512, 34.666692]
    base = 34.615
    colors = ["#94d2bd", "#ae2012", "#005f73", "#0a9396"]
    bars = ax2.bar(range(4), [v - base for v in vals], bottom=base, color=colors, width=0.55, edgecolor="#222222", lw=0.7)
    ax2.annotate("", xy=(1.88, 34.654512), xytext=(1.12, 34.637066),
                 arrowprops=dict(arrowstyle="<->", color="#000000", lw=1.3))
    ax2.text(1.5, 34.659, r"$\delta_{\mathrm{CW}} \leq -0.017446$" + "\n(0 quadrature!)",
             ha="center", va="bottom", fontsize=8.3, fontweight="bold",
             bbox=dict(boxstyle="round,pad=0.25", fc="#fff3b0", ec="#ca6702", lw=0.8))
    for b, v in zip(bars, vals):
        ax2.text(b.get_x() + b.get_width() / 2, v + 0.0010, f"{v:.5f}", ha="center", va="bottom", fontsize=7.8)
    ax2.set_xticks(range(4))
    ax2.set_xticklabels(labels, fontsize=8.2)
    ax2.set_ylim(base, 34.680)
    ax2.set_ylabel(r"$\langle \ln\det' H \rangle_{\mathrm{BZ}}$")
    ax2.set_title(r"(b) Zero-quadrature rational proof of $\delta_{\mathrm{CW}}^{D_4} < 0$")

    fig.tight_layout()
    fig.savefig(FIGS / "fig2_zero_quadrature_cw_proof.pdf", bbox_inches="tight")
    plt.close(fig)


def make_fig3():
    qmc_path = ROOT / "artifacts" / "cycle11_qmc_results.json"
    tree_path = ROOT / "artifacts" / "l8_tree_propagator.json"
    qmc = json.loads(qmc_path.read_text(encoding="utf-8"))
    tree = json.loads(tree_path.read_text(encoding="utf-8"))

    is_magic = lambda c: abs(c["w_k3"] - 2.0 / 3.0) < 1e-6
    is_k3 = lambda c: abs(c["w_k3"] - 1.0) < 1e-6

    l6_magic = sorted([c for c in qmc["chains"] if c["L"] == 6 and is_magic(c)], key=lambda x: x["beta"])
    l6_k3 = sorted([c for c in qmc["chains"] if c["L"] == 6 and is_k3(c)], key=lambda x: x["beta"])
    l8_magic_cold = sorted([c for c in qmc["chains"] if c["L"] == 8 and is_magic(c) and c["start"] == "cold"], key=lambda x: x["beta"])
    l8_magic_hot = sorted([c for c in qmc["chains"] if c["L"] == 8 and is_magic(c) and c["start"] == "hot"], key=lambda x: x["beta"])
    l8_k3_hot = sorted([c for c in qmc["chains"] if c["L"] == 8 and is_k3(c)], key=lambda x: x["beta"])

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.0))

    # Panel (a): Confining-to-weak-coupling crossover of R_iso(2,2) vs plaquette P_K3
    def extract_r22(chains, max_err=0.40):
        px, ry, re = [], [], []
        for c in chains:
            r = c.get("R_iso_22_corr_jk")
            if r is not None and np.isfinite(r[0]) and np.isfinite(r[1]) and r[1] < max_err:
                px.append(c["P_K3"][0])
                ry.append(r[0])
                re.append(r[1])
        return px, ry, re

    px_m, ry_m, re_m = extract_r22(l6_magic, max_err=0.40)
    px_k, ry_k, re_k = extract_r22(l6_k3, max_err=0.40)
    px_mc, ry_mc, re_mc = extract_r22(l8_magic_cold)
    px_kh, ry_kh, re_kh = extract_r22(l8_k3_hot)

    if px_m:
        ax1.errorbar(px_m, ry_m, yerr=re_m, fmt="o-", color="#005f73", lw=1.5, ms=5.5, capsize=3, label=r"$L=6$ magic $w^*=2/3$")
    if px_k:
        ax1.errorbar(px_k, ry_k, yerr=re_k, fmt="s--", color="#ca6702", lw=1.5, ms=5.5, capsize=3, label=r"$L=6$ pure $K_3$")
    if px_mc:
        ax1.errorbar(px_mc, ry_mc, yerr=re_mc, fmt="D-", color="#0a9396", lw=1.5, ms=6.0, capsize=3, label=r"$L=8$ magic $w^*=2/3$ (cold)")
    if px_kh:
        ax1.errorbar(px_kh, ry_kh, yerr=re_kh, fmt="^--", color="#ae2012", lw=1.4, ms=6.0, capsize=3, label=r"$L=8$ pure $K_3$ (hot)")
    ax1.axhline(tree["R_tree_2x2"], color="#444444", ls=":", lw=1.2, label=r"Tree $L=8$ ($1.2587$)")
    ax1.axhline(np.sqrt(3) / 2.0, color="#6a040f", ls="-.", lw=1.2, label=r"Area-law $\mathrm{SO}(4)$ ($\sqrt{3}/2=0.8660$)")
    ax1.set_xlabel(r"Mean triangular plaquette $\langle P_{K_3} \rangle$")
    ax1.set_ylabel(r"Creutz anisotropy ratio $R_{\mathrm{iso}}(2,2) = \chi_{60}/\chi_\perp$")
    ax1.set_title(r"(a) Confining-to-weak-coupling crossover of $R_{\mathrm{iso}}(2,2)$")
    ax1.set_xlim(0.32, 0.83)
    ax1.set_ylim(0.65, 1.42)
    ax1.legend(loc="lower right", frameon=True, framealpha=0.92, fontsize=7.6)

    # Panel (b): Wrap-free L=8 3x3 Creutz ratio chi_perp(3,3) > 0 vs beta + hot-start sector trapping diagnostic
    for chains, label, fmt, col in [
        (l8_magic_cold, r"$L=8$ magic $w^*=2/3$ (cold eq.)", "D-", "#005f73"),
        (l8_k3_hot, r"$L=8$ pure $K_3$ (hot eq.)", "^--", "#ca6702"),
        (l8_magic_hot, r"$L=8$ magic $w^*=2/3$ (hot; trapped at $\beta=1.9$)", "o:", "#ae2012"),
    ]:
        bx, cy, ce = [], [], []
        for c in chains:
            chi = c.get("chi_orth_33")
            if chi is not None and np.isfinite(chi[0]):
                bx.append(c["beta"])
                cy.append(chi[0])
                ce.append(chi[1])
        if bx:
            ax2.errorbar(bx, cy, yerr=ce, fmt=fmt, color=col, lw=1.5, ms=5.8, capsize=3, label=label)
    ax2.annotate(r"Trapped hot sector" + "\n" + r"($\Delta P_{K_3} = -4.9\sigma$)",
                 xy=(1.9, 0.0879), xytext=(2.02, 0.072),
                 arrowprops=dict(arrowstyle="->", color="#ae2012", lw=1.1),
                 fontsize=7.8, color="#ae2012",
                 bbox=dict(boxstyle="round,pad=0.2", fc="#fff3f3", ec="#ae2012", lw=0.7))
    ax2.axhline(0.0, color="#333333", lw=0.9, ls=":")
    ax2.set_xlabel(r"Gauge coupling $\beta$ ($L=8$, $V=2{,}048$, $24{,}576$ $\mathrm{SU}(3)$ links)")
    ax2.set_ylabel(r"Wrap-free $3\times 3$ Creutz ratio $\chi_\perp(3,3)$")
    ax2.set_title(r"(b) Wrap-free $L=8$ $\chi_\perp(3,3) > 0$ & hot/cold control")
    ax2.set_ylim(-0.005, 0.118)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=7.5)

    fig.tight_layout()
    fig.savefig(FIGS / "fig3_confining_crossover_and_l8_qmc.pdf", bbox_inches="tight")
    plt.close(fig)


def main():
    ctx = vzf.build_complex_and_signed_wf4()
    make_fig1(ctx)
    make_fig2()
    if (ROOT / "artifacts" / "cycle11_qmc_results.json").exists():
        make_fig3()
    print("Generated Cycle #11 figures in figs/.")


if __name__ == "__main__":
    main()
