# Global Sup-Norm Stability of 3D Mukhometov Conformal Boundary Rigidity (Lean 4.36.0)

Standalone, axiom-clean Lean 4.36.0 + Mathlib formalization of **global sup-norm stability for Mukhometov conformal boundary rigidity on the 3D cube** (zero closeness assumption between metrics, zero derivatives of boundary distance data, adapting Croke 1991, *J. Differential Geom.* 33):

1. **`mukhometov_conformal_stability_3d_simple`** — `∫_{Q_L} (e^{μ₁} + e^{μ₂})(e^{μ₁} - e^{μ₂})² ≤ (2 / √3) · η · (santaloMass μ₁ L + santaloMass μ₂ L)`.
2. **`mukhometov_conformal_stability_3d_simple_l3`** — Global `L³` stability corollary `∫_{Q_L} |e^{μ₁} - e^{μ₂}|³ ≤ (2 / √3) · η · (santaloMass μ₁ L + santaloMass μ₂ L)`.
3. **`mukhometov_conformal_stability_3d_flat_vs_bowl`** — Unconditional concrete curved witness (flat vs curved bowl `μ(x) = ‖x‖² / 200000` on the unit cube `Q₁`, zero assumed non-trapping or calibration) plus existence of a finite boundary-distance discrepancy bound `η ≥ 0`.

## Verification

```bash
python3 check.py
lake build Palomar.Challenge
```
