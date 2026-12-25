/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib
import MathlibExt.Analysis.Scattering.ConformalMukhometovStability3D
import MathlibExt.Analysis.Scattering.ConformalMukhometovStabilityWitness3D

set_option autoImplicit false
@[expose] public section

noncomputable section
namespace MukhometovConformalGlobalStability3DChallenge
open MeasureTheory Metric Set Real
open scoped BigOperators RealInnerProductSpace

abbrev Ed (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Phase (d : ℕ) := Ed d × Ed d
abbrev AnisoMatR (d : ℕ) := Ed d → Matrix (Fin d) (Fin d) ℝ

def openCube (d : ℕ) (L : ℝ) : Set (Ed d) := {x | ∀ i, |x i| < L / 2}
noncomputable def bowlFactor (ε : ℝ) (x : Ed 3) : ℝ := ε * ‖x‖ ^ 2
noncomputable def expConformalMetric {d : ℕ} (μ : Ed d → ℝ) : AnisoMatR d :=
  fun x => Real.exp (2 * μ x) • (1 : Matrix (Fin d) (Fin d) ℝ)
noncomputable def riemSpeed {d : ℕ} (g : AnisoMatR d) (x v : Ed d) : ℝ :=
  Real.sqrt (dotProduct v.ofLp ((g x).mulVec v.ofLp))
noncomputable def riemCurveLen {d : ℕ} (g : AnisoMatR d) (γ : ℝ → Ed d) (a b : ℝ) : ℝ :=
  ∫ t in a..b, riemSpeed g (γ t) (deriv γ t)
def AdmissibleCurve {d : ℕ} (Ω : Set (Ed d)) (p q : Ed d) (γ : ℝ → Ed d) : Prop :=
  γ 0 = p ∧ γ 1 = q ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Ω) ∧ ContDiff ℝ 1 γ
noncomputable def riemDist {d : ℕ} (Ω : Set (Ed d)) (g : AnisoMatR d) (p q : Ed d) : ℝ :=
  sInf ((fun γ => riemCurveLen g γ 0 1) '' {γ | AdmissibleCurve Ω p q γ})

noncomputable def conformalSpray {d : ℕ} (μ : Ed d → ℝ) (q : Phase d) : Phase d :=
  (q.2, (-2 * fderiv ℝ μ q.1 q.2) • q.2 + (‖q.2‖ ^ 2) • gradient μ q.1)
noncomputable def conformalEnergy {d : ℕ} (μ : Ed d → ℝ) (q : Phase d) : ℝ :=
  Real.exp (2 * μ q.1) * ‖q.2‖ ^ 2
noncomputable def spaceBump {d : ℕ} {R : ℝ} (hR : 0 < R) : ContDiffBump (0 : Ed d) :=
  ⟨R, R + 1, hR, by linarith⟩
noncomputable def energyBump : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
noncomputable def cutoffField {d : ℕ} (μ : Ed d → ℝ) {R : ℝ} (hR : 0 < R) (q : Phase d) : Phase d :=
  (spaceBump hR q.1 * energyBump (conformalEnergy μ q)) • conformalSpray μ q
noncomputable def conformalFlow {d : ℕ} (μ : Ed d → ℝ) {R : ℝ} (hR : 0 < R) (t : ℝ) (q : Phase d) : Phase d :=
  Classical.epsilon (fun γ : ℝ → Phase d => γ 0 = q ∧ ∀ s, HasDerivAt γ (cutoffField μ hR (γ s)) s) t

noncomputable def faceSign (s : Bool) : ℝ := if s then 1 else -1
def openFace {d : ℕ} (L : ℝ) (i : Fin d) (s : Bool) : Set (Ed d) :=
  {x | x i = faceSign s * L / 2 ∧ ∀ j, j ≠ i → |x j| < L / 2}
noncomputable def facePoint {d : ℕ} (L : ℝ) (i : Fin d) (s : Bool) (z : Ed d) : Ed d :=
  z + (faceSign s * L / 2 - z i) • EuclideanSpace.single i 1
noncomputable def faceTime {d : ℕ} (L : ℝ) (i : Fin d) (s : Bool) (z : Ed d) : ℝ :=
  L / 2 - faceSign s * z i
noncomputable def liouvilleWeight (d : ℕ) (μ : Ed d → ℝ) (x : Ed d) : ℝ := Real.exp (2 * d * μ x)
def faceSlab {d : ℕ} (μ : Ed d → ℝ) (L a b : ℝ) (i : Fin d) (s : Bool) : Set (Phase d) :=
  {p | facePoint L i s p.1 ∈ openFace L i s ∧ faceSign s * p.2 i < 0 ∧
    conformalEnergy μ (facePoint L i s p.1, p.2) ∈ Icc a b ∧ faceTime L i s p.1 ∈ Ioo 0 1}
noncomputable def santaloMeasure {d : ℕ} (μ : Ed d → ℝ) (L a b : ℝ) : Measure (Phase d) :=
  ∑ i : Fin d, ∑ s : Bool,
    ((volume.restrict (faceSlab μ L a b i s)).withDensity
      (fun p : Phase d => ENNReal.ofReal (liouvilleWeight d μ (facePoint L i s p.1) * |p.2 i|))).map
      (fun p : Phase d => (facePoint L i s p.1, p.2))
noncomputable def bandConst (d : ℕ) : ENNReal :=
  ENNReal.ofReal (Real.sqrt (5 / 4) ^ d - Real.sqrt (3 / 4) ^ d) * volume (ball (0 : Ed d) 1)
noncomputable def santaloMass (μ : Ed 3 → ℝ) (L : ℝ) : ℝ :=
  ((bandConst 3)⁻¹ * santaloMeasure μ L (3 / 4) (5 / 4) univ).toReal

def IsNonTrapping {d : ℕ} (μ : Ed d → ℝ) {R : ℝ} (hR : 0 < R) (L T : ℝ) : Prop :=
  ∀ q : Phase d, q.1 ∈ closure (openCube d L) → conformalEnergy μ q = 1 →
    ∃ t ∈ Icc 0 T, (conformalFlow μ hR t q).1 ∉ openCube d L
def IsInflowChord {d : ℕ} (μ : Ed d → ℝ) {R : ℝ} (hR : 0 < R) (L τ : ℝ) (q : Phase d) : Prop :=
  q.1 ∈ frontier (openCube d L) ∧ conformalEnergy μ q ∈ Icc (3 / 4 : ℝ) (5 / 4) ∧ 0 ≤ τ ∧
    (∀ t ∈ Ioo 0 τ, (conformalFlow μ hR t q).1 ∈ openCube d L) ∧
    (conformalFlow μ hR τ q).1 ∈ frontier (openCube d L)
noncomputable def geodesicChord {d : ℕ} (μ : Ed d → ℝ) {R : ℝ} (hR : 0 < R) (τ : ℝ) (q : Phase d) : ℝ → Ed d :=
  fun s => (conformalFlow μ hR (τ * s) q).1
def IsCalibration {d : ℕ} (μ : Ed d → ℝ) (Ω : Set (Ed d)) (u : Ed d → ℝ) : Prop :=
  ContDiff ℝ 1 u ∧ ∀ x ∈ Ω, ‖fderiv ℝ u x‖ ≤ Real.exp (μ x)
def ChordsCalibrated {d : ℕ} (μ : Ed d → ℝ) {R : ℝ} (hR : 0 < R) (L : ℝ) : Prop :=
  ∀ τ : ℝ, ∀ q : Phase d, IsInflowChord μ hR L τ q →
    ∃ u : Ed d → ℝ, IsCalibration μ (closure (openCube d L)) u ∧
      riemCurveLen (expConformalMetric μ) (geodesicChord μ hR τ q) 0 1 ≤
        u (conformalFlow μ hR τ q).1 - u q.1

section FlowBridge

private lemma conformalFlow_eq {d : ℕ} {μ : Ed d → ℝ}
    (hμ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) μ) {R : ℝ} (hR : 0 < R) (t : ℝ) (q : Phase d) :
    conformalFlow μ hR t q =
      MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.conformalGeodesicFlow hμ hR t q := by
  have hex : ∃ γ : ℝ → Phase d, γ 0 = q ∧ ∀ s, HasDerivAt γ (cutoffField μ hR (γ s)) s :=
    ⟨fun s => MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.conformalGeodesicFlow hμ hR s q,
      MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.conformalGeodesicFlow_zero hμ hR q,
      fun s => MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.conformalGeodesicFlow_hasDerivAt hμ hR q s⟩
  have hspec := Classical.epsilon_spec hex
  exact MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.odeGlobalFlow_unique
    (MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.cutoffField_bounds hμ hR).choose_spec.choose_spec.1
    (MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.cutoffField_bounds hμ hR).choose_spec.choose_spec.2
    hspec.1 hspec.2 t

private lemma toExtNonTrapping {d : ℕ} {μ : Ed d → ℝ}
    (hμ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) μ) {R L T : ℝ} (hR : 0 < R)
    (hNT : IsNonTrapping μ hR L T) :
    MathlibExt.Analysis.Scattering.ConformalExitTime3D.IsNonTrapping hμ hR L T := by
  intro q hq hE
  obtain ⟨t, ht, hout⟩ := hNT q hq hE
  exact ⟨t, ht, by rwa [← conformalFlow_eq hμ hR t q]⟩

private lemma toExtChordsCalibrated {d : ℕ} {μ : Ed d → ℝ}
    (hμ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) μ) {R L : ℝ} (hR : 0 < R)
    (hcal : ChordsCalibrated μ hR L) :
    MathlibExt.Analysis.Scattering.ConformalChordCalibration3D.ChordsCalibrated hμ hR L := by
  intro τ q hq
  have hq' : IsInflowChord μ hR L τ q :=
    ⟨hq.start, hq.energy, hq.nonneg,
      fun t ht => by rw [conformalFlow_eq hμ hR t q]; exact hq.inside t ht,
      by rw [conformalFlow_eq hμ hR τ q]; exact hq.exit⟩
  obtain ⟨u, hu, hlen⟩ := hcal τ q hq'
  have hch : geodesicChord μ hR τ q =
      MathlibExt.Analysis.Scattering.ConformalMukhometov3D.geodesicChord hμ hR τ q := by
    funext s; exact congrArg Prod.fst (conformalFlow_eq hμ hR (τ * s) q)
  rw [hch, conformalFlow_eq hμ hR τ q] at hlen
  exact ⟨u, hu, hlen⟩

end FlowBridge

theorem mukhometov_conformal_stability_3d_simple {μ₁ μ₂ : Ed 3 → ℝ}
    (hμ₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) μ₁) (hμ₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) μ₂)
    {R : ℝ} (hR : 0 < R) {L : ℝ} (hL : 0 < L) (hLR : Real.sqrt 3 * (L / 2) ≤ R) {T₁ T₂ : ℝ}
    (hNT₁ : IsNonTrapping μ₁ hR L T₁) (hNT₂ : IsNonTrapping μ₂ hR L T₂)
    (hcal₁ : ChordsCalibrated μ₁ hR L) (hcal₂ : ChordsCalibrated μ₂ hR L)
    {η : ℝ} (hη : 0 ≤ η)
    (hdist : ∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
      |riemDist (closure (openCube 3 L)) (expConformalMetric μ₁) p p' -
        riemDist (closure (openCube 3 L)) (expConformalMetric μ₂) p p'| ≤ η) :
    ∫ x in openCube 3 L, (Real.exp (μ₁ x) + Real.exp (μ₂ x)) *
        (Real.exp (μ₁ x) - Real.exp (μ₂ x)) ^ 2 ≤
      2 / Real.sqrt 3 * η * (santaloMass μ₁ L + santaloMass μ₂ L) :=
  MathlibExt.Analysis.Scattering.ConformalMukhometovStability3D.mukhometov_conformal_stability_3D_simple
    hμ₁ hμ₂ hR hL hLR (toExtNonTrapping hμ₁ hR hNT₁) (toExtNonTrapping hμ₂ hR hNT₂)
    (toExtChordsCalibrated hμ₁ hR hcal₁) (toExtChordsCalibrated hμ₂ hR hcal₂) hη hdist

theorem mukhometov_conformal_stability_3d_simple_l3 {μ₁ μ₂ : Ed 3 → ℝ}
    (hμ₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) μ₁) (hμ₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) μ₂)
    {R : ℝ} (hR : 0 < R) {L : ℝ} (hL : 0 < L) (hLR : Real.sqrt 3 * (L / 2) ≤ R) {T₁ T₂ : ℝ}
    (hNT₁ : IsNonTrapping μ₁ hR L T₁) (hNT₂ : IsNonTrapping μ₂ hR L T₂)
    (hcal₁ : ChordsCalibrated μ₁ hR L) (hcal₂ : ChordsCalibrated μ₂ hR L)
    {η : ℝ} (hη : 0 ≤ η)
    (hdist : ∀ p ∈ frontier (openCube 3 L), ∀ p' ∈ frontier (openCube 3 L),
      |riemDist (closure (openCube 3 L)) (expConformalMetric μ₁) p p' -
        riemDist (closure (openCube 3 L)) (expConformalMetric μ₂) p p'| ≤ η) :
    ∫ x in openCube 3 L, |Real.exp (μ₁ x) - Real.exp (μ₂ x)| ^ 3 ≤
      2 / Real.sqrt 3 * η * (santaloMass μ₁ L + santaloMass μ₂ L) :=
  MathlibExt.Analysis.Scattering.ConformalMukhometovStability3D.mukhometov_conformal_stability_3D_simple_L3
    hμ₁ hμ₂ hR hL hLR (toExtNonTrapping hμ₁ hR hNT₁) (toExtNonTrapping hμ₂ hR hNT₂)
    (toExtChordsCalibrated hμ₁ hR hcal₁) (toExtChordsCalibrated hμ₂ hR hcal₂) hη hdist

theorem mukhometov_conformal_stability_3d_flat_vs_bowl :
    (∃ η : ℝ, 0 ≤ η ∧ ∀ p ∈ frontier (openCube 3 1), ∀ p' ∈ frontier (openCube 3 1),
      |riemDist (closure (openCube 3 1)) (expConformalMetric (bowlFactor 0)) p p' -
        riemDist (closure (openCube 3 1)) (expConformalMetric (bowlFactor (1 / 200000))) p p'| ≤ η) ∧
    (∀ {η : ℝ}, 0 ≤ η →
      (∀ p ∈ frontier (openCube 3 1), ∀ p' ∈ frontier (openCube 3 1),
        |riemDist (closure (openCube 3 1)) (expConformalMetric (bowlFactor 0)) p p' -
          riemDist (closure (openCube 3 1)) (expConformalMetric (bowlFactor (1 / 200000))) p p'| ≤ η) →
      ∫ x in openCube 3 1, (Real.exp (bowlFactor 0 x) + Real.exp (bowlFactor (1 / 200000) x)) *
          (Real.exp (bowlFactor 0 x) - Real.exp (bowlFactor (1 / 200000) x)) ^ 2 ≤
        2 / Real.sqrt 3 * η *
          (santaloMass (bowlFactor 0) 1 + santaloMass (bowlFactor (1 / 200000)) 1)) :=
  ⟨MathlibExt.Analysis.Scattering.ConformalMukhometovStabilityWitness3D.exists_dist_bound
      (MathlibExt.Analysis.Scattering.ConformalMukhometov3D.contDiff_bowlFactor 0).continuous
      (MathlibExt.Analysis.Scattering.ConformalMukhometov3D.contDiff_bowlFactor (1 / 200000)).continuous
      one_pos,
   fun hη hdist =>
     MathlibExt.Analysis.Scattering.ConformalMukhometovStabilityWitness3D.mukhometov_conformal_stability_3D_flat_vs_bowl
       hη hdist⟩

end MukhometovConformalGlobalStability3DChallenge
end
