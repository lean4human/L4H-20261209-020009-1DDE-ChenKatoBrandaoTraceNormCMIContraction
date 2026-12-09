-- trureturing-ref: 63185f022feaf2e0fd83ec4ad53ca657f4ea77f2
import Target
import D5.S3.Quantum.Information.ChenKatoBrandaoTraceNormCMIRefutation

open Matrix
open D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf.MatrixMap
open D5.S3.Quantum.Information.ChenKatoBrandaoTraceNormCMIRefutation

private theorem ckbKrausAction_eq {a b ι : Type} [Fintype a] [DecidableEq a] [Fintype ι]
    (K : ι → Matrix b a ℂ) (X : Matrix a a ℂ) :
    ckbKrausAction K X = of_kraus K K X := by
  simp only [ckbKrausAction, of_kraus, LinearMap.sum_apply, LinearMap.coe_mk, AddHom.coe_mk]

private theorem ckbTraceNorm_eq {n : Type} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) :
    ckbTraceNorm X = D5.S3.Quantum.Foundation.FiniteTraceDistance.traceNorm X :=
  rfl

private theorem ckbTraceCMI_eq {a b c : ℕ}
    (ρ : Matrix ((Fin a × Fin b) × Fin c) ((Fin a × Fin b) × Fin c) ℂ) :
    ckbTraceCMI ρ = I1 ρ :=
  rfl

private theorem ckbLocalTraceContraction_eq {c c' : ℕ} {ι : Type} [Fintype ι]
    (K : ι → Matrix (Fin c') (Fin c) ℂ) :
    ckbLocalTraceContraction K = localContraction K := by
  simp only [ckbLocalTraceContraction, localContraction, ckbKrausAction_eq, ckbTraceNorm_eq] <;> rfl

private theorem ckbClaim_iff : wishpool_target_prop ↔ claim := by
  simp only [wishpool_target_prop, claim, ckbLocalTraceContraction_eq,
    ckbKrausAction_eq, ckbTraceCMI_eq] <;> rfl

theorem wishpool_disproof : ¬ wishpool_target_prop :=
  fun h => result (ckbClaim_iff.mp h)
