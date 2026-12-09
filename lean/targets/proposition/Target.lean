import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker

open Matrix
open scoped BigOperators ComplexOrder CStarAlgebra Kronecker MatrixOrder

/-- Positive semidefinite matrices of trace one. -/
def CKBTraceCMIDensity (n : Type) [Fintype n] [DecidableEq n] :=
  {ρ : CStarMatrix n n ℂ // 0 ≤ ρ ∧ Matrix.trace ρ = 1}

/-- The unnormalized trace norm, the trace of the positive square root of XᴴX. -/
noncomputable def ckbTraceNorm {n : Type} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) : ℝ :=
  RCLike.re (CFC.sqrt (Xᴴ * X)).trace

def ckbTraceLeft {a b : Type} [Fintype a]
    (X : Matrix (a × b) (a × b) ℂ) : Matrix b b ℂ :=
  fun i j => ∑ k, X (k, i) (k, j)

def ckbTraceRight {a b : Type} [Fintype b]
    (X : Matrix (a × b) (a × b) ℂ) : Matrix a a ℂ :=
  fun i j => ∑ k, X (i, k) (j, k)

/-- The channel action in a finite Kraus representation. -/
def ckbKrausAction {a b ι : Type} [Fintype a] [Fintype ι]
    (K : ι → Matrix b a ℂ) (X : Matrix a a ℂ) : Matrix b b ℂ :=
  ∑ i, K i * X * (K i)ᴴ

/-- The local contraction coefficient in equation (47), on distinct density states. -/
noncomputable def ckbLocalTraceContraction {n n' : ℕ} {ι : Type} [Fintype ι]
    (K : ι → Matrix (Fin n') (Fin n) ℂ) : ℝ :=
  sSup {r : ℝ | ∃ ρ σ : CKBTraceCMIDensity (Fin n), ρ ≠ σ ∧
    r = ckbTraceNorm (ckbKrausAction K (CStarMatrix.ofMatrix.symm ρ.1) -
      ckbKrausAction K (CStarMatrix.ofMatrix.symm σ.1)) /
      ckbTraceNorm (CStarMatrix.ofMatrix.symm ρ.1 - CStarMatrix.ofMatrix.symm σ.1)}

/-- Definition 2, equation (36), with product indices grouped as (A × B) × C. -/
noncomputable def ckbTraceCMI {a b c : ℕ}
    (ρ : Matrix ((Fin a × Fin b) × Fin c) ((Fin a × Fin b) × Fin c) ℂ) : ℝ :=
  let ρAB := ckbTraceRight ρ
  let ρA := ckbTraceRight ρAB
  let ρB := ckbTraceLeft ρAB
  let toABC := fun p : Fin a × (Fin b × Fin c) => ((p.1, p.2.1), p.2.2)
  let fromABC := fun p : (Fin a × Fin b) × Fin c => (p.1.1, (p.1.2, p.2))
  let ρBC := ckbTraceLeft (ρ.submatrix toABC toABC)
  ckbTraceNorm (ρ - (ρA ⊗ₖ ρBC).submatrix fromABC fromABC) -
    ckbTraceNorm (ρAB - ρA ⊗ₖ ρB)

/-- Chen, Kato and Brandão's Conjecture III.2, equations (47) and (48). -/
def wishpool_target_prop : Prop :=
  ∀ (c c' : ℕ) (ι : Type) [Fintype ι] (K : ι → Matrix (Fin c') (Fin c) ℂ),
    (∑ i, (K i)ᴴ * K i) = 1 → ckbLocalTraceContraction K < 1 →
      ∃ η : ℝ, η < 1 ∧ ∀ (a b : ℕ) (ρ : CKBTraceCMIDensity ((Fin a × Fin b) × Fin c)),
        let liftK := fun i => (1 : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ) ⊗ₖ K i
        ckbTraceCMI (ckbKrausAction liftK (CStarMatrix.ofMatrix.symm ρ.1)) ≤
          η * ckbTraceCMI (CStarMatrix.ofMatrix.symm ρ.1)
