module

public import HereditaryEKR.SpecGate
public import HereditaryEKR.WalshTrace
public import HereditaryEKR.AuxDownset
public import HereditaryEKR.MainResults
public import HereditaryEKR.LocalObstruction
public import HereditaryEKR.BoolCollisions
public import HereditaryEKR.FiveCycle

@[expose] public section

/-!
# Main Theorem Assembly (`SpecGate` ← All Paper Sections)

Exports every numbered theorem, lemma, corollary, and proposition of
*A universal linear threshold for hereditary Erdős–Ko–Rado theorems*,
together with the unified bundle `all_results`.
-/

namespace HereditaryEKR.MainTheorem

open HereditaryEKR.SpecGate

universe u

theorem lemma2_1 : Lemma2_1_TraceStmt.{u} :=
  HereditaryEKR.WalshTrace.lemma2_1_trace.{u}

theorem lemma3_1 : Lemma3_1_GateStmt.{u} :=
  HereditaryEKR.AuxDownset.lemma3_1_gate.{u}

theorem lemma3_2 : Lemma3_2_DiscountStmt :=
  HereditaryEKR.AuxDownset.lemma3_2_discount

theorem theorem1_1 : Theorem1_1_MainStmt.{u} :=
  HereditaryEKR.MainResults.theorem1_1_main.{u}

theorem corollary1_2 : Corollary1_2_GraphStmt.{u} :=
  HereditaryEKR.MainResults.corollary1_2_graph.{u}

theorem corollary3_3 : Corollary3_3_TruncationStmt.{u} :=
  HereditaryEKR.MainResults.corollary3_3_truncation.{u}

theorem corollary3_4 : Corollary3_4_HiltonMilnerStmt.{u} :=
  HereditaryEKR.MainResults.corollary3_4_hiltonMilner.{u}

theorem proposition4_1 : Proposition4_1_LocalObstructionStmt :=
  HereditaryEKR.LocalObstruction.proposition4_1_localObstruction

theorem proposition4_2 : Proposition4_2_CollisionsStmt.{u} :=
  HereditaryEKR.BoolCollisions.proposition4_2_collisions.{u}

theorem proposition4_3 : Proposition4_3_BooleanStmt.{u} :=
  HereditaryEKR.BoolCollisions.proposition4_3_boolean.{u}

theorem proposition5_1 : Proposition5_1_FiveCycleStmt :=
  HereditaryEKR.FiveCycle.proposition5_1_fiveCycle

/-- Combined conjunction of all 11 numbered results in the manuscript. -/
def AllResultsStmt : Prop :=
  Lemma2_1_TraceStmt.{u} ∧
  Lemma3_1_GateStmt.{u} ∧
  Lemma3_2_DiscountStmt ∧
  Theorem1_1_MainStmt.{u} ∧
  Corollary1_2_GraphStmt.{u} ∧
  Corollary3_3_TruncationStmt.{u} ∧
  Corollary3_4_HiltonMilnerStmt.{u} ∧
  Proposition4_1_LocalObstructionStmt ∧
  Proposition4_2_CollisionsStmt.{u} ∧
  Proposition4_3_BooleanStmt.{u} ∧
  Proposition5_1_FiveCycleStmt

/-- Complete formal verification of all 11 numbered results in the manuscript. -/
theorem all_results : AllResultsStmt.{u} :=
  ⟨lemma2_1.{u}, lemma3_1.{u}, lemma3_2, theorem1_1.{u}, corollary1_2.{u},
   corollary3_3.{u}, corollary3_4.{u}, proposition4_1, proposition4_2.{u},
   proposition4_3.{u}, proposition5_1⟩

end HereditaryEKR.MainTheorem
