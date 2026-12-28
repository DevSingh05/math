import Bridge
namespace Passage
open Real

/-- Inferred from exact brackets. This criterion is for the chosen cost
inequality. It is sufficient for a genuine strict fit. -/
def inferred (H s : ℝ) : ℝ := 4 - 3*s^2 - 4*H*s + 4*H^2*s^2

theorem law (H s : ℝ) (ph : 0 < H) (hs : 0 < s)
    (small : H < 1/2) (b : 2*s*H < 1) (v : 3*s^2 < 4) :
    (Proposed H s ↔ 0 < inferred H s) ∧ (0 < inferred H s → Works H s) := by
  let A := √(1-H^2)
  have t : 0 < 1-H^2 := by nlinarith
  have pa : 0 < A := Real.sqrt_pos_of_pos t
  have sq : A^2=1-H^2 := Real.sq_sqrt t.le
  have c : A^2+H^2=1 := by linarith
  have sl : 3*H^2 < A^2 := by nlinarith
  have identity : inferred H s = (2-s*H)^2-3*(s*A)^2 := by
    unfold inferred
    rw [mul_pow s A, sq]
    ring
  have ok : 0 < inferred H s → Proposed H s ∧ Works H s := by
    intro h
    exact accept c pa hs sl b v (by linarith)
  refine ⟨⟨?_, fun w => (ok w).1⟩,fun w => (ok w).2⟩
  intro pos
  by_contra neg
  exact reject c pa hs ph (by linarith) pos

theorem pair_0 : (Proposed (23645125867470848/73997333994393377) (51/50) ∧ Works (23645125867470848/73997333994393377) (51/50)) ∧
    ¬Proposed (92363775016960/289052086259681) (51/50) := by
  have a := law (23645125867470848/73997333994393377) (51/50) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b := law (92363775016960/289052086259681) (51/50) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p : 0 < inferred (23645125867470848/73997333994393377) (51/50) := by norm_num [inferred]
  refine ⟨⟨a.1.mpr p,a.2 p⟩,?_⟩
  rw [b.1]
  norm_num [inferred]

theorem pair_1 : (Proposed (17768696852250624/73152990685715665) (26/25) ∧ Works (17768696852250624/73152990685715665) (26/25)) ∧
    ¬Proposed (4442174347280384/18288247687977305) (26/25) := by
  have a := law (17768696852250624/73152990685715665) (26/25) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b := law (4442174347280384/18288247687977305) (26/25) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p : 0 < inferred (17768696852250624/73152990685715665) (26/25) := by norm_num [inferred]
  refine ⟨⟨a.1.mpr p,a.2 p⟩,?_⟩
  rw [b.1]
  norm_num [inferred]

theorem pair_2 : (Proposed (837947985231872/4542577161124097) (53/50) ∧ Works (837947985231872/4542577161124097) (53/50)) ∧
    ¬Proposed (13407168300580864/72681234627931145) (53/50) := by
  have a := law (837947985231872/4542577161124097) (53/50) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b := law (13407168300580864/72681234627931145) (53/50) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p : 0 < inferred (837947985231872/4542577161124097) (53/50) := by norm_num [inferred]
  refine ⟨⟨a.1.mpr p,a.2 p⟩,?_⟩
  rw [b.1]
  norm_num [inferred]

theorem pair_3 : (Proposed (2458848107429888/18098302698847913) (27/25) ∧ Works (2458848107429888/18098302698847913) (27/25)) ∧
    ¬Proposed (9835392966590464/72393210832031345) (27/25) := by
  have a := law (2458848107429888/18098302698847913) (27/25) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b := law (9835392966590464/72393210832031345) (27/25) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p : 0 < inferred (2458848107429888/18098302698847913) (27/25) := by norm_num [inferred]
  refine ⟨⟨a.1.mpr p,a.2 p⟩,?_⟩
  rw [b.1]
  norm_num [inferred]

theorem pair_4 : (Proposed (6771119558230016/72216661450197185) (11/10) ∧ Works (6771119558230016/72216661450197185) (11/10)) ∧
    ¬Proposed (1692780023775232/18054165368855393) (11/10) := by
  have a := law (6771119558230016/72216661450197185) (11/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b := law (1692780023775232/18054165368855393) (11/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p : 0 < inferred (6771119558230016/72216661450197185) (11/10) := by norm_num [inferred]
  refine ⟨⟨a.1.mpr p,a.2 p⟩,?_⟩
  rw [b.1]
  norm_num [inferred]

theorem pair_5 : (Proposed (4068923704082432/72115034687767457) (28/25) ∧ Works (4068923704082432/72115034687767457) (28/25)) ∧
    ¬Proposed (1017231060238336/18028758675731345) (28/25) := by
  have a := law (4068923704082432/72115034687767457) (28/25) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b := law (1017231060238336/18028758675731345) (28/25) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p : 0 < inferred (4068923704082432/72115034687767457) (28/25) := by norm_num [inferred]
  refine ⟨⟨a.1.mpr p,a.2 p⟩,?_⟩
  rw [b.1]
  norm_num [inferred]

theorem pair_6 : (Proposed (410507873878016/18016737148688105) (57/50) ∧ Works (410507873878016/18016737148688105) (57/50)) ∧
    ¬Proposed (1642032032382976/72066948600869465) (57/50) := by
  have a := law (410507873878016/18016737148688105) (57/50) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b := law (1642032032382976/72066948600869465) (57/50) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p : 0 < inferred (410507873878016/18016737148688105) (57/50) := by norm_num [inferred]
  refine ⟨⟨a.1.mpr p,a.2 p⟩,?_⟩
  rw [b.1]
  norm_num [inferred]

theorem pair_7 : (Proposed (1609645428834304/4647426711311345) (253653/250000) ∧ Works (1609645428834304/4647426711311345) (253653/250000)) ∧
    ¬Proposed (25754327398219776/74358827476923865) (253653/250000) := by
  have a := law (1609645428834304/4647426711311345) (253653/250000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b := law (25754327398219776/74358827476923865) (253653/250000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p : 0 < inferred (1609645428834304/4647426711311345) (253653/250000) := by norm_num [inferred]
  refine ⟨⟨a.1.mpr p,a.2 p⟩,?_⟩
  rw [b.1]
  norm_num [inferred]

theorem pair_8 : (Proposed (5107631748284416/18376440878844905) (103/100) ∧ Works (5107631748284416/18376440878844905) (103/100)) ∧
    ¬Proposed (20430527530008576/73505763591489265) (103/100) := by
  have a := law (5107631748284416/18376440878844905) (103/100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b := law (20430527530008576/73505763591489265) (103/100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p : 0 < inferred (5107631748284416/18376440878844905) (103/100) := by norm_num [inferred]
  refine ⟨⟨a.1.mpr p,a.2 p⟩,?_⟩
  rw [b.1]
  norm_num [inferred]

theorem pair_9 : (Proposed (5381108153712640/72158056471306961) (111/100) ∧ Works (5381108153712640/72158056471306961) (111/100)) ∧
    ¬Proposed (84079823290368/1127469632677393) (111/100) := by
  have a := law (5381108153712640/72158056471306961) (111/100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b := law (84079823290368/1127469632677393) (111/100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p : 0 < inferred (5381108153712640/72158056471306961) (111/100) := by norm_num [inferred]
  refine ⟨⟨a.1.mpr p,a.2 p⟩,?_⟩
  rw [b.1]
  norm_num [inferred]

theorem thin : Works (1/3) (1014612/1000000) := by
  rw [show (1014612:ℝ)/1000000 = 253653/250000 by norm_num]
  have ok := (pair_7).1.2
  intro h x u v hh hi
  apply ok h x u v hh
  exact hi.trans (by norm_num)
#print axioms law
#print axioms thin
end Passage
