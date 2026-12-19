import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step36258 : Forces 14 118 11 [1,4,0,7,0,0,0,0,3,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa9a2394834518828c2),(2,p 0x6ca524aa689e314824418820c2),(2,p 0x294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step36259 : Forces 14 118 11 [1,4,10,7,0,0,0,0,3,0,9,6,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step36260 : Forces 14 118 11 [1,4,0,7,10,0,0,0,3,0,9,6,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step68735 : Forces 14 118 12 [1,4,0,7,0,10,0,0,3,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step68736 : Forces 14 118 12 [1,4,11,7,0,10,0,0,3,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step115098 : Forces 14 118 13 [1,4,0,7,11,10,0,0,3,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step115099 : Forces 14 118 13 [1,4,12,7,11,10,0,0,3,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step151291 : Forces 14 118 14 [1,4,0,7,11,10,12,0,3,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step151292 : Forces 14 118 14 [1,4,13,7,11,10,12,0,3,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step151293 : Forces 14 118 14 [1,4,0,7,11,10,12,13,3,0,9,6,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step151294 : Forces 14 118 14 [1,4,0,7,11,10,12,0,3,13,9,6,2] [] Required := by
  refine collision 3 6 9 12 28 ?_
  decide +kernel

theorem step115100 : Forces 14 118 13 [1,4,0,7,11,10,12,0,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step151291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151292⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151293⟩, True.intro⟩, step151294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115101 : Forces 14 118 13 [1,4,0,7,11,10,0,12,3,0,9,6,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step115102 : Forces 14 118 13 [1,4,0,7,11,10,0,0,3,12,9,6,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step68737 : Forces 14 118 12 [1,4,0,7,11,10,0,0,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step115098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115099⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115100⟩, step115101⟩, True.intro⟩, step115102⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115103 : Forces 14 118 13 [1,4,0,7,0,10,11,0,3,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step115104 : Forces 14 118 13 [1,4,12,7,0,10,11,0,3,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step151295 : Forces 14 118 14 [1,4,0,7,12,10,11,0,3,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step151296 : Forces 14 118 14 [1,4,13,7,12,10,11,0,3,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step168788 : Forces 14 118 15 [1,4,0,7,12,10,11,13,3,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step168789 : Forces 14 118 15 [1,4,14,7,12,10,11,13,3,0,9,6,2] [] Required := by
  refine collision 1 5 5 9 37 ?_
  decide +kernel

theorem step168790 : Forces 14 118 15 [1,4,0,7,12,10,11,13,3,14,9,6,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step151297 : Forces 14 118 14 [1,4,0,7,12,10,11,13,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step168788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168790⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151298 : Forces 14 118 14 [1,4,0,7,12,10,11,0,3,13,9,6,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step115105 : Forces 14 118 13 [1,4,0,7,12,10,11,0,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step151295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151296⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151297⟩, True.intro⟩, step151298⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115106 : Forces 14 118 13 [1,4,0,7,0,10,11,12,3,0,9,6,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step115107 : Forces 14 118 13 [1,4,0,7,0,10,11,0,3,12,9,6,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step68738 : Forces 14 118 12 [1,4,0,7,0,10,11,0,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step115103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115104⟩, True.intro⟩, step115105⟩, True.intro⟩, True.intro⟩, step115106⟩, True.intro⟩, step115107⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115108 : Forces 14 118 13 [1,4,0,7,0,10,0,11,3,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step115109 : Forces 14 118 13 [1,4,12,7,0,10,0,11,3,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step151299 : Forces 14 118 14 [1,4,0,7,12,10,0,11,3,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step151300 : Forces 14 118 14 [1,4,13,7,12,10,0,11,3,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step183495 : Forces 14 118 17 [1,4,0,7,12,10,13,11,3,0,9,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183496 : Forces 14 118 17 [1,4,16,7,12,10,13,11,3,0,9,6,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step183497 : Forces 14 118 17 [1,4,0,7,12,10,13,11,3,16,9,6,2] [] Required := by
  refine collision 5 8 8 12 34 ?_
  decide +kernel

theorem step177910 : Forces 14 118 16 [1,4,0,7,12,10,13,11,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step183495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183496⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183497⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168791 : Forces 14 118 15 [1,4,0,7,12,10,13,11,3,0,9,6,2] [] Required := by
  refine advance 10 12 ?_ step177910
  decide +kernel

theorem step151301 : Forces 14 118 14 [1,4,0,7,12,10,13,11,3,0,9,6,2] [] Required := by
  refine advance 7 9 ?_ step168791
  decide +kernel

theorem step151302 : Forces 14 118 14 [1,4,0,7,12,10,0,11,3,13,9,6,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step115110 : Forces 14 118 13 [1,4,0,7,12,10,0,11,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step151299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151300⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151301⟩, True.intro⟩, True.intro⟩, step151302⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151303 : Forces 14 118 14 [1,4,0,7,0,10,12,11,3,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step151304 : Forces 14 118 14 [1,4,13,7,0,10,12,11,3,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step151305 : Forces 14 118 14 [1,4,0,7,13,10,12,11,3,0,9,6,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step151306 : Forces 14 118 14 [1,4,0,7,0,10,12,11,3,13,9,6,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step115111 : Forces 14 118 13 [1,4,0,7,0,10,12,11,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step151303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151304⟩, True.intro⟩, step151305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151306⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115112 : Forces 14 118 13 [1,4,0,7,0,10,0,11,3,12,9,6,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step68739 : Forces 14 118 12 [1,4,0,7,0,10,0,11,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step115108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115109⟩, True.intro⟩, step115110⟩, True.intro⟩, step115111⟩, True.intro⟩, True.intro⟩, step115112⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68740 : Forces 14 118 12 [1,4,0,7,0,10,0,0,3,11,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step36261 : Forces 14 118 11 [1,4,0,7,0,10,0,0,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step68735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68736⟩, True.intro⟩, step68737⟩, True.intro⟩, step68738⟩, step68739⟩, True.intro⟩, step68740⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68741 : Forces 14 118 12 [1,4,0,7,0,0,10,0,3,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step68742 : Forces 14 118 12 [1,4,11,7,0,0,10,0,3,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step115113 : Forces 14 118 13 [1,4,0,7,11,0,10,0,3,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step115114 : Forces 14 118 13 [1,4,12,7,11,0,10,0,3,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step151307 : Forces 14 118 14 [1,4,0,7,11,12,10,0,3,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step151308 : Forces 14 118 14 [1,4,13,7,11,12,10,0,3,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step151309 : Forces 14 118 14 [1,4,0,7,11,12,10,13,3,0,9,6,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step151310 : Forces 14 118 14 [1,4,0,7,11,12,10,0,3,13,9,6,2] [] Required := by
  refine collision 3 6 9 13 30 ?_
  decide +kernel

theorem step115115 : Forces 14 118 13 [1,4,0,7,11,12,10,0,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step151307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151308⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151309⟩, True.intro⟩, step151310⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115116 : Forces 14 118 13 [1,4,0,7,11,0,10,12,3,0,9,6,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step115117 : Forces 14 118 13 [1,4,0,7,11,0,10,0,3,12,9,6,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step68743 : Forces 14 118 12 [1,4,0,7,11,0,10,0,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step115113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115114⟩, True.intro⟩, True.intro⟩, step115115⟩, True.intro⟩, step115116⟩, True.intro⟩, step115117⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115118 : Forces 14 118 13 [1,4,0,7,0,11,10,0,3,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step115119 : Forces 14 118 13 [1,4,12,7,0,11,10,0,3,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step151311 : Forces 14 118 14 [1,4,0,7,12,11,10,0,3,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step151312 : Forces 14 118 14 [1,4,13,7,12,11,10,0,3,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step151313 : Forces 14 118 14 [1,4,0,7,12,11,10,13,3,0,9,6,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step151314 : Forces 14 118 14 [1,4,0,7,12,11,10,0,3,13,9,6,2] [] Required := by
  refine collision 3 6 9 13 30 ?_
  decide +kernel

theorem step115120 : Forces 14 118 13 [1,4,0,7,12,11,10,0,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step151311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151312⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151313⟩, True.intro⟩, step151314⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115121 : Forces 14 118 13 [1,4,0,7,0,11,10,12,3,0,9,6,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step115122 : Forces 14 118 13 [1,4,0,7,0,11,10,0,3,12,9,6,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step68744 : Forces 14 118 12 [1,4,0,7,0,11,10,0,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step115118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115119⟩, True.intro⟩, step115120⟩, True.intro⟩, True.intro⟩, step115121⟩, True.intro⟩, step115122⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115123 : Forces 14 118 13 [1,4,0,7,0,0,10,11,3,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step115124 : Forces 14 118 13 [1,4,12,7,0,0,10,11,3,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step151315 : Forces 14 118 14 [1,4,0,7,12,0,10,11,3,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step151316 : Forces 14 118 14 [1,4,13,7,12,0,10,11,3,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step183498 : Forces 14 118 17 [1,4,0,7,12,13,10,11,3,0,9,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183499 : Forces 14 118 17 [1,4,16,7,12,13,10,11,3,0,9,6,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step183500 : Forces 14 118 17 [1,4,0,7,12,13,10,11,3,16,9,6,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step177911 : Forces 14 118 16 [1,4,0,7,12,13,10,11,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step183498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183500⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168792 : Forces 14 118 15 [1,4,0,7,12,13,10,11,3,0,9,6,2] [] Required := by
  refine advance 10 12 ?_ step177911
  decide +kernel

theorem step151317 : Forces 14 118 14 [1,4,0,7,12,13,10,11,3,0,9,6,2] [] Required := by
  refine advance 7 9 ?_ step168792
  decide +kernel

theorem step151318 : Forces 14 118 14 [1,4,0,7,12,0,10,11,3,13,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step115125 : Forces 14 118 13 [1,4,0,7,12,0,10,11,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step151315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151316⟩, True.intro⟩, True.intro⟩, step151317⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151319 : Forces 14 118 14 [1,4,0,7,0,12,10,11,3,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step151320 : Forces 14 118 14 [1,4,13,7,0,12,10,11,3,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step183501 : Forces 14 118 17 [1,4,0,7,13,12,10,11,3,0,9,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183502 : Forces 14 118 17 [1,4,16,7,13,12,10,11,3,0,9,6,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step183503 : Forces 14 118 17 [1,4,0,7,13,12,10,11,3,16,9,6,2] [] Required := by
  refine collision 5 8 9 13 33 ?_
  decide +kernel

theorem step177912 : Forces 14 118 16 [1,4,0,7,13,12,10,11,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step183501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183502⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183503⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168793 : Forces 14 118 15 [1,4,0,7,13,12,10,11,3,0,9,6,2] [] Required := by
  refine advance 10 12 ?_ step177912
  decide +kernel

theorem step151321 : Forces 14 118 14 [1,4,0,7,13,12,10,11,3,0,9,6,2] [] Required := by
  refine advance 7 9 ?_ step168793
  decide +kernel

theorem step151322 : Forces 14 118 14 [1,4,0,7,0,12,10,11,3,13,9,6,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step115126 : Forces 14 118 13 [1,4,0,7,0,12,10,11,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step151319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151320⟩, True.intro⟩, step151321⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step151322⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115127 : Forces 14 118 13 [1,4,0,7,0,0,10,11,3,12,9,6,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step68745 : Forces 14 118 12 [1,4,0,7,0,0,10,11,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step115123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115124⟩, True.intro⟩, step115125⟩, step115126⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115127⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68746 : Forces 14 118 12 [1,4,0,7,0,0,10,0,3,11,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step36262 : Forces 14 118 11 [1,4,0,7,0,0,10,0,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step68741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68742⟩, True.intro⟩, step68743⟩, step68744⟩, True.intro⟩, step68745⟩, True.intro⟩, step68746⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68747 : Forces 14 118 12 [1,4,0,7,0,0,0,10,3,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step68748 : Forces 14 118 12 [1,4,11,7,0,0,0,10,3,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step115128 : Forces 14 118 13 [1,4,0,7,11,0,0,10,3,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step115129 : Forces 14 118 13 [1,4,12,7,11,0,0,10,3,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step168794 : Forces 14 118 15 [1,4,0,7,11,12,0,10,3,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step168795 : Forces 14 118 15 [1,4,14,7,11,12,0,10,3,0,9,6,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step183504 : Forces 14 118 17 [1,4,0,7,11,12,14,10,3,0,9,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183505 : Forces 14 118 17 [1,4,16,7,11,12,14,10,3,0,9,6,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step183506 : Forces 14 118 17 [1,4,0,7,11,12,14,10,3,16,9,6,2] [] Required := by
  refine collision 5 8 8 13 36 ?_
  decide +kernel

theorem step177913 : Forces 14 118 16 [1,4,0,7,11,12,14,10,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step183504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183505⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183506⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168796 : Forces 14 118 15 [1,4,0,7,11,12,14,10,3,0,9,6,2] [] Required := by
  refine advance 10 12 ?_ step177913
  decide +kernel

theorem step168797 : Forces 14 118 15 [1,4,0,7,11,12,0,10,3,14,9,6,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step151323 : Forces 14 118 14 [1,4,0,7,11,12,0,10,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step168794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168795⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168796⟩, True.intro⟩, True.intro⟩, step168797⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115130 : Forces 14 118 13 [1,4,0,7,11,12,0,10,3,0,9,6,2] [] Required := by
  refine advance 7 9 ?_ step151323
  decide +kernel

theorem step168798 : Forces 14 118 15 [1,4,0,7,11,0,12,10,3,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step168799 : Forces 14 118 15 [1,4,14,7,11,0,12,10,3,0,9,6,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step168800 : Forces 14 118 15 [1,4,0,7,11,14,12,10,3,0,9,6,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step168801 : Forces 14 118 15 [1,4,0,7,11,0,12,10,3,14,9,6,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step151324 : Forces 14 118 14 [1,4,0,7,11,0,12,10,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step168798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168799⟩, True.intro⟩, True.intro⟩, step168800⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168801⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115131 : Forces 14 118 13 [1,4,0,7,11,0,12,10,3,0,9,6,2] [] Required := by
  refine advance 7 9 ?_ step151324
  decide +kernel

theorem step115132 : Forces 14 118 13 [1,4,0,7,11,0,0,10,3,12,9,6,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step68749 : Forces 14 118 12 [1,4,0,7,11,0,0,10,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step115128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115129⟩, True.intro⟩, True.intro⟩, step115130⟩, step115131⟩, True.intro⟩, True.intro⟩, step115132⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115133 : Forces 14 118 13 [1,4,0,7,0,11,0,10,3,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step115134 : Forces 14 118 13 [1,4,12,7,0,11,0,10,3,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step168802 : Forces 14 118 15 [1,4,0,7,12,11,0,10,3,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step168803 : Forces 14 118 15 [1,4,14,7,12,11,0,10,3,0,9,6,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step183507 : Forces 14 118 17 [1,4,0,7,12,11,14,10,3,0,9,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183508 : Forces 14 118 17 [1,4,16,7,12,11,14,10,3,0,9,6,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step183509 : Forces 14 118 17 [1,4,0,7,12,11,14,10,3,16,9,6,2] [] Required := by
  refine collision 5 7 9 11 25 ?_
  decide +kernel

theorem step177914 : Forces 14 118 16 [1,4,0,7,12,11,14,10,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step183507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183508⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183509⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168804 : Forces 14 118 15 [1,4,0,7,12,11,14,10,3,0,9,6,2] [] Required := by
  refine advance 10 12 ?_ step177914
  decide +kernel

theorem step168805 : Forces 14 118 15 [1,4,0,7,12,11,0,10,3,14,9,6,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step151325 : Forces 14 118 14 [1,4,0,7,12,11,0,10,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step168802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168803⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168804⟩, True.intro⟩, True.intro⟩, step168805⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115135 : Forces 14 118 13 [1,4,0,7,12,11,0,10,3,0,9,6,2] [] Required := by
  refine advance 7 9 ?_ step151325
  decide +kernel

theorem step168806 : Forces 14 118 15 [1,4,0,7,0,11,12,10,3,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step168807 : Forces 14 118 15 [1,4,14,7,0,11,12,10,3,0,9,6,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step168808 : Forces 14 118 15 [1,4,0,7,14,11,12,10,3,0,9,6,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step168809 : Forces 14 118 15 [1,4,0,7,0,11,12,10,3,14,9,6,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step151326 : Forces 14 118 14 [1,4,0,7,0,11,12,10,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step168806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168807⟩, True.intro⟩, step168808⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168809⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115136 : Forces 14 118 13 [1,4,0,7,0,11,12,10,3,0,9,6,2] [] Required := by
  refine advance 7 9 ?_ step151326
  decide +kernel

theorem step115137 : Forces 14 118 13 [1,4,0,7,0,11,0,10,3,12,9,6,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step68750 : Forces 14 118 12 [1,4,0,7,0,11,0,10,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step115133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115134⟩, True.intro⟩, step115135⟩, True.intro⟩, step115136⟩, True.intro⟩, True.intro⟩, step115137⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115138 : Forces 14 118 13 [1,4,0,7,0,0,11,10,3,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step115139 : Forces 14 118 13 [1,4,12,7,0,0,11,10,3,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step168810 : Forces 14 118 15 [1,4,0,7,12,0,11,10,3,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step168811 : Forces 14 118 15 [1,4,14,7,12,0,11,10,3,0,9,6,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step183510 : Forces 14 118 17 [1,4,0,7,12,14,11,10,3,0,9,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step183511 : Forces 14 118 17 [1,4,16,7,12,14,11,10,3,0,9,6,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step183512 : Forces 14 118 17 [1,4,0,7,12,14,11,10,3,16,9,6,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step177915 : Forces 14 118 16 [1,4,0,7,12,14,11,10,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step183510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183511⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183512⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step168812 : Forces 14 118 15 [1,4,0,7,12,14,11,10,3,0,9,6,2] [] Required := by
  refine advance 10 12 ?_ step177915
  decide +kernel

theorem step168813 : Forces 14 118 15 [1,4,0,7,12,0,11,10,3,14,9,6,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step151327 : Forces 14 118 14 [1,4,0,7,12,0,11,10,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step168810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168811⟩, True.intro⟩, True.intro⟩, step168812⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168813⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115140 : Forces 14 118 13 [1,4,0,7,12,0,11,10,3,0,9,6,2] [] Required := by
  refine advance 7 9 ?_ step151327
  decide +kernel

theorem step168814 : Forces 14 118 15 [1,4,0,7,0,12,11,10,3,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step168815 : Forces 14 118 15 [1,4,14,7,0,12,11,10,3,0,9,6,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step168816 : Forces 14 118 15 [1,4,0,7,14,12,11,10,3,0,9,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step168817 : Forces 14 118 15 [1,4,0,7,0,12,11,10,3,14,9,6,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step151328 : Forces 14 118 14 [1,4,0,7,0,12,11,10,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step168814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168815⟩, True.intro⟩, step168816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168817⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115141 : Forces 14 118 13 [1,4,0,7,0,12,11,10,3,0,9,6,2] [] Required := by
  refine advance 7 9 ?_ step151328
  decide +kernel

theorem step115142 : Forces 14 118 13 [1,4,0,7,0,0,11,10,3,12,9,6,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step68751 : Forces 14 118 12 [1,4,0,7,0,0,11,10,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step115138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115139⟩, True.intro⟩, step115140⟩, step115141⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115142⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68752 : Forces 14 118 12 [1,4,0,7,0,0,0,10,3,11,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step36263 : Forces 14 118 11 [1,4,0,7,0,0,0,10,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step68747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68748⟩, True.intro⟩, step68749⟩, step68750⟩, step68751⟩, True.intro⟩, True.intro⟩, step68752⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36264 : Forces 14 118 11 [1,4,0,7,0,0,0,0,3,10,9,6,2] [] Required := by
  refine priced 58 [(4,p 0xbaa9a2394834518828c2),(2,p 0xaa689e314824418820c2),(2,p 0x2689e314a1c318818c2)] ?_
  decide +kernel

theorem step19230 : Forces 14 118 10 [1,4,0,7,0,0,0,0,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step36258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36259⟩, True.intro⟩, step36260⟩, step36261⟩, step36262⟩, step36263⟩, True.intro⟩, step36264⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
