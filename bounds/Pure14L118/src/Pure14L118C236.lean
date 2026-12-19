import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28250 : Forces 14 118 11 [1,3,0,0,0,5,0,7,0,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step28251 : Forces 14 118 11 [1,3,10,0,0,5,0,7,0,0,9,6,2] [] Required := by
  refine priced 10002 [(667,p 0x36b94941120e61a68841842082102),(666,p 0x2e99294111ce61a58841842082102),(1334,p 0x2e99294111ce61a2108),(1333,p 0xaa64a501ce71a2108)] ?_
  decide +kernel

theorem step52107 : Forces 14 118 12 [1,3,0,10,0,5,0,7,0,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step52108 : Forces 14 118 12 [1,3,11,10,0,5,0,7,0,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step91101 : Forces 14 118 13 [1,3,0,10,11,5,0,7,0,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step91102 : Forces 14 118 13 [1,3,12,10,11,5,0,7,0,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step91103 : Forces 14 118 13 [1,3,0,10,11,5,12,7,0,0,9,6,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step135077 : Forces 14 118 14 [1,3,0,10,11,5,0,7,12,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step135078 : Forces 14 118 14 [1,3,13,10,11,5,0,7,12,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step161919 : Forces 14 118 15 [1,3,0,10,11,5,13,7,12,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step161920 : Forces 14 118 15 [1,3,14,10,11,5,13,7,12,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step161921 : Forces 14 118 15 [1,3,0,10,11,5,13,7,12,14,9,6,2] [] Required := by
  refine collision 4 7 9 12 29 ?_
  decide +kernel

theorem step135079 : Forces 14 118 14 [1,3,0,10,11,5,13,7,12,0,9,6,2] [] Required := by
  refine splitGap ?_ step161919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step161920⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161921⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135080 : Forces 14 118 14 [1,3,0,10,11,5,0,7,12,13,9,6,2] [] Required := by
  refine priced 9997 [(417,p 0xa94730939441c834618830c2),(416,p 0x992730939441c834618830c2)] ?_
  decide +kernel

theorem step91104 : Forces 14 118 13 [1,3,0,10,11,5,0,7,12,0,9,6,2] [] Required := by
  refine splitGap ?_ step135077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135078⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135079⟩, True.intro⟩, True.intro⟩, step135080⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91105 : Forces 14 118 13 [1,3,0,10,11,5,0,7,0,12,9,6,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step52109 : Forces 14 118 12 [1,3,0,10,11,5,0,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step91101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91102⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91103⟩, True.intro⟩, step91104⟩, step91105⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91106 : Forces 14 118 13 [1,3,0,10,0,5,11,7,0,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step91107 : Forces 14 118 13 [1,3,12,10,0,5,11,7,0,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step91108 : Forces 14 118 13 [1,3,0,10,12,5,11,7,0,0,9,6,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step135081 : Forces 14 118 14 [1,3,0,10,0,5,11,7,12,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step135082 : Forces 14 118 14 [1,3,13,10,0,5,11,7,12,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step135083 : Forces 14 118 14 [1,3,0,10,13,5,11,7,12,0,9,6,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step135084 : Forces 14 118 14 [1,3,0,10,0,5,11,7,12,13,9,6,2] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step91109 : Forces 14 118 13 [1,3,0,10,0,5,11,7,12,0,9,6,2] [] Required := by
  refine splitGap ?_ step135081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135082⟩, True.intro⟩, step135083⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135084⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91110 : Forces 14 118 13 [1,3,0,10,0,5,11,7,0,12,9,6,2] [] Required := by
  refine priced 10002 [(833,p 0x5ca4a04a4e252622394824418820c2),(834,p 0x2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step52110 : Forces 14 118 12 [1,3,0,10,0,5,11,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step91106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91107⟩, True.intro⟩, step91108⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91109⟩, step91110⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91111 : Forces 14 118 13 [1,3,0,10,0,5,0,7,11,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step91112 : Forces 14 118 13 [1,3,12,10,0,5,0,7,11,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step91113 : Forces 14 118 13 [1,3,0,10,12,5,0,7,11,0,9,6,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step91114 : Forces 14 118 13 [1,3,0,10,0,5,12,7,11,0,9,6,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step135085 : Forces 14 118 14 [1,3,0,10,0,5,0,7,11,12,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step135086 : Forces 14 118 14 [1,3,13,10,0,5,0,7,11,12,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step135087 : Forces 14 118 14 [1,3,0,10,13,5,0,7,11,12,9,6,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step135088 : Forces 14 118 14 [1,3,0,10,0,5,13,7,11,12,9,6,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step91115 : Forces 14 118 13 [1,3,0,10,0,5,0,7,11,12,9,6,2] [] Required := by
  refine splitGap ?_ step135085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135086⟩, True.intro⟩, step135087⟩, True.intro⟩, step135088⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52111 : Forces 14 118 12 [1,3,0,10,0,5,0,7,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step91111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91112⟩, True.intro⟩, step91113⟩, True.intro⟩, step91114⟩, True.intro⟩, True.intro⟩, step91115⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91116 : Forces 14 118 13 [1,3,0,10,0,5,0,7,0,11,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step91117 : Forces 14 118 13 [1,3,12,10,0,5,0,7,0,11,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step91118 : Forces 14 118 13 [1,3,0,10,12,5,0,7,0,11,9,6,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step91119 : Forces 14 118 13 [1,3,0,10,0,5,12,7,0,11,9,6,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step91120 : Forces 14 118 13 [1,3,0,10,0,5,0,7,12,11,9,6,2] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step52112 : Forces 14 118 12 [1,3,0,10,0,5,0,7,0,11,9,6,2] [] Required := by
  refine splitGap ?_ step91116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91117⟩, True.intro⟩, step91118⟩, True.intro⟩, step91119⟩, True.intro⟩, step91120⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28252 : Forces 14 118 11 [1,3,0,10,0,5,0,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step52107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52108⟩, True.intro⟩, step52109⟩, True.intro⟩, step52110⟩, True.intro⟩, step52111⟩, step52112⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28253 : Forces 14 118 11 [1,3,0,0,10,5,0,7,0,0,9,6,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step28254 : Forces 14 118 11 [1,3,0,0,0,5,10,7,0,0,9,6,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step28255 : Forces 14 118 11 [1,3,0,0,0,5,0,7,10,0,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step52113 : Forces 14 118 12 [1,3,0,0,0,5,0,7,0,10,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1b2d282a49cc44f34518828c2),(2,p 0x1529282641cc3cd24418820c2),(2,p 0x1325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step52114 : Forces 14 118 12 [1,3,11,0,0,5,0,7,0,10,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step91121 : Forces 14 118 13 [1,3,0,11,0,5,0,7,0,10,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step91122 : Forces 14 118 13 [1,3,12,11,0,5,0,7,0,10,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step91123 : Forces 14 118 13 [1,3,0,11,12,5,0,7,0,10,9,6,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step91124 : Forces 14 118 13 [1,3,0,11,0,5,12,7,0,10,9,6,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step91125 : Forces 14 118 13 [1,3,0,11,0,5,0,7,12,10,9,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step52115 : Forces 14 118 12 [1,3,0,11,0,5,0,7,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step91121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91122⟩, True.intro⟩, step91123⟩, True.intro⟩, step91124⟩, True.intro⟩, step91125⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91126 : Forces 14 118 13 [1,3,0,0,11,5,0,7,0,10,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step91127 : Forces 14 118 13 [1,3,12,0,11,5,0,7,0,10,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step135089 : Forces 14 118 14 [1,3,0,12,11,5,0,7,0,10,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step135090 : Forces 14 118 14 [1,3,13,12,11,5,0,7,0,10,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step135091 : Forces 14 118 14 [1,3,0,12,11,5,13,7,0,10,9,6,2] [] Required := by
  refine collision 5 8 9 12 25 ?_
  decide +kernel

theorem step135092 : Forces 14 118 14 [1,3,0,12,11,5,0,7,13,10,9,6,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step91128 : Forces 14 118 13 [1,3,0,12,11,5,0,7,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step135089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135090⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135091⟩, True.intro⟩, step135092⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91129 : Forces 14 118 13 [1,3,0,0,11,5,12,7,0,10,9,6,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step91130 : Forces 14 118 13 [1,3,0,0,11,5,0,7,12,10,9,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step52116 : Forces 14 118 12 [1,3,0,0,11,5,0,7,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step91126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91127⟩, step91128⟩, True.intro⟩, True.intro⟩, step91129⟩, True.intro⟩, step91130⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52117 : Forces 14 118 12 [1,3,0,0,0,5,11,7,0,10,9,6,2] [] Required := by
  refine priced 6 [(1,p 0x5ca4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step52118 : Forces 14 118 12 [1,3,0,0,0,5,0,7,11,10,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step28256 : Forces 14 118 11 [1,3,0,0,0,5,0,7,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step52113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52114⟩, step52115⟩, step52116⟩, True.intro⟩, step52117⟩, True.intro⟩, step52118⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14943 : Forces 14 118 10 [1,3,0,0,0,5,0,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step28250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28251⟩, step28252⟩, step28253⟩, True.intro⟩, step28254⟩, True.intro⟩, step28255⟩, step28256⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14944 : Forces 14 118 10 [1,3,0,0,0,5,0,0,7,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa49cc44f34518828c2),(2,p 0x1b6ca524aa641cc3cd24418820c2),(2,p 0x6ca5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step28257 : Forces 14 118 11 [1,3,9,0,0,5,0,0,7,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e62278c41852082902),(2,p 0xdb6529255320e61e68841842082102),(2,p 0x3652944d11ce61a2108)] ?_
  decide +kernel

theorem step28258 : Forces 14 118 11 [1,3,9,10,0,5,0,0,7,0,0,6,2] [] Required := by
  refine priced 9996 [(508,p 0x6db35492ea9473111ca40c51862883142),(678,p 0x36b94a493447398314a),(170,p 0x36a94a493447398314a),(169,p 0x32a94a493447398314a),(509,p 0x32a94a4933c7398314a),(169,p 0xc94a5133c7398314a)] ?_
  decide +kernel

theorem step28259 : Forces 14 118 11 [1,3,9,0,10,5,0,0,7,0,0,6,2] [] Required := by
  refine priced 9998 [(769,p 0x6db35492ea92730939478c41862083102),(769,p 0x19294a2239ce),(770,p 0x17294a2239ce)] ?_
  decide +kernel

theorem step28260 : Forces 14 118 11 [1,3,9,0,0,5,10,0,7,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x2e52942108162108)] ?_
  decide +kernel

theorem step52119 : Forces 14 118 12 [1,3,9,0,0,5,0,10,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step52120 : Forces 14 118 12 [1,3,9,11,0,5,0,10,7,0,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x6d7294914a41120e61a3148)] ?_
  decide +kernel

theorem step52121 : Forces 14 118 12 [1,3,9,0,11,5,0,10,7,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xb94a50739c2108)] ?_
  decide +kernel

theorem step52122 : Forces 14 118 12 [1,3,9,0,0,5,11,10,7,0,0,6,2] [] Required := by
  refine priced 10001 [(1667,p 0xdae529229481e58841842082102),(833,p 0x6d529491a2108),(833,p 0x17294a1a2108)] ?_
  decide +kernel

theorem step52123 : Forces 14 118 12 [1,3,9,0,0,5,0,10,7,11,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5ad61ce7162108)] ?_
  decide +kernel

theorem step52124 : Forces 14 118 12 [1,3,9,0,0,5,0,10,7,0,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step28261 : Forces 14 118 11 [1,3,9,0,0,5,0,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step52119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step52120⟩, step52121⟩, True.intro⟩, step52122⟩, True.intro⟩, True.intro⟩, step52123⟩, step52124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52125 : Forces 14 118 12 [1,3,9,0,0,5,0,0,7,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e62278c41852082902),(2,p 0x366ad455320e61e68841842082102),(2,p 0x6ad64d11ce61a2108)] ?_
  decide +kernel

theorem step52126 : Forces 14 118 12 [1,3,9,11,0,5,0,0,7,10,0,6,2] [] Required := by
  refine priced 2 [(1,p 0x18b5933c7398314a)] ?_
  decide +kernel

theorem step52127 : Forces 14 118 12 [1,3,9,0,11,5,0,0,7,10,0,6,2] [] Required := by
  refine priced 9997 [(526,p 0x366ad435692ea92730839478c41862083102),(1579,p 0x18b5933c73982108),(1579,p 0x5ad644739c2108)] ?_
  decide +kernel

theorem step52128 : Forces 14 118 12 [1,3,9,0,0,5,11,0,7,10,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5ad62108162108)] ?_
  decide +kernel

theorem step52129 : Forces 14 118 12 [1,3,9,0,0,5,0,11,7,10,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5ad61ce7162108)] ?_
  decide +kernel

theorem step52130 : Forces 14 118 12 [1,3,9,0,0,5,0,0,7,10,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step28262 : Forces 14 118 11 [1,3,9,0,0,5,0,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step52125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step52126⟩, step52127⟩, True.intro⟩, step52128⟩, step52129⟩, True.intro⟩, True.intro⟩, step52130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28263 : Forces 14 118 11 [1,3,9,0,0,5,0,0,7,0,10,6,2] [] Required := by
  refine priced 4 [(1,p 0x1729492678e730d24420c2104),(1,p 0x52944cf1ce61a2108)] ?_
  decide +kernel

theorem step14945 : Forces 14 118 10 [1,3,9,0,0,5,0,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step28257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step28258⟩, step28259⟩, True.intro⟩, step28260⟩, step28261⟩, True.intro⟩, step28262⟩, step28263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28264 : Forces 14 118 11 [1,3,0,9,0,5,0,0,7,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step28265 : Forces 14 118 11 [1,3,10,9,0,5,0,0,7,0,0,6,2] [] Required := by
  refine priced 9996 [(508,p 0x6db35492ea9473111ca40c51862883142),(678,p 0x36b94a493447398314a),(170,p 0x36a94a493447398314a),(169,p 0x32a94a493447398314a),(509,p 0x32a94a4933c7398314a),(169,p 0xc94a5133c7398314a)] ?_
  decide +kernel

theorem step28266 : Forces 14 118 11 [1,3,0,9,10,5,0,0,7,0,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0x6db35492ea92730939441c834618830c2),(454,p 0x6db35492ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step52131 : Forces 14 118 12 [1,3,0,9,0,5,10,0,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step52132 : Forces 14 118 12 [1,3,11,9,0,5,10,0,7,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step52133 : Forces 14 118 12 [1,3,0,9,11,5,10,0,7,0,0,6,2] [] Required := by
  refine priced 34 [(2,p 0x36d9aa4972907148309414420834618830c2),(1,p 0x1b6cd524a928389418420a34518828c2),(1,p 0x2e5294)] ?_
  decide +kernel

theorem step91131 : Forces 14 118 13 [1,3,0,9,0,5,10,11,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step91132 : Forces 14 118 13 [1,3,12,9,0,5,10,11,7,0,0,6,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step91133 : Forces 14 118 13 [1,3,0,9,12,5,10,11,7,0,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step135093 : Forces 14 118 14 [1,3,0,9,0,5,10,11,7,12,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step135094 : Forces 14 118 14 [1,3,13,9,0,5,10,11,7,12,0,6,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step135095 : Forces 14 118 14 [1,3,0,9,13,5,10,11,7,12,0,6,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step135096 : Forces 14 118 14 [1,3,0,9,0,5,10,11,7,12,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step91134 : Forces 14 118 13 [1,3,0,9,0,5,10,11,7,12,0,6,2] [] Required := by
  refine splitGap ?_ step135093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135094⟩, True.intro⟩, step135095⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135096⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91135 : Forces 14 118 13 [1,3,0,9,0,5,10,11,7,0,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step52134 : Forces 14 118 12 [1,3,0,9,0,5,10,11,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step91131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91132⟩, True.intro⟩, step91133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91134⟩, step91135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91136 : Forces 14 118 13 [1,3,0,9,0,5,10,0,7,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step91137 : Forces 14 118 13 [1,3,12,9,0,5,10,0,7,11,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step91138 : Forces 14 118 13 [1,3,0,9,12,5,10,0,7,11,0,6,2] [] Required := by
  refine priced 10001 [(308,p 0x1b356a1ab4972907148309414420834618830c2),(307,p 0xd9ab50d5a4a948389418420a34518828c2),(462,p 0x6cd5a86ad254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step135097 : Forces 14 118 14 [1,3,0,9,0,5,10,12,7,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step135098 : Forces 14 118 14 [1,3,13,9,0,5,10,12,7,11,0,6,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step135099 : Forces 14 118 14 [1,3,0,9,13,5,10,12,7,11,0,6,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step135100 : Forces 14 118 14 [1,3,0,9,0,5,10,12,7,11,13,6,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step91139 : Forces 14 118 13 [1,3,0,9,0,5,10,12,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step135097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135098⟩, True.intro⟩, step135099⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91140 : Forces 14 118 13 [1,3,0,9,0,5,10,0,7,11,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step52135 : Forces 14 118 12 [1,3,0,9,0,5,10,0,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step91136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91137⟩, True.intro⟩, step91138⟩, True.intro⟩, True.intro⟩, step91139⟩, True.intro⟩, True.intro⟩, step91140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91141 : Forces 14 118 13 [1,3,0,9,0,5,10,0,7,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step91142 : Forces 14 118 13 [1,3,12,9,0,5,10,0,7,0,11,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step91143 : Forces 14 118 13 [1,3,0,9,12,5,10,0,7,0,11,6,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step91144 : Forces 14 118 13 [1,3,0,9,0,5,10,12,7,0,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step91145 : Forces 14 118 13 [1,3,0,9,0,5,10,0,7,12,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step52136 : Forces 14 118 12 [1,3,0,9,0,5,10,0,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step91141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91142⟩, True.intro⟩, step91143⟩, True.intro⟩, True.intro⟩, step91144⟩, True.intro⟩, step91145⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28267 : Forces 14 118 11 [1,3,0,9,0,5,10,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step52131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52132⟩, True.intro⟩, step52133⟩, True.intro⟩, True.intro⟩, step52134⟩, True.intro⟩, step52135⟩, step52136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52137 : Forces 14 118 12 [1,3,0,9,0,5,0,10,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step52138 : Forces 14 118 12 [1,3,11,9,0,5,0,10,7,0,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x6d7294914a41120e61a3148)] ?_
  decide +kernel

theorem step52139 : Forces 14 118 12 [1,3,0,9,11,5,0,10,7,0,0,6,2] [] Required := by
  refine priced 10003 [(75,p 0x36d9aa48d520a94730939449c83c618830c2),(527,p 0x36d9aa48d520a94730939441c834618830c2),(225,p 0x36d96a48a520992730839439c834618830c2)] ?_
  decide +kernel

theorem step91146 : Forces 14 118 13 [1,3,0,9,0,5,11,10,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step91147 : Forces 14 118 13 [1,3,12,9,0,5,11,10,7,0,0,6,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step91148 : Forces 14 118 13 [1,3,0,9,12,5,11,10,7,0,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step135101 : Forces 14 118 14 [1,3,0,9,0,5,11,10,7,12,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step135102 : Forces 14 118 14 [1,3,13,9,0,5,11,10,7,12,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step135103 : Forces 14 118 14 [1,3,0,9,13,5,11,10,7,12,0,6,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step135104 : Forces 14 118 14 [1,3,0,9,0,5,11,10,7,12,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step91149 : Forces 14 118 13 [1,3,0,9,0,5,11,10,7,12,0,6,2] [] Required := by
  refine splitGap ?_ step135101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135102⟩, True.intro⟩, step135103⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135105 : Forces 14 118 14 [1,3,0,9,0,5,11,10,7,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step135106 : Forces 14 118 14 [1,3,13,9,0,5,11,10,7,0,12,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step135107 : Forces 14 118 14 [1,3,0,9,13,5,11,10,7,0,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step135108 : Forces 14 118 14 [1,3,0,9,0,5,11,10,7,13,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step91150 : Forces 14 118 13 [1,3,0,9,0,5,11,10,7,0,12,6,2] [] Required := by
  refine splitGap ?_ step135105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135106⟩, True.intro⟩, step135107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52140 : Forces 14 118 12 [1,3,0,9,0,5,11,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step91146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91147⟩, True.intro⟩, step91148⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91149⟩, step91150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91151 : Forces 14 118 13 [1,3,0,9,0,5,0,10,7,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step135109 : Forces 14 118 14 [1,3,12,9,0,5,0,10,7,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step135110 : Forces 14 118 14 [1,3,12,9,13,5,0,10,7,11,0,6,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step135111 : Forces 14 118 14 [1,3,12,9,0,5,13,10,7,11,0,6,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step135112 : Forces 14 118 14 [1,3,12,9,0,5,0,10,7,11,13,6,2] [] Required := by
  refine collision 2 4 10 13 21 ?_
  decide +kernel

theorem step91152 : Forces 14 118 13 [1,3,12,9,0,5,0,10,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step135109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135110⟩, True.intro⟩, step135111⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91153 : Forces 14 118 13 [1,3,0,9,12,5,0,10,7,11,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step91154 : Forces 14 118 13 [1,3,0,9,0,5,12,10,7,11,0,6,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step91155 : Forces 14 118 13 [1,3,0,9,0,5,0,10,7,11,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step52141 : Forces 14 118 12 [1,3,0,9,0,5,0,10,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step91151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91152⟩, True.intro⟩, step91153⟩, True.intro⟩, step91154⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52142 : Forces 14 118 12 [1,3,0,9,0,5,0,10,7,0,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step28268 : Forces 14 118 11 [1,3,0,9,0,5,0,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step52137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52138⟩, True.intro⟩, step52139⟩, True.intro⟩, step52140⟩, True.intro⟩, True.intro⟩, step52141⟩, step52142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52143 : Forces 14 118 12 [1,3,0,9,0,5,0,0,7,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e622394834518828c2),(2,p 0x366ad455320e61e314824418820c2),(2,p 0x1ab593447398314a1c318818c2)] ?_
  decide +kernel

theorem step91156 : Forces 14 118 13 [1,3,11,9,0,5,0,0,7,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea9273111ca40c51852882942),(2,p 0x366ad455320e61e3148),(2,p 0x1ab593447398314a)] ?_
  decide +kernel

theorem step91157 : Forces 14 118 13 [1,3,11,9,12,5,0,0,7,10,0,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step91158 : Forces 14 118 13 [1,3,11,9,0,5,12,0,7,10,0,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step91159 : Forces 14 118 13 [1,3,11,9,0,5,0,12,7,10,0,6,2] [] Required := by
  refine priced 10004 [(455,p 0x1b356a1ab48b5a0a9473111ca40c51862883142),(909,p 0xd96b51120e61a2948),(454,p 0xd96b5111ce61a2948)] ?_
  decide +kernel

theorem step91160 : Forces 14 118 13 [1,3,11,9,0,5,0,0,7,10,12,6,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step52144 : Forces 14 118 12 [1,3,11,9,0,5,0,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step91156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91157⟩, True.intro⟩, step91158⟩, step91159⟩, True.intro⟩, True.intro⟩, step91160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52145 : Forces 14 118 12 [1,3,0,9,11,5,0,0,7,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step91161 : Forces 14 118 13 [1,3,0,9,0,5,11,0,7,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step91162 : Forces 14 118 13 [1,3,12,9,0,5,11,0,7,10,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step91163 : Forces 14 118 13 [1,3,0,9,12,5,11,0,7,10,0,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step135113 : Forces 14 118 14 [1,3,0,9,0,5,11,12,7,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step135114 : Forces 14 118 14 [1,3,13,9,0,5,11,12,7,10,0,6,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step135115 : Forces 14 118 14 [1,3,0,9,13,5,11,12,7,10,0,6,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step135116 : Forces 14 118 14 [1,3,0,9,0,5,11,12,7,10,13,6,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step91164 : Forces 14 118 13 [1,3,0,9,0,5,11,12,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step135113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135114⟩, True.intro⟩, step135115⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91165 : Forces 14 118 13 [1,3,0,9,0,5,11,0,7,10,12,6,2] [] Required := by
  refine priced 9999 [(690,p 0x2a4a0e25061e39482c418820c2),(689,p 0x2a4a0e25061e314824418820c2),(345,p 0x8420314a1c318818c2)] ?_
  decide +kernel

theorem step52146 : Forces 14 118 12 [1,3,0,9,0,5,11,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step91161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91162⟩, True.intro⟩, step91163⟩, True.intro⟩, True.intro⟩, step91164⟩, True.intro⟩, True.intro⟩, step91165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91166 : Forces 14 118 13 [1,3,0,9,0,5,0,11,7,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step135117 : Forces 14 118 14 [1,3,12,9,0,5,0,11,7,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step135118 : Forces 14 118 14 [1,3,12,9,13,5,0,11,7,10,0,6,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step135119 : Forces 14 118 14 [1,3,12,9,0,5,13,11,7,10,0,6,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step135120 : Forces 14 118 14 [1,3,12,9,0,5,0,11,7,10,13,6,2] [] Required := by
  refine collision 2 4 10 13 21 ?_
  decide +kernel

theorem step91167 : Forces 14 118 13 [1,3,12,9,0,5,0,11,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step135117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135118⟩, True.intro⟩, step135119⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91168 : Forces 14 118 13 [1,3,0,9,12,5,0,11,7,10,0,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step91169 : Forces 14 118 13 [1,3,0,9,0,5,12,11,7,10,0,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step91170 : Forces 14 118 13 [1,3,0,9,0,5,0,11,7,10,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step52147 : Forces 14 118 12 [1,3,0,9,0,5,0,11,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step91166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91167⟩, True.intro⟩, step91168⟩, True.intro⟩, step91169⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52148 : Forces 14 118 12 [1,3,0,9,0,5,0,0,7,10,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step28269 : Forces 14 118 11 [1,3,0,9,0,5,0,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step52143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52144⟩, True.intro⟩, step52145⟩, True.intro⟩, step52146⟩, step52147⟩, True.intro⟩, True.intro⟩, step52148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52149 : Forces 14 118 12 [1,3,0,9,0,5,0,0,7,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step52150 : Forces 14 118 12 [1,3,11,9,0,5,0,0,7,0,10,6,2] [] Required := by
  refine priced 10000 [(263,p 0x1b35492e992730f1ca40c51862883142),(1579,p 0x2e5a924d11ce61a2948),(1053,p 0x14a513447398314a)] ?_
  decide +kernel

theorem step52151 : Forces 14 118 12 [1,3,0,9,11,5,0,0,7,0,10,6,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step52152 : Forces 14 118 12 [1,3,0,9,0,5,11,0,7,0,10,6,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step52153 : Forces 14 118 12 [1,3,0,9,0,5,0,11,7,0,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step52154 : Forces 14 118 12 [1,3,0,9,0,5,0,0,7,11,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step28270 : Forces 14 118 11 [1,3,0,9,0,5,0,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step52149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52150⟩, True.intro⟩, step52151⟩, True.intro⟩, step52152⟩, step52153⟩, True.intro⟩, step52154⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14946 : Forces 14 118 10 [1,3,0,9,0,5,0,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step28264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28265⟩, True.intro⟩, step28266⟩, True.intro⟩, step28267⟩, step28268⟩, True.intro⟩, step28269⟩, step28270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28271 : Forces 14 118 11 [1,3,0,0,9,5,0,0,7,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e610728f34518828c2),(2,p 0xdb6529255320e60e728d24418820c2),(2,p 0x1b294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step28272 : Forces 14 118 11 [1,3,10,0,9,5,0,0,7,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step28273 : Forces 14 118 11 [1,3,0,10,9,5,0,0,7,0,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0x6db35492ea92730939441c834618830c2),(454,p 0x6db35492ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step52155 : Forces 14 118 12 [1,3,0,0,9,5,10,0,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step52156 : Forces 14 118 12 [1,3,11,0,9,5,10,0,7,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step52157 : Forces 14 118 12 [1,3,0,11,9,5,10,0,7,0,0,6,2] [] Required := by
  refine priced 34 [(2,p 0x36d9aa4972907148309414420834618830c2),(1,p 0x1b6cd524a928389418420a34518828c2),(1,p 0x2e5294)] ?_
  decide +kernel

theorem step52158 : Forces 14 118 12 [1,3,0,0,9,5,10,11,7,0,0,6,2] [] Required := by
  refine priced 10006 [(278,p 0x36d9aa48d520528e294614a29134618830c2),(278,p 0x1b6cd5246290294714a31134618830c2),(1111,p 0x36a94a48b1c318818c2),(277,p 0x5ad6)] ?_
  decide +kernel

theorem step91171 : Forces 14 118 13 [1,3,0,0,9,5,10,0,7,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step91172 : Forces 14 118 13 [1,3,12,0,9,5,10,0,7,11,0,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step91173 : Forces 14 118 13 [1,3,0,12,9,5,10,0,7,11,0,6,2] [] Required := by
  refine priced 10001 [(308,p 0x1b356a1ab4972907148309414420834618830c2),(307,p 0xd9ab50d5a4a948389418420a34518828c2),(462,p 0x6cd5a86ad254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step91174 : Forces 14 118 13 [1,3,0,0,9,5,10,12,7,11,0,6,2] [] Required := by
  refine priced 9996 [(694,p 0x6cd5a86ad2356816b39134618830c2),(139,p 0xd96b50b1c318818c2),(417,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step91175 : Forces 14 118 13 [1,3,0,0,9,5,10,0,7,11,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step52159 : Forces 14 118 12 [1,3,0,0,9,5,10,0,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step91171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91172⟩, step91173⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91174⟩, True.intro⟩, True.intro⟩, step91175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91176 : Forces 14 118 13 [1,3,0,0,9,5,10,0,7,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step91177 : Forces 14 118 13 [1,3,12,0,9,5,10,0,7,0,11,6,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step135121 : Forces 14 118 14 [1,3,0,12,9,5,10,0,7,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step135122 : Forces 14 118 14 [1,3,13,12,9,5,10,0,7,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step135123 : Forces 14 118 14 [1,3,0,12,9,5,10,13,7,0,11,6,2] [] Required := by
  refine priced 12 [(1,p 0xd9aa48c520528e34618830c2)] ?_
  decide +kernel

theorem step135124 : Forces 14 118 14 [1,3,0,12,9,5,10,0,7,13,11,6,2] [] Required := by
  refine collision 4 7 9 11 24 ?_
  decide +kernel

theorem step91178 : Forces 14 118 13 [1,3,0,12,9,5,10,0,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step135121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135123⟩, True.intro⟩, step135124⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91179 : Forces 14 118 13 [1,3,0,0,9,5,10,12,7,0,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step91180 : Forces 14 118 13 [1,3,0,0,9,5,10,0,7,12,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step52160 : Forces 14 118 12 [1,3,0,0,9,5,10,0,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step91176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91177⟩, step91178⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91179⟩, True.intro⟩, step91180⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28274 : Forces 14 118 11 [1,3,0,0,9,5,10,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step52155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52156⟩, step52157⟩, True.intro⟩, True.intro⟩, True.intro⟩, step52158⟩, True.intro⟩, step52159⟩, step52160⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52161 : Forces 14 118 12 [1,3,0,0,9,5,0,10,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step52162 : Forces 14 118 12 [1,3,11,0,9,5,0,10,7,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step52163 : Forces 14 118 12 [1,3,0,11,9,5,0,10,7,0,0,6,2] [] Required := by
  refine priced 10003 [(75,p 0x36d9aa48d520a94730939449c83c618830c2),(527,p 0x36d9aa48d520a94730939441c834618830c2),(225,p 0x36d96a48a520992730839439c834618830c2)] ?_
  decide +kernel

theorem step52164 : Forces 14 118 12 [1,3,0,0,9,5,11,10,7,0,0,6,2] [] Required := by
  refine priced 10006 [(556,p 0x1b6cd5246a90294714a31134618830c2),(1111,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step52165 : Forces 14 118 12 [1,3,0,0,9,5,0,10,7,11,0,6,2] [] Required := by
  refine priced 10003 [(725,p 0x366ad435691ab41528e612728f34618830c2),(289,p 0xd96b5111ce60e728b1c318818c2),(145,p 0xb5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step52166 : Forces 14 118 12 [1,3,0,0,9,5,0,10,7,0,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step28275 : Forces 14 118 11 [1,3,0,0,9,5,0,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step52161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52162⟩, step52163⟩, True.intro⟩, True.intro⟩, step52164⟩, True.intro⟩, True.intro⟩, step52165⟩, step52166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52167 : Forces 14 118 12 [1,3,0,0,9,5,0,0,7,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step52168 : Forces 14 118 12 [1,3,11,0,9,5,0,0,7,10,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step52169 : Forces 14 118 12 [1,3,0,11,9,5,0,0,7,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step91181 : Forces 14 118 13 [1,3,0,0,9,5,11,0,7,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step91182 : Forces 14 118 13 [1,3,12,0,9,5,11,0,7,10,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step91183 : Forces 14 118 13 [1,3,0,12,9,5,11,0,7,10,0,6,2] [] Required := by
  refine priced 10001 [(308,p 0x1b356a1ab4972907148309414420834618830c2),(307,p 0xd9ab50d5a4a948389418420a34518828c2),(462,p 0x6cd5a86ad254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step91184 : Forces 14 118 13 [1,3,0,0,9,5,11,12,7,10,0,6,2] [] Required := by
  refine priced 9996 [(694,p 0x6cd5a86ad2356816b39134618830c2),(139,p 0xd96b50b1c318818c2),(417,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step135125 : Forces 14 118 14 [1,3,0,0,9,5,11,0,7,10,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step135126 : Forces 14 118 14 [1,3,13,0,9,5,11,0,7,10,12,6,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step135127 : Forces 14 118 14 [1,3,0,13,9,5,11,0,7,10,12,6,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step135128 : Forces 14 118 14 [1,3,0,0,9,5,11,13,7,10,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step91185 : Forces 14 118 13 [1,3,0,0,9,5,11,0,7,10,12,6,2] [] Required := by
  refine splitGap ?_ step135125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135126⟩, step135127⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135128⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52170 : Forces 14 118 12 [1,3,0,0,9,5,11,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step91181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91182⟩, step91183⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91184⟩, True.intro⟩, True.intro⟩, step91185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52171 : Forces 14 118 12 [1,3,0,0,9,5,0,11,7,10,0,6,2] [] Required := by
  refine priced 10003 [(725,p 0x366ad435691ab41528e612728f34618830c2),(289,p 0xd96b5111ce60e728b1c318818c2),(145,p 0xb5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step52172 : Forces 14 118 12 [1,3,0,0,9,5,0,0,7,10,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step28276 : Forces 14 118 11 [1,3,0,0,9,5,0,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step52167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52168⟩, step52169⟩, True.intro⟩, True.intro⟩, step52170⟩, step52171⟩, True.intro⟩, True.intro⟩, step52172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52173 : Forces 14 118 12 [1,3,0,0,9,5,0,0,7,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step52174 : Forces 14 118 12 [1,3,11,0,9,5,0,0,7,0,10,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step91186 : Forces 14 118 13 [1,3,0,11,9,5,0,0,7,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step91187 : Forces 14 118 13 [1,3,12,11,9,5,0,0,7,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step135129 : Forces 14 118 14 [1,3,0,11,9,5,12,0,7,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step135130 : Forces 14 118 14 [1,3,13,11,9,5,12,0,7,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step135131 : Forces 14 118 14 [1,3,0,11,9,5,12,13,7,0,10,6,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step135132 : Forces 14 118 14 [1,3,0,11,9,5,12,0,7,13,10,6,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step91188 : Forces 14 118 13 [1,3,0,11,9,5,12,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step135129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135130⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135131⟩, True.intro⟩, step135132⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91189 : Forces 14 118 13 [1,3,0,11,9,5,0,12,7,0,10,6,2] [] Required := by
  refine priced 9997 [(417,p 0xd9aa48d520a92730939441c834618830c2),(416,p 0xd9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step91190 : Forces 14 118 13 [1,3,0,11,9,5,0,0,7,12,10,6,2] [] Required := by
  refine priced 10000 [(185,p 0x36a94730939441c834618830c2),(556,p 0x2e992730839439c834518828c2),(370,p 0x2a990730739439c824418820c2)] ?_
  decide +kernel

theorem step52175 : Forces 14 118 12 [1,3,0,11,9,5,0,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step91186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91187⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91188⟩, step91189⟩, True.intro⟩, step91190⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52176 : Forces 14 118 12 [1,3,0,0,9,5,11,0,7,0,10,6,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step52177 : Forces 14 118 12 [1,3,0,0,9,5,0,11,7,0,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step52178 : Forces 14 118 12 [1,3,0,0,9,5,0,0,7,11,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step28277 : Forces 14 118 11 [1,3,0,0,9,5,0,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step52173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52174⟩, step52175⟩, True.intro⟩, True.intro⟩, step52176⟩, step52177⟩, True.intro⟩, step52178⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14947 : Forces 14 118 10 [1,3,0,0,9,5,0,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step28271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28272⟩, step28273⟩, True.intro⟩, True.intro⟩, step28274⟩, step28275⟩, True.intro⟩, step28276⟩, step28277⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
