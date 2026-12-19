import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step25120 : Forces 14 118 11 [1,6,0,0,9,4,0,8,0,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step46623 : Forces 14 118 12 [1,6,10,0,9,4,0,8,0,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step46624 : Forces 14 118 12 [1,6,10,11,9,4,0,8,0,0,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step46625 : Forces 14 118 12 [1,6,10,0,9,4,11,8,0,0,0,2,3] [] Required := by
  refine priced 10003 [(417,p 0x36db66a50292714930949488e41862083102),(416,p 0xdb6a94940949c68a41842082102),(834,p 0x6d54c94a02108)] ?_
  decide +kernel

theorem step46626 : Forces 14 118 12 [1,6,10,0,9,4,0,8,11,0,0,2,3] [] Required := by
  refine priced 9999 [(714,p 0x36d9aa48c520a94730939478c41862083102),(715,p 0x3652943c73982108)] ?_
  decide +kernel

theorem step85093 : Forces 14 118 13 [1,6,10,0,9,4,0,8,0,11,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step85094 : Forces 14 118 13 [1,6,10,12,9,4,0,8,0,11,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step85095 : Forces 14 118 13 [1,6,10,0,9,4,12,8,0,11,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step85096 : Forces 14 118 13 [1,6,10,0,9,4,0,8,12,11,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step85097 : Forces 14 118 13 [1,6,10,0,9,4,0,8,0,11,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step46627 : Forces 14 118 12 [1,6,10,0,9,4,0,8,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step85093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85094⟩, True.intro⟩, True.intro⟩, step85095⟩, True.intro⟩, step85096⟩, True.intro⟩, step85097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46628 : Forces 14 118 12 [1,6,10,0,9,4,0,8,0,0,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step25121 : Forces 14 118 11 [1,6,10,0,9,4,0,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step46623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46624⟩, True.intro⟩, True.intro⟩, step46625⟩, True.intro⟩, step46626⟩, step46627⟩, step46628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25122 : Forces 14 118 11 [1,6,0,10,9,4,0,8,0,0,0,2,3] [] Required := by
  refine priced 204 [(13,p 0x6db6cc4a0a92730939441c834618830c2),(1,p 0x6db6ca4a0992730839441c834618830c2),(1,p 0x6db6ca4a0990730839439c834618830c2),(6,p 0x36daa4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step25123 : Forces 14 118 11 [1,6,0,0,9,4,10,8,0,0,0,2,3] [] Required := by
  refine priced 9998 [(497,p 0x6db6cc4a0524e29261292913c618830c2),(221,p 0xdb6a92940d24318818c2),(718,p 0xdaea92940b1c318818c2),(111,p 0xdaa992940b1c318818c2),(166,p 0xa52818c6)] ?_
  decide +kernel

theorem step25124 : Forces 14 118 11 [1,6,0,0,9,4,0,8,10,0,0,2,3] [] Required := by
  refine priced 10003 [(351,p 0x6db35491aa41528e612729134618830c2),(351,p 0x6db35491aa41524e612728f34618830c2),(526,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step46629 : Forces 14 118 12 [1,6,0,0,9,4,0,8,0,10,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step85098 : Forces 14 118 13 [1,6,11,0,9,4,0,8,0,10,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step85099 : Forces 14 118 13 [1,6,11,12,9,4,0,8,0,10,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step160308 : Forces 14 118 15 [1,6,11,0,9,4,12,8,0,10,0,2,3] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step160309 : Forces 14 118 15 [1,6,11,14,9,4,12,8,0,10,0,2,3] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step160310 : Forces 14 118 15 [1,6,11,0,9,4,12,8,14,10,0,2,3] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step160311 : Forces 14 118 15 [1,6,11,0,9,4,12,8,0,10,14,2,3] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step132165 : Forces 14 118 14 [1,6,11,0,9,4,12,8,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step160308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160309⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160310⟩, True.intro⟩, step160311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85100 : Forces 14 118 13 [1,6,11,0,9,4,12,8,0,10,0,2,3] [] Required := by
  refine advance 4 6 ?_ step132165
  decide +kernel

theorem step85101 : Forces 14 118 13 [1,6,11,0,9,4,0,8,12,10,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(185,p 0x6cd5a888e73073942908)] ?_
  decide +kernel

theorem step85102 : Forces 14 118 13 [1,6,11,0,9,4,0,8,0,10,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step46630 : Forces 14 118 12 [1,6,11,0,9,4,0,8,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step85098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85099⟩, True.intro⟩, True.intro⟩, step85100⟩, True.intro⟩, step85101⟩, True.intro⟩, step85102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46631 : Forces 14 118 12 [1,6,0,11,9,4,0,8,0,10,0,2,3] [] Required := by
  refine priced 40 [(2,p 0x366ad46cc4a0a92730939441c834618830c2),(1,p 0x366ad46cb4a0a92730839441c834618830c2),(1,p 0x1b356a2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step46632 : Forces 14 118 12 [1,6,0,0,9,4,11,8,0,10,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1b356a2a5250252712930d24418820c2)] ?_
  decide +kernel

theorem step46633 : Forces 14 118 12 [1,6,0,0,9,4,0,8,11,10,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41528e612728f34618830c2),(370,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step46634 : Forces 14 118 12 [1,6,0,0,9,4,0,8,0,10,11,2,3] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step25125 : Forces 14 118 11 [1,6,0,0,9,4,0,8,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step46629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46630⟩, step46631⟩, True.intro⟩, True.intro⟩, step46632⟩, True.intro⟩, step46633⟩, True.intro⟩, step46634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25126 : Forces 14 118 11 [1,6,0,0,9,4,0,8,0,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x2a4a521ce71218c6)] ?_
  decide +kernel

theorem step13284 : Forces 14 118 10 [1,6,0,0,9,4,0,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step25120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25121⟩, step25122⟩, True.intro⟩, True.intro⟩, step25123⟩, True.intro⟩, step25124⟩, step25125⟩, step25126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13285 : Forces 14 118 10 [1,6,0,0,0,4,9,8,0,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0xdb6a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

theorem step25127 : Forces 14 118 11 [1,6,0,0,0,4,0,8,9,0,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step25128 : Forces 14 118 11 [1,6,10,0,0,4,0,8,9,0,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step46635 : Forces 14 118 12 [1,6,0,10,0,4,0,8,9,0,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step46636 : Forces 14 118 12 [1,6,11,10,0,4,0,8,9,0,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step46637 : Forces 14 118 12 [1,6,0,10,11,4,0,8,9,0,0,2,3] [] Required := by
  refine priced 5002 [(230,p 0x36d9aa48d520a94730939441c834618830c2),(115,p 0x36d9aa48d520a92730839439c834618830c2),(287,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step46638 : Forces 14 118 12 [1,6,0,10,0,4,11,8,9,0,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0xdb65292294822394824418820c2),(834,p 0xdb6529229481e314824418820c2)] ?_
  decide +kernel

theorem step46639 : Forces 14 118 12 [1,6,0,10,0,4,0,8,9,11,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x366ad435691ab41528e626414834618830c2),(1,p 0x1b356a18b49324e61e314824418820c2)] ?_
  decide +kernel

theorem step85103 : Forces 14 118 13 [1,6,0,10,0,4,0,8,9,0,11,2,3] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step160312 : Forces 14 118 15 [1,6,12,10,0,4,0,8,9,0,11,2,3] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step160313 : Forces 14 118 15 [1,6,12,10,14,4,0,8,9,0,11,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step160314 : Forces 14 118 15 [1,6,12,10,0,4,14,8,9,0,11,2,3] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step160315 : Forces 14 118 15 [1,6,12,10,0,4,0,8,9,14,11,2,3] [] Required := by
  refine priced 10003 [(227,p 0xa9473131ca40c51862883142),(228,p 0xa9273111ca40c51862883142),(454,p 0x1324e61e3148),(227,p 0x1120e61e3148),(228,p 0x447398314a)] ?_
  decide +kernel

theorem step132166 : Forces 14 118 14 [1,6,12,10,0,4,0,8,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step160312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160313⟩, True.intro⟩, step160314⟩, True.intro⟩, True.intro⟩, step160315⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85104 : Forces 14 118 13 [1,6,12,10,0,4,0,8,9,0,11,2,3] [] Required := by
  refine advance 10 12 ?_ step132166
  decide +kernel

theorem step85105 : Forces 14 118 13 [1,6,0,10,12,4,0,8,9,0,11,2,3] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step85106 : Forces 14 118 13 [1,6,0,10,0,4,12,8,9,0,11,2,3] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step85107 : Forces 14 118 13 [1,6,0,10,0,4,0,8,9,12,11,2,3] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step46640 : Forces 14 118 12 [1,6,0,10,0,4,0,8,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step85103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85104⟩, True.intro⟩, step85105⟩, True.intro⟩, step85106⟩, True.intro⟩, True.intro⟩, step85107⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25129 : Forces 14 118 11 [1,6,0,10,0,4,0,8,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step46635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46636⟩, True.intro⟩, step46637⟩, True.intro⟩, step46638⟩, True.intro⟩, True.intro⟩, step46639⟩, step46640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25130 : Forces 14 118 11 [1,6,0,0,10,4,0,8,9,0,0,2,3] [] Required := by
  refine priced 10003 [(351,p 0x6db35491aa41528e612729134618830c2),(351,p 0x6db35491aa41524e612728f34618830c2),(526,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step25131 : Forces 14 118 11 [1,6,0,0,0,4,10,8,9,0,0,2,3] [] Required := by
  refine priced 33 [(1,p 0x6db35491aa40b51c528c4d134618830c2),(1,p 0x1b6ca524529044d24418820c2),(1,p 0x1b6ca52452903cd24418820c2),(1,p 0x1b64a52452903cd24418820c2),(1,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step25132 : Forces 14 118 11 [1,6,0,0,0,4,0,8,9,10,0,2,3] [] Required := by
  refine priced 10001 [(526,p 0x6cd5a86ad235682a51cc4cf34618830c2),(527,p 0x366ad42d692649cc3cd24418820c2)] ?_
  decide +kernel

theorem step46641 : Forces 14 118 12 [1,6,0,0,0,4,0,8,9,0,10,2,3] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step46642 : Forces 14 118 12 [1,6,11,0,0,4,0,8,9,0,10,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step132167 : Forces 14 118 14 [1,6,0,11,0,4,0,8,9,0,10,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step160316 : Forces 14 118 15 [1,6,13,11,0,4,0,8,9,0,10,2,3] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step160317 : Forces 14 118 15 [1,6,13,11,14,4,0,8,9,0,10,2,3] [] Required := by
  refine priced 10004 [(667,p 0xd9aa48d520992730839439c8),(2000,p 0x294a1e39cc)] ?_
  decide +kernel

theorem step160318 : Forces 14 118 15 [1,6,13,11,0,4,14,8,9,0,10,2,3] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step160319 : Forces 14 118 15 [1,6,13,11,0,4,0,8,9,14,10,2,3] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step132168 : Forces 14 118 14 [1,6,13,11,0,4,0,8,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step160316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step160317⟩, True.intro⟩, step160318⟩, True.intro⟩, True.intro⟩, step160319⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132169 : Forces 14 118 14 [1,6,0,11,13,4,0,8,9,0,10,2,3] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step132170 : Forces 14 118 14 [1,6,0,11,0,4,13,8,9,0,10,2,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step132171 : Forces 14 118 14 [1,6,0,11,0,4,0,8,9,13,10,2,3] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step85108 : Forces 14 118 13 [1,6,0,11,0,4,0,8,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step132167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132168⟩, True.intro⟩, step132169⟩, True.intro⟩, step132170⟩, True.intro⟩, True.intro⟩, step132171⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46643 : Forces 14 118 12 [1,6,0,11,0,4,0,8,9,0,10,2,3] [] Required := by
  refine advance 10 12 ?_ step85108
  decide +kernel

theorem step46644 : Forces 14 118 12 [1,6,0,0,11,4,0,8,9,0,10,2,3] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step46645 : Forces 14 118 12 [1,6,0,0,0,4,11,8,9,0,10,2,3] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step46646 : Forces 14 118 12 [1,6,0,0,0,4,0,8,9,11,10,2,3] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step25133 : Forces 14 118 11 [1,6,0,0,0,4,0,8,9,0,10,2,3] [] Required := by
  refine splitGap ?_ step46641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46642⟩, step46643⟩, step46644⟩, True.intro⟩, step46645⟩, True.intro⟩, True.intro⟩, step46646⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13286 : Forces 14 118 10 [1,6,0,0,0,4,0,8,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step25127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25128⟩, step25129⟩, step25130⟩, True.intro⟩, step25131⟩, True.intro⟩, True.intro⟩, step25132⟩, step25133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25134 : Forces 14 118 11 [1,6,0,0,0,4,0,8,0,9,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step46647 : Forces 14 118 12 [1,6,10,0,0,4,0,8,0,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step46648 : Forces 14 118 12 [1,6,10,11,0,4,0,8,0,9,0,2,3] [] Required := by
  refine priced 10000 [(435,p 0x366ad46cc4a0a9473111ca40c51862883142),(869,p 0x6cd5a8a94941320e61e3148)] ?_
  decide +kernel

theorem step85109 : Forces 14 118 13 [1,6,10,0,11,4,0,8,0,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step85110 : Forces 14 118 13 [1,6,10,12,11,4,0,8,0,9,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step85111 : Forces 14 118 13 [1,6,10,0,11,4,12,8,0,9,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step85112 : Forces 14 118 13 [1,6,10,0,11,4,0,8,12,9,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(370,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step85113 : Forces 14 118 13 [1,6,10,0,11,4,0,8,0,9,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step46649 : Forces 14 118 12 [1,6,10,0,11,4,0,8,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step85109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85110⟩, True.intro⟩, True.intro⟩, step85111⟩, True.intro⟩, step85112⟩, True.intro⟩, step85113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46650 : Forces 14 118 12 [1,6,10,0,0,4,11,8,0,9,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e25262268841842082102)] ?_
  decide +kernel

theorem step85114 : Forces 14 118 13 [1,6,10,0,0,4,0,8,11,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step85115 : Forces 14 118 13 [1,6,10,12,0,4,0,8,11,9,0,2,3] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step85116 : Forces 14 118 13 [1,6,10,0,12,4,0,8,11,9,0,2,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step85117 : Forces 14 118 13 [1,6,10,0,0,4,12,8,11,9,0,2,3] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step85118 : Forces 14 118 13 [1,6,10,0,0,4,0,8,11,9,12,2,3] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step46651 : Forces 14 118 12 [1,6,10,0,0,4,0,8,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step85114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85115⟩, step85116⟩, True.intro⟩, step85117⟩, True.intro⟩, True.intro⟩, True.intro⟩, step85118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46652 : Forces 14 118 12 [1,6,10,0,0,4,0,8,0,9,11,2,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step25135 : Forces 14 118 11 [1,6,10,0,0,4,0,8,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step46647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step46648⟩, step46649⟩, True.intro⟩, step46650⟩, True.intro⟩, step46651⟩, True.intro⟩, step46652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25136 : Forces 14 118 11 [1,6,0,10,0,4,0,8,0,9,0,2,3] [] Required := by
  refine priced 10002 [(256,p 0x6cd5a8d9a941528e626414834618830c2),(129,p 0x6cd5a8d9a941524e622394834618830c2),(897,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step46653 : Forces 14 118 12 [1,6,0,0,10,4,0,8,0,9,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step85119 : Forces 14 118 13 [1,6,11,0,10,4,0,8,0,9,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step85120 : Forces 14 118 13 [1,6,11,12,10,4,0,8,0,9,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step132172 : Forces 14 118 14 [1,6,11,0,10,4,12,8,0,9,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132173 : Forces 14 118 14 [1,6,11,13,10,4,12,8,0,9,0,2,3] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step132174 : Forces 14 118 14 [1,6,11,0,10,4,12,8,13,9,0,2,3] [] Required := by
  refine priced 10002 [(625,p 0x1b356a1ab48d5a088c41862083102),(417,p 0x1b356a162106)] ?_
  decide +kernel

theorem step132175 : Forces 14 118 14 [1,6,11,0,10,4,12,8,0,9,13,2,3] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step85121 : Forces 14 118 13 [1,6,11,0,10,4,12,8,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step132172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132173⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132174⟩, True.intro⟩, step132175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85122 : Forces 14 118 13 [1,6,11,0,10,4,0,8,12,9,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x1b356a1ab48d5a0a94730939478c41862083102),(185,p 0x6cd5a888e73073942908)] ?_
  decide +kernel

theorem step85123 : Forces 14 118 13 [1,6,11,0,10,4,0,8,0,9,12,2,3] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step46654 : Forces 14 118 12 [1,6,11,0,10,4,0,8,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step85119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85120⟩, True.intro⟩, True.intro⟩, step85121⟩, True.intro⟩, step85122⟩, True.intro⟩, step85123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46655 : Forces 14 118 12 [1,6,0,11,10,4,0,8,0,9,0,2,3] [] Required := by
  refine priced 40 [(2,p 0x366ad46cc4a0a92730939441c834618830c2),(1,p 0x366ad46cb4a0a92730839441c834618830c2),(1,p 0x1b356a2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step46656 : Forces 14 118 12 [1,6,0,0,10,4,11,8,0,9,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1b356a2a5250252712930d24418820c2)] ?_
  decide +kernel

theorem step46657 : Forces 14 118 12 [1,6,0,0,10,4,0,8,11,9,0,2,3] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41528e612728f34618830c2),(370,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step46658 : Forces 14 118 12 [1,6,0,0,10,4,0,8,0,9,11,2,3] [] Required := by
  refine priced 5 [(1,p 0xa92941120e60e728d24318818c2),(1,p 0x25291218c6)] ?_
  decide +kernel

theorem step25137 : Forces 14 118 11 [1,6,0,0,10,4,0,8,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step46653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46654⟩, step46655⟩, True.intro⟩, True.intro⟩, step46656⟩, True.intro⟩, step46657⟩, True.intro⟩, step46658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25138 : Forces 14 118 11 [1,6,0,0,0,4,10,8,0,9,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

theorem step25139 : Forces 14 118 11 [1,6,0,0,0,4,0,8,10,9,0,2,3] [] Required := by
  refine priced 10001 [(526,p 0x6cd5a86ad235682a51cc4cf34618830c2),(527,p 0x366ad42d692649cc3cd24418820c2)] ?_
  decide +kernel

theorem step25140 : Forces 14 118 11 [1,6,0,0,0,4,0,8,0,9,10,2,3] [] Required := by
  refine priced 10001 [(667,p 0x1929282641cc3cd24418820c2),(333,p 0x1529282641cc3cd24418820c2),(667,p 0x1529282241cc3cd24318818c2),(333,p 0x1525281e39cc34d24318818c2)] ?_
  decide +kernel

theorem step13287 : Forces 14 118 10 [1,6,0,0,0,4,0,8,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step25134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25135⟩, step25136⟩, step25137⟩, True.intro⟩, step25138⟩, True.intro⟩, step25139⟩, True.intro⟩, step25140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25141 : Forces 14 118 11 [1,6,0,0,0,4,0,8,0,0,9,2,3] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step25142 : Forces 14 118 11 [1,6,10,0,0,4,0,8,0,0,9,2,3] [] Required := by
  refine priced 10002 [(1429,p 0x36a94941320e61e68841842082102),(1428,p 0x2a4a521ce71a2108)] ?_
  decide +kernel

theorem step85124 : Forces 14 118 13 [1,6,0,10,0,4,0,8,0,0,9,2,3] [12] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step85125 : Forces 14 118 13 [1,6,12,10,0,4,0,8,0,0,9,2,3] [] Required := by
  refine priced 11 [(2,p 0x36a92941120e61a3148),(1,p 0xaa64a50447398314a),(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step85126 : Forces 14 118 13 [1,6,0,10,12,4,0,8,0,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0xa92948739c18c6)] ?_
  decide +kernel

theorem step85127 : Forces 14 118 13 [1,6,0,10,0,4,12,8,0,0,9,2,3] [] Required := by
  refine priced 10 [(1,p 0xdaa4a5025271e314824418820c2),(1,p 0x6d525281e314824318818c2)] ?_
  decide +kernel

theorem step132176 : Forces 14 118 14 [1,6,0,10,0,4,0,8,12,0,9,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step132177 : Forces 14 118 14 [1,6,13,10,0,4,0,8,12,0,9,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step173513 : Forces 14 118 16 [1,6,0,10,13,4,0,8,12,0,9,2,3] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step180588 : Forces 14 118 17 [1,6,15,10,13,4,0,8,12,0,9,2,3] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c8),(2,p 0x6ca52452904c839839ca),(2,p 0x294a2239cc)] ?_
  decide +kernel

theorem step180589 : Forces 14 118 17 [1,6,15,10,13,4,16,8,12,0,9,2,3] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step180590 : Forces 14 118 17 [1,6,15,10,13,4,0,8,12,16,9,2,3] [] Required := by
  refine collision 3 6 9 12 27 ?_
  decide +kernel

theorem step173514 : Forces 14 118 16 [1,6,15,10,13,4,0,8,12,0,9,2,3] [] Required := by
  refine splitGap ?_ step180588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180589⟩, True.intro⟩, True.intro⟩, step180590⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173515 : Forces 14 118 16 [1,6,0,10,13,4,15,8,12,0,9,2,3] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step173516 : Forces 14 118 16 [1,6,0,10,13,4,0,8,12,15,9,2,3] [] Required := by
  refine collision 3 6 8 10 27 ?_
  decide +kernel

theorem step160320 : Forces 14 118 15 [1,6,0,10,13,4,0,8,12,0,9,2,3] [] Required := by
  refine splitGap ?_ step173513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173514⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173515⟩, True.intro⟩, True.intro⟩, step173516⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132178 : Forces 14 118 14 [1,6,0,10,13,4,0,8,12,0,9,2,3] [] Required := by
  refine advance 10 13 ?_ step160320
  decide +kernel

theorem step173517 : Forces 14 118 16 [1,6,0,10,0,4,13,8,12,0,9,2,3] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step173518 : Forces 14 118 16 [1,6,15,10,0,4,13,8,12,0,9,2,3] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step173519 : Forces 14 118 16 [1,6,0,10,15,4,13,8,12,0,9,2,3] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step173520 : Forces 14 118 16 [1,6,0,10,0,4,13,8,12,15,9,2,3] [] Required := by
  refine priced 16 [(2,p 0x1e314824418820c2),(1,p 0x1a294824318818c2)] ?_
  decide +kernel

theorem step160321 : Forces 14 118 15 [1,6,0,10,0,4,13,8,12,0,9,2,3] [] Required := by
  refine splitGap ?_ step173517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173518⟩, True.intro⟩, step173519⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173520⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132179 : Forces 14 118 14 [1,6,0,10,0,4,13,8,12,0,9,2,3] [] Required := by
  refine advance 10 13 ?_ step160321
  decide +kernel

theorem step132180 : Forces 14 118 14 [1,6,0,10,0,4,0,8,12,13,9,2,3] [] Required := by
  refine priced 10002 [(31,p 0x1528e622394834518828c2),(550,p 0x1524e622394834518828c2),(31,p 0x1524e62231482c418820c2),(137,p 0x1320e61e31482c418820c2),(352,p 0x1320e61e314824418820c2),(107,p 0x1120e61e294824318818c2),(31,p 0x3c7398294a1c318818c2),(351,p 0xe738529418c6),(31,p 0x18c6)] ?_
  decide +kernel

theorem step85128 : Forces 14 118 13 [1,6,0,10,0,4,0,8,12,0,9,2,3] [] Required := by
  refine splitGap ?_ step132176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132177⟩, True.intro⟩, step132178⟩, True.intro⟩, step132179⟩, True.intro⟩, True.intro⟩, step132180⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85129 : Forces 14 118 13 [1,6,0,10,0,4,0,8,0,12,9,2,3] [] Required := by
  refine priced 4 [(1,p 0xa92941120e61a314824318818c2)] ?_
  decide +kernel

theorem step46659 : Forces 14 118 12 [1,6,0,10,0,4,0,8,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step85124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85125⟩, True.intro⟩, step85126⟩, True.intro⟩, step85127⟩, True.intro⟩, step85128⟩, step85129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25143 : Forces 14 118 11 [1,6,0,10,0,4,0,8,0,0,9,2,3] [] Required := by
  refine advance 10 12 ?_ step46659
  decide +kernel

theorem step25144 : Forces 14 118 11 [1,6,0,0,10,4,0,8,0,0,9,2,3] [] Required := by
  refine collision 4 6 10 13 14 ?_
  decide +kernel

theorem step25145 : Forces 14 118 11 [1,6,0,0,0,4,10,8,0,0,9,2,3] [] Required := by
  refine collision 5 7 10 13 14 ?_
  decide +kernel

theorem step85130 : Forces 14 118 13 [1,6,0,0,0,4,0,8,10,0,9,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step85131 : Forces 14 118 13 [1,6,12,0,0,4,0,8,10,0,9,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step132181 : Forces 14 118 14 [1,6,0,12,0,4,0,8,10,0,9,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step132182 : Forces 14 118 14 [1,6,13,12,0,4,0,8,10,0,9,2,3] [] Required := by
  refine priced 10 [(1,p 0x1b314914a41320e61e3148),(2,p 0x52943c7398314a),(1,p 0x294a)] ?_
  decide +kernel

theorem step132183 : Forces 14 118 14 [1,6,0,12,13,4,0,8,10,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0x14a50739c18c6)] ?_
  decide +kernel

theorem step132184 : Forces 14 118 14 [1,6,0,12,0,4,13,8,10,0,9,2,3] [] Required := by
  refine priced 9998 [(833,p 0x366a92294822314824418820c2),(1250,p 0xa528314a1c318818c2),(1250,p 0x14a50629418c6)] ?_
  decide +kernel

theorem step132185 : Forces 14 118 14 [1,6,0,12,0,4,0,8,10,13,9,2,3] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step85132 : Forces 14 118 13 [1,6,0,12,0,4,0,8,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step132181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step132182⟩, True.intro⟩, step132183⟩, True.intro⟩, step132184⟩, True.intro⟩, True.intro⟩, step132185⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85133 : Forces 14 118 13 [1,6,0,0,12,4,0,8,10,0,9,2,3] [] Required := by
  refine priced 1 [(1,p 0x52941ce71218c6)] ?_
  decide +kernel

theorem step85134 : Forces 14 118 13 [1,6,0,0,0,4,12,8,10,0,9,2,3] [] Required := by
  refine priced 9999 [(952,p 0x6cd52452903cd24418820c2),(1429,p 0x52943491c318818c2),(2381,p 0x162108)] ?_
  decide +kernel

theorem step85135 : Forces 14 118 13 [1,6,0,0,0,4,0,8,10,12,9,2,3] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step46660 : Forces 14 118 12 [1,6,0,0,0,4,0,8,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step85130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85131⟩, step85132⟩, step85133⟩, True.intro⟩, step85134⟩, True.intro⟩, True.intro⟩, step85135⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25146 : Forces 14 118 11 [1,6,0,0,0,4,0,8,10,0,9,2,3] [] Required := by
  refine advance 10 12 ?_ step46660
  decide +kernel

theorem step25147 : Forces 14 118 11 [1,6,0,0,0,4,0,8,0,10,9,2,3] [] Required := by
  refine priced 10001 [(667,p 0x1929282641cc3cd24418820c2),(333,p 0x1529282641cc3cd24418820c2),(667,p 0x1529282241cc3cd24318818c2),(333,p 0x1525281e39cc34d24318818c2)] ?_
  decide +kernel

theorem step13288 : Forces 14 118 10 [1,6,0,0,0,4,0,8,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step25141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25142⟩, step25143⟩, step25144⟩, True.intro⟩, step25145⟩, True.intro⟩, step25146⟩, step25147⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13289 : Forces 14 118 10 [1,6,0,0,0,4,0,0,8,0,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa49cc44f34518828c2),(2,p 0x1b6ca524aa641cc3cd24418820c2),(2,p 0x6ca5289a239cc3491c318818c2)] ?_
  decide +kernel

end Pure14L118
