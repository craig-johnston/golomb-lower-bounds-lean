import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step19032 : Forces 14 118 10 [1,7,0,0,0,5,0,3,0,0,0,4,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a49cc44f34518828c2),(2,p 0x1b6d529282641cc3cd24418820c2),(2,p 0x1b55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step35955 : Forces 14 118 11 [1,7,9,0,0,5,0,3,0,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e62278c41852082902),(2,p 0xdb6a94941320e61e68841842082102),(2,p 0xdaa99294111ce61a2108)] ?_
  decide +kernel

theorem step35956 : Forces 14 118 11 [1,7,9,10,0,5,0,3,0,0,0,4,2] [] Required := by
  refine priced 9999 [(833,p 0x1b6d529282641cc3462902946),(834,p 0x1b5d529282641cc3462902946),(416,p 0xdaea94941120e61a3148)] ?_
  decide +kernel

theorem step68227 : Forces 14 118 12 [1,7,9,0,10,5,0,3,0,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step68228 : Forces 14 118 12 [1,7,9,11,10,5,0,3,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step68229 : Forces 14 118 12 [1,7,9,0,10,5,11,3,0,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step68230 : Forces 14 118 12 [1,7,9,0,10,5,0,3,11,0,0,4,2] [] Required := by
  refine priced 10004 [(667,p 0x36d9aa48d520a94730939488c41862083102),(666,p 0xd94a50839c2108)] ?_
  decide +kernel

theorem step114659 : Forces 14 118 13 [1,7,9,0,10,5,0,3,0,11,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step114660 : Forces 14 118 13 [1,7,9,12,10,5,0,3,0,11,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step114661 : Forces 14 118 13 [1,7,9,0,10,5,12,3,0,11,0,4,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step114662 : Forces 14 118 13 [1,7,9,0,10,5,0,3,12,11,0,4,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step114663 : Forces 14 118 13 [1,7,9,0,10,5,0,3,0,11,12,4,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step68231 : Forces 14 118 12 [1,7,9,0,10,5,0,3,0,11,0,4,2] [] Required := by
  refine splitGap ?_ step114659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114660⟩, True.intro⟩, True.intro⟩, step114661⟩, True.intro⟩, step114662⟩, True.intro⟩, step114663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68232 : Forces 14 118 12 [1,7,9,0,10,5,0,3,0,0,11,4,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step35957 : Forces 14 118 11 [1,7,9,0,10,5,0,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step68227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68228⟩, True.intro⟩, True.intro⟩, step68229⟩, True.intro⟩, step68230⟩, step68231⟩, step68232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35958 : Forces 14 118 11 [1,7,9,0,0,5,10,3,0,0,0,4,2] [] Required := by
  refine priced 10002 [(714,p 0x6db54a4a0524e25262268a41842082102),(715,p 0x36caa525025271e68841842082102),(714,p 0x1b55325281a2108)] ?_
  decide +kernel

theorem step68233 : Forces 14 118 12 [1,7,9,0,0,5,0,3,10,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step68234 : Forces 14 118 12 [1,7,9,11,0,5,0,3,10,0,0,4,2] [] Required := by
  refine priced 137 [(1,p 0x36d9aa48d520a94731320a40c51862883142),(4,p 0x36d9aa48d520a92731118a40c51862883142),(17,p 0x6d7294914a41320e61a3148),(3,p 0xd94a50739c314a)] ?_
  decide +kernel

theorem step68235 : Forces 14 118 12 [1,7,9,0,11,5,0,3,10,0,0,4,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step68236 : Forces 14 118 12 [1,7,9,0,0,5,11,3,10,0,0,4,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step68237 : Forces 14 118 12 [1,7,9,0,0,5,0,3,10,11,0,4,2] [] Required := by
  refine priced 10000 [(625,p 0x366ad435691ab41528e62668c41862083102),(104,p 0x366ad435691ab41528e62268c41852082902),(417,p 0x6ad64c83986922106)] ?_
  decide +kernel

theorem step68238 : Forces 14 118 12 [1,7,9,0,0,5,0,3,10,0,11,4,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step35959 : Forces 14 118 11 [1,7,9,0,0,5,0,3,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step68233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68234⟩, step68235⟩, True.intro⟩, step68236⟩, True.intro⟩, True.intro⟩, step68237⟩, step68238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68239 : Forces 14 118 12 [1,7,9,0,0,5,0,3,0,10,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step68240 : Forces 14 118 12 [1,7,9,11,0,5,0,3,0,10,0,4,2] [] Required := by
  refine priced 10000 [(353,p 0x366ad46cd4a0a94731320a40c51862883142),(118,p 0xd9ab51729282641cc3c62902946),(705,p 0x6cd5a8a94941320e61e3148),(118,p 0x6cd5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step68241 : Forces 14 118 12 [1,7,9,0,11,5,0,3,0,10,0,4,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step68242 : Forces 14 118 12 [1,7,9,0,0,5,11,3,0,10,0,4,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step68243 : Forces 14 118 12 [1,7,9,0,0,5,0,3,11,10,0,4,2] [] Required := by
  refine priced 102 [(4,p 0x366ad435691ab41528e62688c41862083102),(3,p 0x366ad435691ab41528e62268c41852082902),(2,p 0xd9ab51324e61a68841842082102),(2,p 0x6ad64483986922106)] ?_
  decide +kernel

theorem step68244 : Forces 14 118 12 [1,7,9,0,0,5,0,3,0,10,11,4,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step35960 : Forces 14 118 11 [1,7,9,0,0,5,0,3,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step68239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68240⟩, step68241⟩, True.intro⟩, step68242⟩, True.intro⟩, step68243⟩, True.intro⟩, step68244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35961 : Forces 14 118 11 [1,7,9,0,0,5,0,3,0,0,10,4,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step19033 : Forces 14 118 10 [1,7,9,0,0,5,0,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step35955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35956⟩, step35957⟩, True.intro⟩, step35958⟩, True.intro⟩, step35959⟩, step35960⟩, step35961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35962 : Forces 14 118 11 [1,7,0,9,0,5,0,3,0,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e622394834518828c2),(2,p 0xdb6a94941320e61e314824418820c2),(2,p 0x36aa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step35963 : Forces 14 118 11 [1,7,10,9,0,5,0,3,0,0,0,4,2] [] Required := by
  refine priced 9999 [(833,p 0x1b6d529282641cc3462902946),(834,p 0x1b5d529282641cc3462902946),(416,p 0xdaea94941120e61a3148)] ?_
  decide +kernel

theorem step35964 : Forces 14 118 11 [1,7,0,9,10,5,0,3,0,0,0,4,2] [] Required := by
  refine priced 10001 [(645,p 0x6db6cc4a0a92730939441c834618830c2),(323,p 0x36daa52504c839841ca2c418820c2),(322,p 0x2e5294)] ?_
  decide +kernel

theorem step35965 : Forces 14 118 11 [1,7,0,9,0,5,10,3,0,0,0,4,2] [] Required := by
  refine priced 9998 [(96,p 0x6db6cd4a0524e292626414834518828c2),(385,p 0x6db54a4a04a4e25262241482c418820c2),(961,p 0x6db54a4a04a4e25261e314824418820c2),(96,p 0x36daa525025271e314824418820c2)] ?_
  decide +kernel

theorem step68245 : Forces 14 118 12 [1,7,0,9,0,5,0,3,10,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step68246 : Forces 14 118 12 [1,7,11,9,0,5,0,3,10,0,0,4,2] [] Required := by
  refine priced 10001 [(435,p 0x36d9aa48d520a94731320a40c51862883142),(145,p 0x6db2d4914a41320e61a3148),(724,p 0x6d7294914a41320e61a3148)] ?_
  decide +kernel

theorem step68247 : Forces 14 118 12 [1,7,0,9,11,5,0,3,10,0,0,4,2] [] Required := by
  refine priced 10002 [(341,p 0x36d9aa48d520b94730939441c834618830c2),(341,p 0x36d9aa48d520a92730939439c834618830c2),(113,p 0x1b294a2641cc24318818c2),(341,p 0x6ca52841ce1c318818c2),(114,p 0xb5ac41ce1c318818c2)] ?_
  decide +kernel

theorem step68248 : Forces 14 118 12 [1,7,0,9,0,5,11,3,10,0,0,4,2] [] Required := by
  refine priced 9997 [(476,p 0x36d9aa48d5205a8e294626414834618830c2),(714,p 0xdae529229481a294824418820c2),(715,p 0xb5ac294a)] ?_
  decide +kernel

theorem step68249 : Forces 14 118 12 [1,7,0,9,0,5,0,3,10,11,0,4,2] [] Required := by
  refine priced 10002 [(38,p 0x366ad435691ab41728e622414834618830c2),(537,p 0x366ad435691ab41528e622414834618830c2),(38,p 0x366ad435691ab41528e62241482c518828c2),(153,p 0x366ad4316916b41524e61a314824418820c2),(307,p 0xd96b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step114664 : Forces 14 118 13 [1,7,0,9,0,5,0,3,10,0,11,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step168668 : Forces 14 118 15 [1,7,12,9,0,5,0,3,10,0,11,4,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step168669 : Forces 14 118 15 [1,7,12,9,14,5,0,3,10,0,11,4,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step168670 : Forces 14 118 15 [1,7,12,9,0,5,14,3,10,0,11,4,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step168671 : Forces 14 118 15 [1,7,12,9,0,5,0,3,10,14,11,4,2] [] Required := by
  refine collision 0 4 9 12 29 ?_
  decide +kernel

theorem step151090 : Forces 14 118 14 [1,7,12,9,0,5,0,3,10,0,11,4,2] [] Required := by
  refine splitGap ?_ step168668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168669⟩, True.intro⟩, step168670⟩, True.intro⟩, True.intro⟩, step168671⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step114665 : Forces 14 118 13 [1,7,12,9,0,5,0,3,10,0,11,4,2] [] Required := by
  refine advance 7 9 ?_ step151090
  decide +kernel

theorem step114666 : Forces 14 118 13 [1,7,0,9,12,5,0,3,10,0,11,4,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step114667 : Forces 14 118 13 [1,7,0,9,0,5,12,3,10,0,11,4,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step114668 : Forces 14 118 13 [1,7,0,9,0,5,0,3,10,12,11,4,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step68250 : Forces 14 118 12 [1,7,0,9,0,5,0,3,10,0,11,4,2] [] Required := by
  refine splitGap ?_ step114664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114665⟩, True.intro⟩, step114666⟩, True.intro⟩, step114667⟩, True.intro⟩, True.intro⟩, step114668⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35966 : Forces 14 118 11 [1,7,0,9,0,5,0,3,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step68245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68246⟩, True.intro⟩, step68247⟩, True.intro⟩, step68248⟩, True.intro⟩, True.intro⟩, step68249⟩, step68250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35967 : Forces 14 118 11 [1,7,0,9,0,5,0,3,0,10,0,4,2] [] Required := by
  refine priced 10000 [(353,p 0x6cd5a8d9a941528e626414834618830c2),(118,p 0x6cd5a8a94941320e61e31482c418820c2),(705,p 0x6cd5a8a94941320e61e314824418820c2),(118,p 0x6cd5a8a94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step68251 : Forces 14 118 12 [1,7,0,9,0,5,0,3,0,0,10,4,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step68252 : Forces 14 118 12 [1,7,11,9,0,5,0,3,0,0,10,4,2] [] Required := by
  refine priced 10000 [(476,p 0x6d529282641cc3462902946),(476,p 0x36a94941120e61a3148),(1429,p 0x2ea92941120e61a3148)] ?_
  decide +kernel

theorem step68253 : Forces 14 118 12 [1,7,0,9,11,5,0,3,0,0,10,4,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step68254 : Forces 14 118 12 [1,7,0,9,0,5,11,3,0,0,10,4,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step68255 : Forces 14 118 12 [1,7,0,9,0,5,0,3,11,0,10,4,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step68256 : Forces 14 118 12 [1,7,0,9,0,5,0,3,0,11,10,4,2] [] Required := by
  refine priced 10001 [(294,p 0xd9a941728e626414834618830c2),(588,p 0xa94941320e61e314824418820c2),(589,p 0xa94941120e61a314824418818c2)] ?_
  decide +kernel

theorem step35968 : Forces 14 118 11 [1,7,0,9,0,5,0,3,0,0,10,4,2] [] Required := by
  refine splitGap ?_ step68251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68252⟩, True.intro⟩, step68253⟩, True.intro⟩, step68254⟩, True.intro⟩, step68255⟩, step68256⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19034 : Forces 14 118 10 [1,7,0,9,0,5,0,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step35962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35963⟩, True.intro⟩, step35964⟩, True.intro⟩, step35965⟩, True.intro⟩, step35966⟩, step35967⟩, step35968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35969 : Forces 14 118 11 [1,7,0,0,9,5,0,3,0,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step68257 : Forces 14 118 12 [1,7,10,0,9,5,0,3,0,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step68258 : Forces 14 118 12 [1,7,10,11,9,5,0,3,0,0,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step68259 : Forces 14 118 12 [1,7,10,0,9,5,11,3,0,0,0,4,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step68260 : Forces 14 118 12 [1,7,10,0,9,5,0,3,11,0,0,4,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step114669 : Forces 14 118 13 [1,7,10,0,9,5,0,3,0,11,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step114670 : Forces 14 118 13 [1,7,10,12,9,5,0,3,0,11,0,4,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step114671 : Forces 14 118 13 [1,7,10,0,9,5,12,3,0,11,0,4,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step114672 : Forces 14 118 13 [1,7,10,0,9,5,0,3,12,11,0,4,2] [] Required := by
  refine priced 25 [(2,p 0x1b356a1ab48d5a0a94730939468c41862083102),(1,p 0x5ad64473982108)] ?_
  decide +kernel

theorem step114673 : Forces 14 118 13 [1,7,10,0,9,5,0,3,0,11,12,4,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step68261 : Forces 14 118 12 [1,7,10,0,9,5,0,3,0,11,0,4,2] [] Required := by
  refine splitGap ?_ step114669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114670⟩, True.intro⟩, True.intro⟩, step114671⟩, True.intro⟩, step114672⟩, True.intro⟩, step114673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68262 : Forces 14 118 12 [1,7,10,0,9,5,0,3,0,0,11,4,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step35970 : Forces 14 118 11 [1,7,10,0,9,5,0,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step68257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68258⟩, True.intro⟩, True.intro⟩, step68259⟩, True.intro⟩, step68260⟩, step68261⟩, step68262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35971 : Forces 14 118 11 [1,7,0,10,9,5,0,3,0,0,0,4,2] [] Required := by
  refine priced 10001 [(645,p 0x6db6cc4a0a92730939441c834618830c2),(323,p 0x36daa52504c839841ca2c418820c2),(322,p 0x2e5294)] ?_
  decide +kernel

theorem step35972 : Forces 14 118 11 [1,7,0,0,9,5,10,3,0,0,0,4,2] [] Required := by
  refine priced 9996 [(165,p 0x6db6cd4a06a4e2d2614929344818840c2),(827,p 0x1b6d5292812938d24418820c2),(82,p 0x1b655292812938d24318818c2),(248,p 0x1b5d5292812938b24318818c2),(248,p 0x1b5d3252812938b1c318818c2)] ?_
  decide +kernel

theorem step35973 : Forces 14 118 11 [1,7,0,0,9,5,0,3,10,0,0,4,2] [] Required := by
  refine priced 9997 [(78,p 0x6db35491aa41728e614729134618830c2),(155,p 0x6db35491aa41528e612729134618830c2),(312,p 0x6db35491aa41524e612729134618830c2),(155,p 0x6db35491aa41524e612728d34618830c2),(506,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step35974 : Forces 14 118 11 [1,7,0,0,9,5,0,3,0,10,0,4,2] [] Required := by
  refine priced 10002 [(463,p 0x6cd5a8d9a941528e612729134618830c2),(93,p 0x6cd5a8a94941320e610728d2c418820c2),(92,p 0x6cd5a8a94941120e610728d2c418820c2),(556,p 0x6cd5a8a94941120e60e728d24318818c2)] ?_
  decide +kernel

theorem step35975 : Forces 14 118 11 [1,7,0,0,9,5,0,3,0,0,10,4,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step19035 : Forces 14 118 10 [1,7,0,0,9,5,0,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step35969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35970⟩, step35971⟩, True.intro⟩, True.intro⟩, step35972⟩, True.intro⟩, step35973⟩, step35974⟩, step35975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19036 : Forces 14 118 10 [1,7,0,0,0,5,9,3,0,0,0,4,2] [] Required := by
  refine priced 10002 [(444,p 0xdb6a94940a49c4a4c44f24418820c2),(445,p 0xdb6a94940949c4a4c44f24418820c2),(222,p 0xdb6a94940949c4a4c44d24418820c2),(222,p 0xdb6a94940949c4a4c44b24418820c2),(223,p 0x6db54a4a04a4e3cb24418820c2),(222,p 0x36aa64a503491c318818c2)] ?_
  decide +kernel

theorem step35976 : Forces 14 118 11 [1,7,0,0,0,5,0,3,9,0,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step68263 : Forces 14 118 12 [1,7,10,0,0,5,0,3,9,0,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e62278c41852082902),(2,p 0x6db294914a41320e61e68841842082102),(2,p 0xd94a5111ce61a2108)] ?_
  decide +kernel

theorem step68264 : Forces 14 118 12 [1,7,10,11,0,5,0,3,9,0,0,4,2] [] Required := by
  refine priced 10005 [(455,p 0x36d9aa48d520a94731320a40c51862883142),(681,p 0x6d9294914a41320e61a3148),(228,p 0x365294447398314a),(454,p 0x5ad6)] ?_
  decide +kernel

theorem step68265 : Forces 14 118 12 [1,7,10,0,11,5,0,3,9,0,0,4,2] [] Required := by
  refine priced 10002 [(341,p 0x36d9aa48d520b94730939488c41862083102),(341,p 0x36d9aa48d520a92730939478c41862083102),(113,p 0xd94a51320e6162106),(341,p 0xd94a50839c2108),(114,p 0x16b58839c2108)] ?_
  decide +kernel

theorem step68266 : Forces 14 118 12 [1,7,10,0,0,5,11,3,9,0,0,4,2] [] Required := by
  refine priced 4 [(1,p 0x36b94a48a5207962106)] ?_
  decide +kernel

theorem step68267 : Forces 14 118 12 [1,7,10,0,0,5,0,3,9,11,0,4,2] [] Required := by
  refine priced 102 [(4,p 0x366ad435691ab41528e62688c41862083102),(3,p 0x366ad435691ab41528e62268c41852082902),(2,p 0xd9ab51324e61a68841842082102),(2,p 0x6ad64483986922106)] ?_
  decide +kernel

theorem step68268 : Forces 14 118 12 [1,7,10,0,0,5,0,3,9,0,11,4,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step35977 : Forces 14 118 11 [1,7,10,0,0,5,0,3,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step68263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68264⟩, step68265⟩, True.intro⟩, step68266⟩, True.intro⟩, True.intro⟩, step68267⟩, step68268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35978 : Forces 14 118 11 [1,7,0,10,0,5,0,3,9,0,0,4,2] [] Required := by
  refine priced 10006 [(556,p 0x6db35491aa41528e626414834618830c2),(347,p 0x6db294914a41324e61a314824418820c2),(139,p 0x3652944c8398314a24318818c2),(694,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step35979 : Forces 14 118 11 [1,7,0,0,10,5,0,3,9,0,0,4,2] [] Required := by
  refine priced 9997 [(78,p 0x6db35491aa41728e614729134618830c2),(155,p 0x6db35491aa41528e612729134618830c2),(312,p 0x6db35491aa41524e612729134618830c2),(155,p 0x6db35491aa41524e612728d34618830c2),(506,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step35980 : Forces 14 118 11 [1,7,0,0,0,5,10,3,9,0,0,4,2] [] Required := by
  refine priced 10007 [(99,p 0x6db35491aa40d51c6a8c55334518828c2),(541,p 0x36d94a48a520528e44d24418820c2),(247,p 0x36b94a48a520528e44d24418820c2),(542,p 0x1b5ca52452903cd24418820c2),(344,p 0x3652943491c318818c2),(394,p 0x19294a162108)] ?_
  decide +kernel

theorem step35981 : Forces 14 118 11 [1,7,0,0,0,5,0,3,9,10,0,4,2] [] Required := by
  refine priced 10004 [(444,p 0x6cd5a86ad235682a51cc4cf34618830c2),(190,p 0x6cd5a86ad235682a49cc44d34518828c2),(152,p 0x366ad42d692a49cc44d24418820c2),(266,p 0x1b2d6a2641cc34b24418820c2),(89,p 0x356b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step68269 : Forces 14 118 12 [1,7,0,0,0,5,0,3,9,0,10,4,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step68270 : Forces 14 118 12 [1,7,11,0,0,5,0,3,9,0,10,4,2] [] Required := by
  refine priced 9998 [(476,p 0x1b35491aa41524e62268c41852082902),(238,p 0x1b2d4914a41324e61a68841842082102),(2143,p 0x529420e71a2108),(1667,p 0x2108)] ?_
  decide +kernel

theorem step151091 : Forces 14 118 14 [1,7,0,11,0,5,0,3,9,0,10,4,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step177876 : Forces 14 118 16 [1,7,13,11,0,5,0,3,9,0,10,4,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step177877 : Forces 14 118 16 [1,7,13,11,15,5,0,3,9,0,10,4,2] [] Required := by
  refine collision 1 3 4 6 20 ?_
  decide +kernel

theorem step177878 : Forces 14 118 16 [1,7,13,11,0,5,15,3,9,0,10,4,2] [] Required := by
  refine collision 0 4 5 9 32 ?_
  decide +kernel

theorem step177879 : Forces 14 118 16 [1,7,13,11,0,5,0,3,9,15,10,4,2] [] Required := by
  refine collision 1 4 9 13 31 ?_
  decide +kernel

theorem step168672 : Forces 14 118 15 [1,7,13,11,0,5,0,3,9,0,10,4,2] [] Required := by
  refine splitGap ?_ step177876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177877⟩, True.intro⟩, step177878⟩, True.intro⟩, True.intro⟩, step177879⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step151092 : Forces 14 118 14 [1,7,13,11,0,5,0,3,9,0,10,4,2] [] Required := by
  refine advance 10 12 ?_ step168672
  decide +kernel

theorem step151093 : Forces 14 118 14 [1,7,0,11,13,5,0,3,9,0,10,4,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(185,p 0x1529492641cc24418820c2)] ?_
  decide +kernel

theorem step151094 : Forces 14 118 14 [1,7,0,11,0,5,13,3,9,0,10,4,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step151095 : Forces 14 118 14 [1,7,0,11,0,5,0,3,9,13,10,4,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step114674 : Forces 14 118 13 [1,7,0,11,0,5,0,3,9,0,10,4,2] [] Required := by
  refine splitGap ?_ step151091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step151092⟩, True.intro⟩, step151093⟩, True.intro⟩, step151094⟩, True.intro⟩, True.intro⟩, step151095⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68271 : Forces 14 118 12 [1,7,0,11,0,5,0,3,9,0,10,4,2] [] Required := by
  refine advance 7 9 ?_ step114674
  decide +kernel

theorem step68272 : Forces 14 118 12 [1,7,0,0,11,5,0,3,9,0,10,4,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step68273 : Forces 14 118 12 [1,7,0,0,0,5,11,3,9,0,10,4,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step68274 : Forces 14 118 12 [1,7,0,0,0,5,0,3,9,11,10,4,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step35982 : Forces 14 118 11 [1,7,0,0,0,5,0,3,9,0,10,4,2] [] Required := by
  refine splitGap ?_ step68269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68270⟩, step68271⟩, step68272⟩, True.intro⟩, step68273⟩, True.intro⟩, True.intro⟩, step68274⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19037 : Forces 14 118 10 [1,7,0,0,0,5,0,3,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step35976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35977⟩, step35978⟩, step35979⟩, True.intro⟩, step35980⟩, True.intro⟩, True.intro⟩, step35981⟩, step35982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35983 : Forces 14 118 11 [1,7,0,0,0,5,0,3,0,9,0,4,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step68275 : Forces 14 118 12 [1,7,10,0,0,5,0,3,0,9,0,4,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step68276 : Forces 14 118 12 [1,7,10,11,0,5,0,3,0,9,0,4,2] [] Required := by
  refine priced 10000 [(353,p 0x366ad46cd4a0a94731320a40c51862883142),(118,p 0xd9ab51729282641cc3c62902946),(705,p 0x6cd5a8a94941320e61e3148),(118,p 0x6cd5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step114675 : Forces 14 118 13 [1,7,10,0,11,5,0,3,0,9,0,4,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step114676 : Forces 14 118 13 [1,7,10,12,11,5,0,3,0,9,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x366ad46cb4a0a92730839439c8),(1,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step114677 : Forces 14 118 13 [1,7,10,0,11,5,12,3,0,9,0,4,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step114678 : Forces 14 118 13 [1,7,10,0,11,5,0,3,12,9,0,4,2] [] Required := by
  refine priced 25 [(2,p 0x1b356a1ab48d5a0a94730939468c41862083102),(1,p 0x5ad64473982108)] ?_
  decide +kernel

theorem step114679 : Forces 14 118 13 [1,7,10,0,11,5,0,3,0,9,12,4,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step68277 : Forces 14 118 12 [1,7,10,0,11,5,0,3,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step114675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step114676⟩, True.intro⟩, True.intro⟩, step114677⟩, True.intro⟩, step114678⟩, True.intro⟩, step114679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68278 : Forces 14 118 12 [1,7,10,0,0,5,11,3,0,9,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x366ad45ca4a0524e25262268a41842082102),(1,p 0x1b356a2a525025271e68841842082102)] ?_
  decide +kernel

theorem step68279 : Forces 14 118 12 [1,7,10,0,0,5,0,3,11,9,0,4,2] [] Required := by
  refine priced 102 [(4,p 0x366ad435691ab41528e62688c41862083102),(3,p 0x366ad435691ab41528e62268c41852082902),(2,p 0xd9ab51324e61a68841842082102),(2,p 0x6ad64483986922106)] ?_
  decide +kernel

theorem step68280 : Forces 14 118 12 [1,7,10,0,0,5,0,3,0,9,11,4,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step35984 : Forces 14 118 11 [1,7,10,0,0,5,0,3,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step68275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68276⟩, step68277⟩, True.intro⟩, step68278⟩, True.intro⟩, step68279⟩, True.intro⟩, step68280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35985 : Forces 14 118 11 [1,7,0,10,0,5,0,3,0,9,0,4,2] [] Required := by
  refine priced 10000 [(353,p 0x6cd5a8d9a941528e626414834618830c2),(118,p 0x6cd5a8a94941320e61e31482c418820c2),(705,p 0x6cd5a8a94941320e61e314824418820c2),(118,p 0x6cd5a8a94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step35986 : Forces 14 118 11 [1,7,0,0,10,5,0,3,0,9,0,4,2] [] Required := by
  refine priced 10002 [(463,p 0x6cd5a8d9a941528e612729134618830c2),(93,p 0x6cd5a8a94941320e610728d2c418820c2),(92,p 0x6cd5a8a94941120e610728d2c418820c2),(556,p 0x6cd5a8a94941120e60e728d24318818c2)] ?_
  decide +kernel

theorem step35987 : Forces 14 118 11 [1,7,0,0,0,5,10,3,0,9,0,4,2] [] Required := by
  refine priced 10000 [(526,p 0x6cd5a8b94940a49c4a4c44d2c418820c2),(527,p 0x366ad454a4a0524e44d24418820c2),(526,p 0x366ad454a4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step35988 : Forces 14 118 11 [1,7,0,0,0,5,0,3,10,9,0,4,2] [] Required := by
  refine priced 10004 [(444,p 0x6cd5a86ad235682a51cc4cf34618830c2),(190,p 0x6cd5a86ad235682a49cc44d34518828c2),(152,p 0x366ad42d692a49cc44d24418820c2),(266,p 0x1b2d6a2641cc34b24418820c2),(89,p 0x356b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step35989 : Forces 14 118 11 [1,7,0,0,0,5,0,3,0,9,10,4,2] [] Required := by
  refine priced 4 [(1,p 0x1529282241cc34d24318818c2)] ?_
  decide +kernel

theorem step19038 : Forces 14 118 10 [1,7,0,0,0,5,0,3,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step35983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35984⟩, step35985⟩, step35986⟩, True.intro⟩, step35987⟩, True.intro⟩, step35988⟩, True.intro⟩, step35989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35990 : Forces 14 118 11 [1,7,0,0,0,5,0,3,0,0,9,4,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step35991 : Forces 14 118 11 [1,7,10,0,0,5,0,3,0,0,9,4,2] [] Required := by
  refine priced 10001 [(417,p 0x36b94941120e61a68841842082102),(416,p 0x36a92941120e61a68841842082102),(1667,p 0xba64a504473986922106),(1667,p 0xaa64a501ce71a2108)] ?_
  decide +kernel

theorem step68281 : Forces 14 118 12 [1,7,0,10,0,5,0,3,0,0,9,4,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step68282 : Forces 14 118 12 [1,7,11,10,0,5,0,3,0,0,9,4,2] [] Required := by
  refine priced 9999 [(417,p 0x6d529282641cc3462902946),(625,p 0x6d529282241cc3462902946),(416,p 0x36a94941120e61a3148),(1250,p 0xaa64a50447398314a),(625,p 0x4c94a0294a)] ?_
  decide +kernel

theorem step68283 : Forces 14 118 12 [1,7,0,10,11,5,0,3,0,0,9,4,2] [] Required := by
  refine priced 16 [(1,p 0x1b6cd4a0a92730939441c834618830c2),(1,p 0x65325282241cc24318818c2)] ?_
  decide +kernel

theorem step68284 : Forces 14 118 12 [1,7,0,10,0,5,11,3,0,0,9,4,2] [] Required := by
  refine priced 9999 [(833,p 0x1b5cb4a04a4e252622314824418820c2),(1667,p 0x5d325281a29481c318818c2)] ?_
  decide +kernel

theorem step114680 : Forces 14 118 13 [1,7,0,10,0,5,0,3,11,0,9,4,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step114681 : Forces 14 118 13 [1,7,12,10,0,5,0,3,11,0,9,4,2] [] Required := by
  refine priced 10000 [(1538,p 0x1b294914a41320e61a3148),(770,p 0x5294447398314a),(2307,p 0x294a)] ?_
  decide +kernel

theorem step114682 : Forces 14 118 13 [1,7,0,10,12,5,0,3,11,0,9,4,2] [] Required := by
  refine priced 9998 [(714,p 0xd9aa48d520a92730939441c834618830c2),(357,p 0xa52841ce1c318818c2),(358,p 0x14a50839c18c6)] ?_
  decide +kernel

theorem step114683 : Forces 14 118 13 [1,7,0,10,0,5,12,3,11,0,9,4,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step114684 : Forces 14 118 13 [1,7,0,10,0,5,0,3,11,12,9,4,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step68285 : Forces 14 118 12 [1,7,0,10,0,5,0,3,11,0,9,4,2] [] Required := by
  refine splitGap ?_ step114680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step114681⟩, True.intro⟩, step114682⟩, True.intro⟩, step114683⟩, True.intro⟩, True.intro⟩, step114684⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step68286 : Forces 14 118 12 [1,7,0,10,0,5,0,3,0,11,9,4,2] [] Required := by
  refine priced 10001 [(294,p 0xd9a941728e626414834618830c2),(588,p 0xa94941320e61e314824418820c2),(589,p 0xa94941120e61a314824418818c2)] ?_
  decide +kernel

theorem step35992 : Forces 14 118 11 [1,7,0,10,0,5,0,3,0,0,9,4,2] [] Required := by
  refine splitGap ?_ step68281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68282⟩, True.intro⟩, step68283⟩, True.intro⟩, step68284⟩, True.intro⟩, step68285⟩, step68286⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35993 : Forces 14 118 11 [1,7,0,0,10,5,0,3,0,0,9,4,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step35994 : Forces 14 118 11 [1,7,0,0,0,5,10,3,0,0,9,4,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step35995 : Forces 14 118 11 [1,7,0,0,0,5,0,3,10,0,9,4,2] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step35996 : Forces 14 118 11 [1,7,0,0,0,5,0,3,0,10,9,4,2] [] Required := by
  refine priced 4 [(1,p 0x1529282241cc34d24318818c2)] ?_
  decide +kernel

theorem step19039 : Forces 14 118 10 [1,7,0,0,0,5,0,3,0,0,9,4,2] [] Required := by
  refine splitGap ?_ step35990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35991⟩, step35992⟩, step35993⟩, True.intro⟩, step35994⟩, True.intro⟩, step35995⟩, step35996⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9920 : Forces 14 118 9 [1,7,0,0,0,5,0,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step19032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19033⟩, step19034⟩, step19035⟩, True.intro⟩, step19036⟩, True.intro⟩, step19037⟩, step19038⟩, step19039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4212 : Forces 14 118 8 [1,7,0,0,0,5,0,3,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step9920
  decide +kernel

end Pure14L118
