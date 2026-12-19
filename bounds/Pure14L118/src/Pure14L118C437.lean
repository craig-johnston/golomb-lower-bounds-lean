import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32036 : Forces 14 118 11 [1,3,0,0,8,6,0,0,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e610728f34518828c2),(2,p 0xdb6529255320e60e728d24418820c2),(2,p 0x1b294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step32037 : Forces 14 118 11 [1,3,10,0,8,6,0,0,9,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step59520 : Forces 14 118 12 [1,3,0,10,8,6,0,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c834518828c2),(2,p 0x36d94a4954c839839ca24418820c2),(2,p 0x6ca5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step59521 : Forces 14 118 12 [1,3,11,10,8,6,0,0,9,0,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step59522 : Forces 14 118 12 [1,3,0,10,8,6,11,0,9,0,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x36d9aa4972907128309414420834618830c2),(834,p 0x2e5294)] ?_
  decide +kernel

theorem step59523 : Forces 14 118 12 [1,3,0,10,8,6,0,11,9,0,0,5,2] [] Required := by
  refine priced 9997 [(167,p 0x36d9aa48d520a94730939441c834618830c2),(166,p 0x36d9aa48d520a92730939441c834618830c2),(334,p 0x36d9aa48b520a92730939441c834618830c2),(166,p 0x36d9aa48b520a92730839441c834618830c2)] ?_
  decide +kernel

theorem step102234 : Forces 14 118 13 [1,3,0,10,8,6,0,0,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839439c834518828c2),(2,p 0xd9ab5154c839839ca24418820c2),(2,p 0xd5ac9a239cc1c318818c2)] ?_
  decide +kernel

theorem step102235 : Forces 14 118 13 [1,3,12,10,8,6,0,0,9,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839439c8),(2,p 0xd9ab5154c839839ca),(2,p 0xd5ac9a239cc)] ?_
  decide +kernel

theorem step102236 : Forces 14 118 13 [1,3,0,10,8,6,12,0,9,11,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step102237 : Forces 14 118 13 [1,3,0,10,8,6,0,12,9,11,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step142513 : Forces 14 118 14 [1,3,0,10,8,6,0,0,9,11,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x2ea92730839439c834518828c2),(2,p 0x154c839839ca24418820c2),(2,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step142514 : Forces 14 118 14 [1,3,13,10,8,6,0,0,9,11,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step142515 : Forces 14 118 14 [1,3,0,10,8,6,13,0,9,11,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step142516 : Forces 14 118 14 [1,3,0,10,8,6,0,13,9,11,12,5,2] [] Required := by
  refine priced 12 [(1,p 0xa92730939441c834618830c2)] ?_
  decide +kernel

theorem step102238 : Forces 14 118 13 [1,3,0,10,8,6,0,0,9,11,12,5,2] [] Required := by
  refine splitGap ?_ step142513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142514⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142515⟩, step142516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59524 : Forces 14 118 12 [1,3,0,10,8,6,0,0,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step102234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102235⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102236⟩, step102237⟩, True.intro⟩, True.intro⟩, step102238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59525 : Forces 14 118 12 [1,3,0,10,8,6,0,0,9,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step32038 : Forces 14 118 11 [1,3,0,10,8,6,0,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step59520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59521⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59522⟩, step59523⟩, True.intro⟩, step59524⟩, step59525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59526 : Forces 14 118 12 [1,3,0,0,8,6,10,0,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step59527 : Forces 14 118 12 [1,3,11,0,8,6,10,0,9,0,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step102239 : Forces 14 118 13 [1,3,0,11,8,6,10,0,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step102240 : Forces 14 118 13 [1,3,12,11,8,6,10,0,9,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step102241 : Forces 14 118 13 [1,3,0,11,8,6,10,12,9,0,0,5,2] [] Required := by
  refine priced 12 [(1,p 0x6db354916a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step142517 : Forces 14 118 14 [1,3,0,11,8,6,10,0,9,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step142518 : Forces 14 118 14 [1,3,13,11,8,6,10,0,9,12,0,5,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step142519 : Forces 14 118 14 [1,3,0,11,8,6,10,13,9,12,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step142520 : Forces 14 118 14 [1,3,0,11,8,6,10,0,9,12,13,5,2] [] Required := by
  refine collision 3 6 9 11 25 ?_
  decide +kernel

theorem step102242 : Forces 14 118 13 [1,3,0,11,8,6,10,0,9,12,0,5,2] [] Required := by
  refine splitGap ?_ step142517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142518⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142519⟩, True.intro⟩, True.intro⟩, step142520⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102243 : Forces 14 118 13 [1,3,0,11,8,6,10,0,9,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step59528 : Forces 14 118 12 [1,3,0,11,8,6,10,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step102239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102240⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102241⟩, True.intro⟩, step102242⟩, step102243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102244 : Forces 14 118 13 [1,3,0,0,8,6,10,11,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step102245 : Forces 14 118 13 [1,3,12,0,8,6,10,11,9,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step102246 : Forces 14 118 13 [1,3,0,12,8,6,10,11,9,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step102247 : Forces 14 118 13 [1,3,0,0,8,6,10,11,9,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step142521 : Forces 14 118 14 [1,3,0,0,8,6,10,11,9,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step142522 : Forces 14 118 14 [1,3,13,0,8,6,10,11,9,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step142523 : Forces 14 118 14 [1,3,0,13,8,6,10,11,9,0,12,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step142524 : Forces 14 118 14 [1,3,0,0,8,6,10,11,9,13,12,5,2] [] Required := by
  refine collision 6 9 9 12 30 ?_
  decide +kernel

theorem step102248 : Forces 14 118 13 [1,3,0,0,8,6,10,11,9,0,12,5,2] [] Required := by
  refine splitGap ?_ step142521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142522⟩, step142523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142524⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59529 : Forces 14 118 12 [1,3,0,0,8,6,10,11,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step102244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102245⟩, step102246⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102247⟩, step102248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102249 : Forces 14 118 13 [1,3,0,0,8,6,10,0,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step102250 : Forces 14 118 13 [1,3,12,0,8,6,10,0,9,11,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step102251 : Forces 14 118 13 [1,3,0,12,8,6,10,0,9,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step142525 : Forces 14 118 14 [1,3,0,0,8,6,10,12,9,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step142526 : Forces 14 118 14 [1,3,13,0,8,6,10,12,9,11,0,5,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step142527 : Forces 14 118 14 [1,3,0,13,8,6,10,12,9,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step142528 : Forces 14 118 14 [1,3,0,0,8,6,10,12,9,11,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step102252 : Forces 14 118 13 [1,3,0,0,8,6,10,12,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step142525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142526⟩, step142527⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142529 : Forces 14 118 14 [1,3,0,0,8,6,10,0,9,11,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step142530 : Forces 14 118 14 [1,3,13,0,8,6,10,0,9,11,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step142531 : Forces 14 118 14 [1,3,0,13,8,6,10,0,9,11,12,5,2] [] Required := by
  refine collision 3 7 8 12 37 ?_
  decide +kernel

theorem step142532 : Forces 14 118 14 [1,3,0,0,8,6,10,13,9,11,12,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step102253 : Forces 14 118 13 [1,3,0,0,8,6,10,0,9,11,12,5,2] [] Required := by
  refine splitGap ?_ step142529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142530⟩, step142531⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142532⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59530 : Forces 14 118 12 [1,3,0,0,8,6,10,0,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step102249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102250⟩, step102251⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102252⟩, True.intro⟩, True.intro⟩, step102253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59531 : Forces 14 118 12 [1,3,0,0,8,6,10,0,9,0,11,5,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step32039 : Forces 14 118 11 [1,3,0,0,8,6,10,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step59526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59527⟩, step59528⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59529⟩, True.intro⟩, step59530⟩, step59531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59532 : Forces 14 118 12 [1,3,0,0,8,6,0,10,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step59533 : Forces 14 118 12 [1,3,11,0,8,6,0,10,9,0,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step59534 : Forces 14 118 12 [1,3,0,11,8,6,0,10,9,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step102254 : Forces 14 118 13 [1,3,0,0,8,6,11,10,9,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step102255 : Forces 14 118 13 [1,3,12,0,8,6,11,10,9,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ca5282108)] ?_
  decide +kernel

theorem step102256 : Forces 14 118 13 [1,3,0,12,8,6,11,10,9,0,0,5,2] [] Required := by
  refine priced 12 [(1,p 0x6db354916a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step102257 : Forces 14 118 13 [1,3,0,0,8,6,11,10,9,12,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step102258 : Forces 14 118 13 [1,3,0,0,8,6,11,10,9,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step59535 : Forces 14 118 12 [1,3,0,0,8,6,11,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step102254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102255⟩, step102256⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102257⟩, step102258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102259 : Forces 14 118 13 [1,3,0,0,8,6,0,10,9,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step142533 : Forces 14 118 14 [1,3,12,0,8,6,0,10,9,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step142534 : Forces 14 118 14 [1,3,12,13,8,6,0,10,9,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step142535 : Forces 14 118 14 [1,3,12,0,8,6,13,10,9,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step142536 : Forces 14 118 14 [1,3,12,0,8,6,0,10,9,11,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step102260 : Forces 14 118 13 [1,3,12,0,8,6,0,10,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step142533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142534⟩, True.intro⟩, True.intro⟩, step142535⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102261 : Forces 14 118 13 [1,3,0,12,8,6,0,10,9,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step142537 : Forces 14 118 14 [1,3,0,0,8,6,12,10,9,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step176244 : Forces 14 118 16 [1,3,13,0,8,6,12,10,9,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step176245 : Forces 14 118 16 [1,3,13,15,8,6,12,10,9,11,0,5,2] [] Required := by
  refine collision 2 6 6 10 42 ?_
  decide +kernel

theorem step176246 : Forces 14 118 16 [1,3,13,0,8,6,12,10,9,11,15,5,2] [] Required := by
  refine collision 6 8 10 13 22 ?_
  decide +kernel

theorem step165944 : Forces 14 118 15 [1,3,13,0,8,6,12,10,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step176244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176245⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142538 : Forces 14 118 14 [1,3,13,0,8,6,12,10,9,11,0,5,2] [] Required := by
  refine advance 4 6 ?_ step165944
  decide +kernel

theorem step142539 : Forces 14 118 14 [1,3,0,13,8,6,12,10,9,11,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step142540 : Forces 14 118 14 [1,3,0,0,8,6,12,10,9,11,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step102262 : Forces 14 118 13 [1,3,0,0,8,6,12,10,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step142537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142538⟩, step142539⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102263 : Forces 14 118 13 [1,3,0,0,8,6,0,10,9,11,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step59536 : Forces 14 118 12 [1,3,0,0,8,6,0,10,9,11,0,5,2] [] Required := by
  refine splitGap ?_ step102259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102260⟩, step102261⟩, True.intro⟩, True.intro⟩, step102262⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102264 : Forces 14 118 13 [1,3,0,0,8,6,0,10,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step102265 : Forces 14 118 13 [1,3,12,0,8,6,0,10,9,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step142541 : Forces 14 118 14 [1,3,0,12,8,6,0,10,9,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step142542 : Forces 14 118 14 [1,3,13,12,8,6,0,10,9,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step142543 : Forces 14 118 14 [1,3,0,12,8,6,13,10,9,0,11,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step142544 : Forces 14 118 14 [1,3,0,12,8,6,0,10,9,13,11,5,2] [] Required := by
  refine priced 12 [(1,p 0xa92730939441c834618830c2)] ?_
  decide +kernel

theorem step102266 : Forces 14 118 13 [1,3,0,12,8,6,0,10,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step142541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142542⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142543⟩, True.intro⟩, True.intro⟩, step142544⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102267 : Forces 14 118 13 [1,3,0,0,8,6,12,10,9,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step142545 : Forces 14 118 14 [1,3,0,0,8,6,0,10,9,12,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step142546 : Forces 14 118 14 [1,3,13,0,8,6,0,10,9,12,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step142547 : Forces 14 118 14 [1,3,0,13,8,6,0,10,9,12,11,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step142548 : Forces 14 118 14 [1,3,0,0,8,6,13,10,9,12,11,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step102268 : Forces 14 118 13 [1,3,0,0,8,6,0,10,9,12,11,5,2] [] Required := by
  refine splitGap ?_ step142545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142546⟩, step142547⟩, True.intro⟩, True.intro⟩, step142548⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59537 : Forces 14 118 12 [1,3,0,0,8,6,0,10,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step102264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102265⟩, step102266⟩, True.intro⟩, True.intro⟩, step102267⟩, True.intro⟩, True.intro⟩, step102268⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32040 : Forces 14 118 11 [1,3,0,0,8,6,0,10,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step59532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59533⟩, step59534⟩, True.intro⟩, True.intro⟩, step59535⟩, True.intro⟩, True.intro⟩, step59536⟩, step59537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59538 : Forces 14 118 12 [1,3,0,0,8,6,0,0,9,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step59539 : Forces 14 118 12 [1,3,11,0,8,6,0,0,9,10,0,5,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step59540 : Forces 14 118 12 [1,3,0,11,8,6,0,0,9,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step102269 : Forces 14 118 13 [1,3,0,0,8,6,11,0,9,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step102270 : Forces 14 118 13 [1,3,12,0,8,6,11,0,9,10,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step142549 : Forces 14 118 14 [1,3,0,12,8,6,11,0,9,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step142550 : Forces 14 118 14 [1,3,13,12,8,6,11,0,9,10,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step142551 : Forces 14 118 14 [1,3,0,12,8,6,11,13,9,10,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step142552 : Forces 14 118 14 [1,3,0,12,8,6,11,0,9,10,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step102271 : Forces 14 118 13 [1,3,0,12,8,6,11,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step142549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142550⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142551⟩, True.intro⟩, True.intro⟩, step142552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142553 : Forces 14 118 14 [1,3,0,0,8,6,11,12,9,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step142554 : Forces 14 118 14 [1,3,13,0,8,6,11,12,9,10,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step142555 : Forces 14 118 14 [1,3,0,13,8,6,11,12,9,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step142556 : Forces 14 118 14 [1,3,0,0,8,6,11,12,9,10,13,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step102272 : Forces 14 118 13 [1,3,0,0,8,6,11,12,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step142553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142554⟩, step142555⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142556⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102273 : Forces 14 118 13 [1,3,0,0,8,6,11,0,9,10,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step59541 : Forces 14 118 12 [1,3,0,0,8,6,11,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step102269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102270⟩, step102271⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102272⟩, True.intro⟩, True.intro⟩, step102273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102274 : Forces 14 118 13 [1,3,0,0,8,6,0,11,9,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step142557 : Forces 14 118 14 [1,3,12,0,8,6,0,11,9,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step142558 : Forces 14 118 14 [1,3,12,13,8,6,0,11,9,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step142559 : Forces 14 118 14 [1,3,12,0,8,6,13,11,9,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step142560 : Forces 14 118 14 [1,3,12,0,8,6,0,11,9,10,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step102275 : Forces 14 118 13 [1,3,12,0,8,6,0,11,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step142557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step142558⟩, True.intro⟩, True.intro⟩, step142559⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102276 : Forces 14 118 13 [1,3,0,12,8,6,0,11,9,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step142561 : Forces 14 118 14 [1,3,0,0,8,6,12,11,9,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step176247 : Forces 14 118 16 [1,3,13,0,8,6,12,11,9,10,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step176248 : Forces 14 118 16 [1,3,13,15,8,6,12,11,9,10,0,5,2] [] Required := by
  refine collision 2 6 6 10 42 ?_
  decide +kernel

theorem step176249 : Forces 14 118 16 [1,3,13,0,8,6,12,11,9,10,15,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step165945 : Forces 14 118 15 [1,3,13,0,8,6,12,11,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step176247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176248⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142562 : Forces 14 118 14 [1,3,13,0,8,6,12,11,9,10,0,5,2] [] Required := by
  refine advance 4 6 ?_ step165945
  decide +kernel

theorem step142563 : Forces 14 118 14 [1,3,0,13,8,6,12,11,9,10,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step142564 : Forces 14 118 14 [1,3,0,0,8,6,12,11,9,10,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step102277 : Forces 14 118 13 [1,3,0,0,8,6,12,11,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step142561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142562⟩, step142563⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102278 : Forces 14 118 13 [1,3,0,0,8,6,0,11,9,10,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step59542 : Forces 14 118 12 [1,3,0,0,8,6,0,11,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step102274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102275⟩, step102276⟩, True.intro⟩, True.intro⟩, step102277⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102279 : Forces 14 118 13 [1,3,0,0,8,6,0,0,9,10,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x5d524e610728f34518828c2),(2,p 0x55320e60e728d24418820c2),(2,p 0x2688e73091c318818c2)] ?_
  decide +kernel

theorem step102280 : Forces 14 118 13 [1,3,12,0,8,6,0,0,9,10,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step102281 : Forces 14 118 13 [1,3,0,12,8,6,0,0,9,10,11,5,2] [] Required := by
  refine collision 3 6 9 12 26 ?_
  decide +kernel

theorem step102282 : Forces 14 118 13 [1,3,0,0,8,6,12,0,9,10,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step102283 : Forces 14 118 13 [1,3,0,0,8,6,0,12,9,10,11,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step59543 : Forces 14 118 12 [1,3,0,0,8,6,0,0,9,10,11,5,2] [] Required := by
  refine splitGap ?_ step102279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102280⟩, step102281⟩, True.intro⟩, True.intro⟩, step102282⟩, step102283⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32041 : Forces 14 118 11 [1,3,0,0,8,6,0,0,9,10,0,5,2] [] Required := by
  refine splitGap ?_ step59538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59539⟩, step59540⟩, True.intro⟩, True.intro⟩, step59541⟩, step59542⟩, True.intro⟩, True.intro⟩, step59543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59544 : Forces 14 118 12 [1,3,0,0,8,6,0,0,9,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step59545 : Forces 14 118 12 [1,3,11,0,8,6,0,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step102284 : Forces 14 118 13 [1,3,0,11,8,6,0,0,9,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step102285 : Forces 14 118 13 [1,3,12,11,8,6,0,0,9,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step142565 : Forces 14 118 14 [1,3,0,11,8,6,12,0,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step142566 : Forces 14 118 14 [1,3,13,11,8,6,12,0,9,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step142567 : Forces 14 118 14 [1,3,0,11,8,6,12,13,9,0,10,5,2] [] Required := by
  refine collision 3 6 6 8 25 ?_
  decide +kernel

theorem step142568 : Forces 14 118 14 [1,3,0,11,8,6,12,0,9,13,10,5,2] [] Required := by
  refine collision 3 7 8 12 37 ?_
  decide +kernel

theorem step102286 : Forces 14 118 13 [1,3,0,11,8,6,12,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step142565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142566⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142567⟩, True.intro⟩, step142568⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142569 : Forces 14 118 14 [1,3,0,11,8,6,0,12,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step142570 : Forces 14 118 14 [1,3,13,11,8,6,0,12,9,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step142571 : Forces 14 118 14 [1,3,0,11,8,6,13,12,9,0,10,5,2] [] Required := by
  refine collision 3 6 6 8 25 ?_
  decide +kernel

theorem step142572 : Forces 14 118 14 [1,3,0,11,8,6,0,12,9,13,10,5,2] [] Required := by
  refine priced 12 [(1,p 0xa92730939441c834618830c2)] ?_
  decide +kernel

theorem step102287 : Forces 14 118 13 [1,3,0,11,8,6,0,12,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step142569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142570⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142571⟩, True.intro⟩, True.intro⟩, step142572⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142573 : Forces 14 118 14 [1,3,0,11,8,6,0,0,9,12,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x2ea92730839439c834518828c2),(2,p 0x154c839839ca24418820c2),(2,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step142574 : Forces 14 118 14 [1,3,13,11,8,6,0,0,9,12,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step142575 : Forces 14 118 14 [1,3,0,11,8,6,13,0,9,12,10,5,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step142576 : Forces 14 118 14 [1,3,0,11,8,6,0,13,9,12,10,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step102288 : Forces 14 118 13 [1,3,0,11,8,6,0,0,9,12,10,5,2] [] Required := by
  refine splitGap ?_ step142573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142574⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142575⟩, step142576⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59546 : Forces 14 118 12 [1,3,0,11,8,6,0,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step102284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102285⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102286⟩, step102287⟩, True.intro⟩, step102288⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59547 : Forces 14 118 12 [1,3,0,0,8,6,11,0,9,0,10,5,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step102289 : Forces 14 118 13 [1,3,0,0,8,6,0,11,9,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step102290 : Forces 14 118 13 [1,3,12,0,8,6,0,11,9,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step102291 : Forces 14 118 13 [1,3,0,12,8,6,0,11,9,0,10,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step142577 : Forces 14 118 14 [1,3,0,0,8,6,12,11,9,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step142578 : Forces 14 118 14 [1,3,13,0,8,6,12,11,9,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step182321 : Forces 14 118 17 [1,3,0,13,8,6,12,11,9,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182322 : Forces 14 118 17 [1,3,16,13,8,6,12,11,9,0,10,5,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step182323 : Forces 14 118 17 [1,3,0,13,8,6,12,11,9,16,10,5,2] [] Required := by
  refine collision 4 7 9 11 26 ?_
  decide +kernel

theorem step176250 : Forces 14 118 16 [1,3,0,13,8,6,12,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step182321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182322⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182323⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165946 : Forces 14 118 15 [1,3,0,13,8,6,12,11,9,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step176250
  decide +kernel

theorem step142579 : Forces 14 118 14 [1,3,0,13,8,6,12,11,9,0,10,5,2] [] Required := by
  refine advance 4 6 ?_ step165946
  decide +kernel

theorem step142580 : Forces 14 118 14 [1,3,0,0,8,6,12,11,9,13,10,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step102292 : Forces 14 118 13 [1,3,0,0,8,6,12,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step142577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142578⟩, step142579⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142580⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142581 : Forces 14 118 14 [1,3,0,0,8,6,0,11,9,12,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step142582 : Forces 14 118 14 [1,3,13,0,8,6,0,11,9,12,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step142583 : Forces 14 118 14 [1,3,0,13,8,6,0,11,9,12,10,5,2] [] Required := by
  refine collision 3 6 9 12 27 ?_
  decide +kernel

theorem step142584 : Forces 14 118 14 [1,3,0,0,8,6,13,11,9,12,10,5,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step102293 : Forces 14 118 13 [1,3,0,0,8,6,0,11,9,12,10,5,2] [] Required := by
  refine splitGap ?_ step142581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142582⟩, step142583⟩, True.intro⟩, True.intro⟩, step142584⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59548 : Forces 14 118 12 [1,3,0,0,8,6,0,11,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step102289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102290⟩, step102291⟩, True.intro⟩, True.intro⟩, step102292⟩, True.intro⟩, True.intro⟩, step102293⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102294 : Forces 14 118 13 [1,3,0,0,8,6,0,0,9,11,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x5d524e610728f34518828c2),(2,p 0x55320e60e728d24418820c2),(2,p 0x2688e73091c318818c2)] ?_
  decide +kernel

theorem step102295 : Forces 14 118 13 [1,3,12,0,8,6,0,0,9,11,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step102296 : Forces 14 118 13 [1,3,0,12,8,6,0,0,9,11,10,5,2] [] Required := by
  refine collision 3 6 9 12 26 ?_
  decide +kernel

theorem step102297 : Forces 14 118 13 [1,3,0,0,8,6,12,0,9,11,10,5,2] [] Required := by
  refine collision 4 7 9 12 26 ?_
  decide +kernel

theorem step102298 : Forces 14 118 13 [1,3,0,0,8,6,0,12,9,11,10,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step59549 : Forces 14 118 12 [1,3,0,0,8,6,0,0,9,11,10,5,2] [] Required := by
  refine splitGap ?_ step102294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102295⟩, step102296⟩, True.intro⟩, True.intro⟩, step102297⟩, step102298⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32042 : Forces 14 118 11 [1,3,0,0,8,6,0,0,9,0,10,5,2] [] Required := by
  refine splitGap ?_ step59544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59545⟩, step59546⟩, True.intro⟩, True.intro⟩, step59547⟩, step59548⟩, True.intro⟩, step59549⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17381 : Forces 14 118 10 [1,3,0,0,8,6,0,0,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step32036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32037⟩, step32038⟩, True.intro⟩, True.intro⟩, step32039⟩, step32040⟩, True.intro⟩, step32041⟩, step32042⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
