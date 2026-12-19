import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30602 : Forces 14 118 11 [1,3,0,9,0,7,0,0,0,5,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e622394834518828c2),(2,p 0xd9ab51555320e61e314824418820c2),(2,p 0x6ad64d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step30603 : Forces 14 118 11 [1,3,10,9,0,7,0,0,0,5,0,6,2] [] Required := by
  refine priced 9999 [(333,p 0x6cd5a8daea9473111ca40c51862883142),(223,p 0x6cd5a8daa990730f18a40a51852882942),(555,p 0xd9ab51555320e61e3148),(222,p 0xd9ab51555120e61e3148),(556,p 0x9a239ce)] ?_
  decide +kernel

theorem step56652 : Forces 14 118 12 [1,3,0,9,10,7,0,0,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c834518828c2),(2,p 0x366ad45554c839839ca24418820c2),(2,p 0x356b269a239cc1c318818c2)] ?_
  decide +kernel

theorem step56653 : Forces 14 118 12 [1,3,11,9,10,7,0,0,0,5,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step97217 : Forces 14 118 13 [1,3,0,9,10,7,11,0,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step97218 : Forces 14 118 13 [1,3,12,9,10,7,11,0,0,5,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step138579 : Forces 14 118 14 [1,3,0,9,10,7,11,12,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step138580 : Forces 14 118 14 [1,3,13,9,10,7,11,12,0,5,0,6,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step138581 : Forces 14 118 14 [1,3,0,9,10,7,11,12,13,5,0,6,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step138582 : Forces 14 118 14 [1,3,0,9,10,7,11,12,0,5,13,6,2] [] Required := by
  refine collision 3 5 10 12 19 ?_
  decide +kernel

theorem step97219 : Forces 14 118 13 [1,3,0,9,10,7,11,12,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138580⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138581⟩, True.intro⟩, step138582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97220 : Forces 14 118 13 [1,3,0,9,10,7,11,0,12,5,0,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step97221 : Forces 14 118 13 [1,3,0,9,10,7,11,0,0,5,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step56654 : Forces 14 118 12 [1,3,0,9,10,7,11,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97218⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97219⟩, step97220⟩, True.intro⟩, step97221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56655 : Forces 14 118 12 [1,3,0,9,10,7,0,11,0,5,0,6,2] [] Required := by
  refine priced 10003 [(278,p 0x366ad46cd4a0a94730839441c834618830c2),(278,p 0x366ad46cb4a0a94730839441c834618830c2),(555,p 0x1b356a2e525044839839ca24418820c2)] ?_
  decide +kernel

theorem step56656 : Forces 14 118 12 [1,3,0,9,10,7,0,0,11,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step56657 : Forces 14 118 12 [1,3,0,9,10,7,0,0,0,5,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step30604 : Forces 14 118 11 [1,3,0,9,10,7,0,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56653⟩, True.intro⟩, True.intro⟩, True.intro⟩, step56654⟩, step56655⟩, step56656⟩, True.intro⟩, step56657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56658 : Forces 14 118 12 [1,3,0,9,0,7,10,0,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step56659 : Forces 14 118 12 [1,3,11,9,0,7,10,0,0,5,0,6,2] [] Required := by
  refine priced 10000 [(345,p 0x366ad46d729071483111ca40c51862883142),(345,p 0xd9ab51754941c420c3c62902946),(689,p 0x6cd5a8aaa4a0e21061e3148)] ?_
  decide +kernel

theorem step97222 : Forces 14 118 13 [1,3,0,9,11,7,10,0,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step97223 : Forces 14 118 13 [1,3,12,9,11,7,10,0,0,5,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step138583 : Forces 14 118 14 [1,3,0,9,11,7,10,12,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step138584 : Forces 14 118 14 [1,3,13,9,11,7,10,12,0,5,0,6,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step138585 : Forces 14 118 14 [1,3,0,9,11,7,10,12,13,5,0,6,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step138586 : Forces 14 118 14 [1,3,0,9,11,7,10,12,0,5,13,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step97224 : Forces 14 118 13 [1,3,0,9,11,7,10,12,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138584⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138585⟩, True.intro⟩, step138586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97225 : Forces 14 118 13 [1,3,0,9,11,7,10,0,12,5,0,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step97226 : Forces 14 118 13 [1,3,0,9,11,7,10,0,0,5,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step56660 : Forces 14 118 12 [1,3,0,9,11,7,10,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97223⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97224⟩, step97225⟩, True.intro⟩, step97226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97227 : Forces 14 118 13 [1,3,0,9,0,7,10,11,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step97228 : Forces 14 118 13 [1,3,12,9,0,7,10,11,0,5,0,6,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step97229 : Forces 14 118 13 [1,3,0,9,12,7,10,11,0,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step97230 : Forces 14 118 13 [1,3,0,9,0,7,10,11,12,5,0,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step97231 : Forces 14 118 13 [1,3,0,9,0,7,10,11,0,5,12,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step56661 : Forces 14 118 12 [1,3,0,9,0,7,10,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97228⟩, True.intro⟩, step97229⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97230⟩, True.intro⟩, step97231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97232 : Forces 14 118 13 [1,3,0,9,0,7,10,0,11,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step97233 : Forces 14 118 13 [1,3,12,9,0,7,10,0,11,5,0,6,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step97234 : Forces 14 118 13 [1,3,0,9,12,7,10,0,11,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step138587 : Forces 14 118 14 [1,3,0,9,0,7,10,12,11,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step138588 : Forces 14 118 14 [1,3,13,9,0,7,10,12,11,5,0,6,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step138589 : Forces 14 118 14 [1,3,0,9,13,7,10,12,11,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step138590 : Forces 14 118 14 [1,3,0,9,0,7,10,12,11,5,13,6,2] [] Required := by
  refine collision 5 8 8 11 29 ?_
  decide +kernel

theorem step97235 : Forces 14 118 13 [1,3,0,9,0,7,10,12,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step138587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138588⟩, True.intro⟩, step138589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97236 : Forces 14 118 13 [1,3,0,9,0,7,10,0,11,5,12,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step56662 : Forces 14 118 12 [1,3,0,9,0,7,10,0,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step97232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97233⟩, True.intro⟩, step97234⟩, True.intro⟩, True.intro⟩, step97235⟩, True.intro⟩, True.intro⟩, step97236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56663 : Forces 14 118 12 [1,3,0,9,0,7,10,0,0,5,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step30605 : Forces 14 118 11 [1,3,0,9,0,7,10,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56659⟩, True.intro⟩, step56660⟩, True.intro⟩, True.intro⟩, step56661⟩, step56662⟩, True.intro⟩, step56663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56664 : Forces 14 118 12 [1,3,0,9,0,7,0,10,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step56665 : Forces 14 118 12 [1,3,11,9,0,7,0,10,0,5,0,6,2] [] Required := by
  refine priced 10004 [(417,p 0x366ad46cb4a0a9473111ca40c51862883142),(833,p 0x6cc5a8a94941120e61a3148),(417,p 0x6cb5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step97237 : Forces 14 118 13 [1,3,0,9,11,7,0,10,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step97238 : Forces 14 118 13 [1,3,12,9,11,7,0,10,0,5,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step138591 : Forces 14 118 14 [1,3,0,9,11,7,12,10,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step138592 : Forces 14 118 14 [1,3,13,9,11,7,12,10,0,5,0,6,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step138593 : Forces 14 118 14 [1,3,0,9,11,7,12,10,13,5,0,6,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step138594 : Forces 14 118 14 [1,3,0,9,11,7,12,10,0,5,13,6,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step97239 : Forces 14 118 13 [1,3,0,9,11,7,12,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138592⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138593⟩, True.intro⟩, step138594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97240 : Forces 14 118 13 [1,3,0,9,11,7,0,10,12,5,0,6,2] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step97241 : Forces 14 118 13 [1,3,0,9,11,7,0,10,0,5,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step56666 : Forces 14 118 12 [1,3,0,9,11,7,0,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97238⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97239⟩, True.intro⟩, step97240⟩, True.intro⟩, step97241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97242 : Forces 14 118 13 [1,3,0,9,0,7,11,10,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step97243 : Forces 14 118 13 [1,3,12,9,0,7,11,10,0,5,0,6,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step97244 : Forces 14 118 13 [1,3,0,9,12,7,11,10,0,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step138595 : Forces 14 118 14 [1,3,0,9,0,7,11,10,12,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step138596 : Forces 14 118 14 [1,3,13,9,0,7,11,10,12,5,0,6,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step138597 : Forces 14 118 14 [1,3,0,9,13,7,11,10,12,5,0,6,2] [] Required := by
  refine collision 3 5 7 9 22 ?_
  decide +kernel

theorem step138598 : Forces 14 118 14 [1,3,0,9,0,7,11,10,12,5,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step97245 : Forces 14 118 13 [1,3,0,9,0,7,11,10,12,5,0,6,2] [] Required := by
  refine splitGap ?_ step138595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138596⟩, True.intro⟩, step138597⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97246 : Forces 14 118 13 [1,3,0,9,0,7,11,10,0,5,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step56667 : Forces 14 118 12 [1,3,0,9,0,7,11,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97243⟩, True.intro⟩, step97244⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97245⟩, True.intro⟩, step97246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97247 : Forces 14 118 13 [1,3,0,9,0,7,0,10,11,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step97248 : Forces 14 118 13 [1,3,12,9,0,7,0,10,11,5,0,6,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step97249 : Forces 14 118 13 [1,3,0,9,12,7,0,10,11,5,0,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step138599 : Forces 14 118 14 [1,3,0,9,0,7,12,10,11,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step138600 : Forces 14 118 14 [1,3,13,9,0,7,12,10,11,5,0,6,2] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step138601 : Forces 14 118 14 [1,3,0,9,13,7,12,10,11,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step138602 : Forces 14 118 14 [1,3,0,9,0,7,12,10,11,5,13,6,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step97250 : Forces 14 118 13 [1,3,0,9,0,7,12,10,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step138599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138600⟩, True.intro⟩, step138601⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97251 : Forces 14 118 13 [1,3,0,9,0,7,0,10,11,5,12,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step56668 : Forces 14 118 12 [1,3,0,9,0,7,0,10,11,5,0,6,2] [] Required := by
  refine splitGap ?_ step97247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97248⟩, True.intro⟩, step97249⟩, True.intro⟩, step97250⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56669 : Forces 14 118 12 [1,3,0,9,0,7,0,10,0,5,11,6,2] [] Required := by
  refine priced 10002 [(833,p 0xc94941320e61e314824418820c2),(834,p 0xb94941120e61e314824418820c2),(833,p 0x739c294a)] ?_
  decide +kernel

theorem step30606 : Forces 14 118 11 [1,3,0,9,0,7,0,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56665⟩, True.intro⟩, step56666⟩, True.intro⟩, step56667⟩, True.intro⟩, step56668⟩, True.intro⟩, step56669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30607 : Forces 14 118 11 [1,3,0,9,0,7,0,0,10,5,0,6,2] [] Required := by
  refine priced 34 [(1,p 0x6cd5a86ad25d528e622394834618830c2),(1,p 0x6cd5a86ad25d528e622394834518828c2),(2,p 0x6cd5a85ad255320e61e314824418820c2)] ?_
  decide +kernel

theorem step30608 : Forces 14 118 11 [1,3,0,9,0,7,0,0,0,5,10,6,2] [] Required := by
  refine priced 10003 [(556,p 0x1b55320e61e394824418820c2),(1111,p 0x1755120e61e314824418820c2),(555,p 0x44739c294a)] ?_
  decide +kernel

theorem step16587 : Forces 14 118 10 [1,3,0,9,0,7,0,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step30602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30603⟩, True.intro⟩, step30604⟩, True.intro⟩, step30605⟩, step30606⟩, step30607⟩, True.intro⟩, step30608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30609 : Forces 14 118 11 [1,3,0,0,9,7,0,0,0,5,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step56670 : Forces 14 118 12 [1,3,10,0,9,7,0,0,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step56671 : Forces 14 118 12 [1,3,10,11,9,7,0,0,0,5,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step97252 : Forces 14 118 13 [1,3,10,0,9,7,11,0,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step97253 : Forces 14 118 13 [1,3,10,12,9,7,11,0,0,5,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step175164 : Forces 14 118 16 [1,3,10,0,9,7,11,12,0,5,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step175165 : Forces 14 118 16 [1,3,10,15,9,7,11,12,0,5,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c),(834,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step175166 : Forces 14 118 16 [1,3,10,0,9,7,11,12,15,5,0,6,2] [] Required := by
  refine collision 4 7 7 9 27 ?_
  decide +kernel

theorem step175167 : Forces 14 118 16 [1,3,10,0,9,7,11,12,0,5,15,6,2] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step164430 : Forces 14 118 15 [1,3,10,0,9,7,11,12,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step175164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175165⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175166⟩, True.intro⟩, step175167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138603 : Forces 14 118 14 [1,3,10,0,9,7,11,12,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step164430
  decide +kernel

theorem step97254 : Forces 14 118 13 [1,3,10,0,9,7,11,12,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step138603
  decide +kernel

theorem step97255 : Forces 14 118 13 [1,3,10,0,9,7,11,0,12,5,0,6,2] [] Required := by
  refine priced 9998 [(769,p 0x1b356a1ab495290712830841478c41862083102),(3077,p 0xb5ac4210)] ?_
  decide +kernel

theorem step97256 : Forces 14 118 13 [1,3,10,0,9,7,11,0,0,5,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step56672 : Forces 14 118 12 [1,3,10,0,9,7,11,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97253⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97254⟩, step97255⟩, True.intro⟩, step97256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97257 : Forces 14 118 13 [1,3,10,0,9,7,0,11,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step97258 : Forces 14 118 13 [1,3,10,12,9,7,0,11,0,5,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step175168 : Forces 14 118 16 [1,3,10,0,9,7,12,11,0,5,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step175169 : Forces 14 118 16 [1,3,10,15,9,7,12,11,0,5,0,6,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step185281 : Forces 14 118 18 [1,3,10,0,9,7,12,11,15,5,0,6,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185282 : Forces 14 118 18 [1,3,10,17,9,7,12,11,15,5,0,6,2] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step185283 : Forces 14 118 18 [1,3,10,0,9,7,12,11,15,5,17,6,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step181708 : Forces 14 118 17 [1,3,10,0,9,7,12,11,15,5,0,6,2] [] Required := by
  refine splitGap ?_ step185281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185282⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175170 : Forces 14 118 16 [1,3,10,0,9,7,12,11,15,5,0,6,2] [] Required := by
  refine advance 4 6 ?_ step181708
  decide +kernel

theorem step175171 : Forces 14 118 16 [1,3,10,0,9,7,12,11,0,5,15,6,2] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step164431 : Forces 14 118 15 [1,3,10,0,9,7,12,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step175168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175169⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175170⟩, True.intro⟩, step175171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138604 : Forces 14 118 14 [1,3,10,0,9,7,12,11,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step164431
  decide +kernel

theorem step97259 : Forces 14 118 13 [1,3,10,0,9,7,12,11,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step138604
  decide +kernel

theorem step97260 : Forces 14 118 13 [1,3,10,0,9,7,0,11,12,5,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b58739c2108)] ?_
  decide +kernel

theorem step97261 : Forces 14 118 13 [1,3,10,0,9,7,0,11,0,5,12,6,2] [] Required := by
  refine priced 9 [(1,p 0x5ca4a0890730739468841842082102),(1,p 0xa94941120e6162106)] ?_
  decide +kernel

theorem step56673 : Forces 14 118 12 [1,3,10,0,9,7,0,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97258⟩, True.intro⟩, True.intro⟩, step97259⟩, True.intro⟩, step97260⟩, True.intro⟩, step97261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56674 : Forces 14 118 12 [1,3,10,0,9,7,0,0,11,5,0,6,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step56675 : Forces 14 118 12 [1,3,10,0,9,7,0,0,0,5,11,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step30610 : Forces 14 118 11 [1,3,10,0,9,7,0,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56671⟩, True.intro⟩, True.intro⟩, step56672⟩, step56673⟩, step56674⟩, True.intro⟩, step56675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56676 : Forces 14 118 12 [1,3,0,10,9,7,0,0,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c834518828c2),(2,p 0x366ad45554c839839ca24418820c2),(2,p 0x356b269a239cc1c318818c2)] ?_
  decide +kernel

theorem step56677 : Forces 14 118 12 [1,3,11,10,9,7,0,0,0,5,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step97262 : Forces 14 118 13 [1,3,0,10,9,7,11,0,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step97263 : Forces 14 118 13 [1,3,12,10,9,7,11,0,0,5,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step138605 : Forces 14 118 14 [1,3,0,10,9,7,11,12,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step138606 : Forces 14 118 14 [1,3,13,10,9,7,11,12,0,5,0,6,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step138607 : Forces 14 118 14 [1,3,0,10,9,7,11,12,13,5,0,6,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step138608 : Forces 14 118 14 [1,3,0,10,9,7,11,12,0,5,13,6,2] [] Required := by
  refine collision 3 5 10 12 19 ?_
  decide +kernel

theorem step97264 : Forces 14 118 13 [1,3,0,10,9,7,11,12,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138607⟩, True.intro⟩, step138608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97265 : Forces 14 118 13 [1,3,0,10,9,7,11,0,12,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step97266 : Forces 14 118 13 [1,3,0,10,9,7,11,0,0,5,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step56678 : Forces 14 118 12 [1,3,0,10,9,7,11,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97263⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97264⟩, step97265⟩, True.intro⟩, step97266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97267 : Forces 14 118 13 [1,3,0,10,9,7,0,11,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step97268 : Forces 14 118 13 [1,3,12,10,9,7,0,11,0,5,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step97269 : Forces 14 118 13 [1,3,0,10,9,7,12,11,0,5,0,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step97270 : Forces 14 118 13 [1,3,0,10,9,7,0,11,12,5,0,6,2] [] Required := by
  refine priced 9997 [(625,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(208,p 0xd9ab50d5a46ad054939841ca34618830c2)] ?_
  decide +kernel

theorem step97271 : Forces 14 118 13 [1,3,0,10,9,7,0,11,0,5,12,6,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd4a0a94730839441c834618830c2),(833,p 0x2e525044839839ca24418820c2)] ?_
  decide +kernel

theorem step56679 : Forces 14 118 12 [1,3,0,10,9,7,0,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97268⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97269⟩, True.intro⟩, step97270⟩, True.intro⟩, step97271⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56680 : Forces 14 118 12 [1,3,0,10,9,7,0,0,11,5,0,6,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step56681 : Forces 14 118 12 [1,3,0,10,9,7,0,0,0,5,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step30611 : Forces 14 118 11 [1,3,0,10,9,7,0,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56677⟩, True.intro⟩, True.intro⟩, True.intro⟩, step56678⟩, step56679⟩, step56680⟩, True.intro⟩, step56681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56682 : Forces 14 118 12 [1,3,0,0,9,7,10,0,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step97272 : Forces 14 118 13 [1,3,11,0,9,7,10,0,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step97273 : Forces 14 118 13 [1,3,11,12,9,7,10,0,0,5,0,6,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step138609 : Forces 14 118 14 [1,3,11,0,9,7,10,12,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step138610 : Forces 14 118 14 [1,3,11,13,9,7,10,12,0,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step138611 : Forces 14 118 14 [1,3,11,0,9,7,10,12,13,5,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac2108)] ?_
  decide +kernel

theorem step138612 : Forces 14 118 14 [1,3,11,0,9,7,10,12,0,5,13,6,2] [] Required := by
  refine collision 4 7 9 13 26 ?_
  decide +kernel

theorem step97274 : Forces 14 118 13 [1,3,11,0,9,7,10,12,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138611⟩, True.intro⟩, step138612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97275 : Forces 14 118 13 [1,3,11,0,9,7,10,0,12,5,0,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step97276 : Forces 14 118 13 [1,3,11,0,9,7,10,0,0,5,12,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step56683 : Forces 14 118 12 [1,3,11,0,9,7,10,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97273⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97274⟩, step97275⟩, True.intro⟩, step97276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97277 : Forces 14 118 13 [1,3,0,11,9,7,10,0,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step97278 : Forces 14 118 13 [1,3,12,11,9,7,10,0,0,5,0,6,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step138613 : Forces 14 118 14 [1,3,0,11,9,7,10,12,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step138614 : Forces 14 118 14 [1,3,13,11,9,7,10,12,0,5,0,6,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step138615 : Forces 14 118 14 [1,3,0,11,9,7,10,12,13,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad034518828c2)] ?_
  decide +kernel

theorem step138616 : Forces 14 118 14 [1,3,0,11,9,7,10,12,0,5,13,6,2] [] Required := by
  refine collision 4 7 9 13 26 ?_
  decide +kernel

theorem step97279 : Forces 14 118 13 [1,3,0,11,9,7,10,12,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138614⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138615⟩, True.intro⟩, step138616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97280 : Forces 14 118 13 [1,3,0,11,9,7,10,0,12,5,0,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step97281 : Forces 14 118 13 [1,3,0,11,9,7,10,0,0,5,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step56684 : Forces 14 118 12 [1,3,0,11,9,7,10,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97279⟩, step97280⟩, True.intro⟩, step97281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97282 : Forces 14 118 13 [1,3,0,0,9,7,10,11,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step97283 : Forces 14 118 13 [1,3,12,0,9,7,10,11,0,5,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step97284 : Forces 14 118 13 [1,3,0,12,9,7,10,11,0,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step97285 : Forces 14 118 13 [1,3,0,0,9,7,10,11,12,5,0,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step97286 : Forces 14 118 13 [1,3,0,0,9,7,10,11,0,5,12,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step56685 : Forces 14 118 12 [1,3,0,0,9,7,10,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97283⟩, step97284⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97285⟩, True.intro⟩, step97286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56686 : Forces 14 118 12 [1,3,0,0,9,7,10,0,11,5,0,6,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step56687 : Forces 14 118 12 [1,3,0,0,9,7,10,0,0,5,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step30612 : Forces 14 118 11 [1,3,0,0,9,7,10,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56683⟩, step56684⟩, True.intro⟩, True.intro⟩, True.intro⟩, step56685⟩, step56686⟩, True.intro⟩, step56687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56688 : Forces 14 118 12 [1,3,0,0,9,7,0,10,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step97287 : Forces 14 118 13 [1,3,11,0,9,7,0,10,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step97288 : Forces 14 118 13 [1,3,11,12,9,7,0,10,0,5,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step138617 : Forces 14 118 14 [1,3,11,0,9,7,12,10,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step138618 : Forces 14 118 14 [1,3,11,13,9,7,12,10,0,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step138619 : Forces 14 118 14 [1,3,11,0,9,7,12,10,13,5,0,6,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step138620 : Forces 14 118 14 [1,3,11,0,9,7,12,10,0,5,13,6,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step97289 : Forces 14 118 13 [1,3,11,0,9,7,12,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138619⟩, True.intro⟩, step138620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138621 : Forces 14 118 14 [1,3,11,0,9,7,0,10,12,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step138622 : Forces 14 118 14 [1,3,11,13,9,7,0,10,12,5,0,6,2] [] Required := by
  refine collision 1 4 7 10 27 ?_
  decide +kernel

theorem step186512 : Forces 14 118 19 [1,3,11,0,9,7,13,10,12,5,0,6,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186513 : Forces 14 118 19 [1,3,11,18,9,7,13,10,12,5,0,6,2] [] Required := by
  refine collision 3 5 7 10 27 ?_
  decide +kernel

theorem step186514 : Forces 14 118 19 [1,3,11,0,9,7,13,10,12,5,18,6,2] [] Required := by
  refine collision 4 7 9 12 29 ?_
  decide +kernel

theorem step185284 : Forces 14 118 18 [1,3,11,0,9,7,13,10,12,5,0,6,2] [] Required := by
  refine splitGap ?_ step186512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186513⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186514⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181709 : Forces 14 118 17 [1,3,11,0,9,7,13,10,12,5,0,6,2] [] Required := by
  refine advance 8 10 ?_ step185284
  decide +kernel

theorem step175172 : Forces 14 118 16 [1,3,11,0,9,7,13,10,12,5,0,6,2] [] Required := by
  refine advance 4 6 ?_ step181709
  decide +kernel

theorem step164432 : Forces 14 118 15 [1,3,11,0,9,7,13,10,12,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step175172
  decide +kernel

theorem step138623 : Forces 14 118 14 [1,3,11,0,9,7,13,10,12,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step164432
  decide +kernel

theorem step138624 : Forces 14 118 14 [1,3,11,0,9,7,0,10,12,5,13,6,2] [] Required := by
  refine priced 58 [(4,p 0xa92730839478c41852082902),(2,p 0x990730739468841842082102),(2,p 0x4473982108)] ?_
  decide +kernel

theorem step97290 : Forces 14 118 13 [1,3,11,0,9,7,0,10,12,5,0,6,2] [] Required := by
  refine splitGap ?_ step138621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138622⟩, True.intro⟩, True.intro⟩, step138623⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97291 : Forces 14 118 13 [1,3,11,0,9,7,0,10,0,5,12,6,2] [] Required := by
  refine priced 9 [(1,p 0x5ca4a0890730739468841842082102),(1,p 0xa94941120e6162106)] ?_
  decide +kernel

theorem step56689 : Forces 14 118 12 [1,3,11,0,9,7,0,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97288⟩, True.intro⟩, True.intro⟩, step97289⟩, True.intro⟩, step97290⟩, True.intro⟩, step97291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97292 : Forces 14 118 13 [1,3,0,11,9,7,0,10,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step97293 : Forces 14 118 13 [1,3,12,11,9,7,0,10,0,5,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step138625 : Forces 14 118 14 [1,3,0,11,9,7,12,10,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step138626 : Forces 14 118 14 [1,3,13,11,9,7,12,10,0,5,0,6,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step138627 : Forces 14 118 14 [1,3,0,11,9,7,12,10,13,5,0,6,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step138628 : Forces 14 118 14 [1,3,0,11,9,7,12,10,0,5,13,6,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step97294 : Forces 14 118 13 [1,3,0,11,9,7,12,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138626⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138627⟩, True.intro⟩, step138628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97295 : Forces 14 118 13 [1,3,0,11,9,7,0,10,12,5,0,6,2] [] Required := by
  refine collision 3 6 7 10 27 ?_
  decide +kernel

theorem step97296 : Forces 14 118 13 [1,3,0,11,9,7,0,10,0,5,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step56690 : Forces 14 118 12 [1,3,0,11,9,7,0,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97293⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97294⟩, True.intro⟩, step97295⟩, True.intro⟩, step97296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97297 : Forces 14 118 13 [1,3,0,0,9,7,11,10,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step97298 : Forces 14 118 13 [1,3,12,0,9,7,11,10,0,5,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step97299 : Forces 14 118 13 [1,3,0,12,9,7,11,10,0,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step97300 : Forces 14 118 13 [1,3,0,0,9,7,11,10,12,5,0,6,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step97301 : Forces 14 118 13 [1,3,0,0,9,7,11,10,0,5,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step56691 : Forces 14 118 12 [1,3,0,0,9,7,11,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97298⟩, step97299⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97300⟩, True.intro⟩, step97301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56692 : Forces 14 118 12 [1,3,0,0,9,7,0,10,11,5,0,6,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step56693 : Forces 14 118 12 [1,3,0,0,9,7,0,10,0,5,11,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step30613 : Forces 14 118 11 [1,3,0,0,9,7,0,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56689⟩, step56690⟩, True.intro⟩, True.intro⟩, step56691⟩, True.intro⟩, step56692⟩, True.intro⟩, step56693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56694 : Forces 14 118 12 [1,3,0,0,9,7,0,0,10,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step56695 : Forces 14 118 12 [1,3,11,0,9,7,0,0,10,5,0,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step56696 : Forces 14 118 12 [1,3,0,11,9,7,0,0,10,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step97302 : Forces 14 118 13 [1,3,0,0,9,7,11,0,10,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step97303 : Forces 14 118 13 [1,3,12,0,9,7,11,0,10,5,0,6,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step97304 : Forces 14 118 13 [1,3,0,12,9,7,11,0,10,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step97305 : Forces 14 118 13 [1,3,0,0,9,7,11,12,10,5,0,6,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step97306 : Forces 14 118 13 [1,3,0,0,9,7,11,0,10,5,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step56697 : Forces 14 118 12 [1,3,0,0,9,7,11,0,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step97302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97303⟩, step97304⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97305⟩, True.intro⟩, True.intro⟩, step97306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56698 : Forces 14 118 12 [1,3,0,0,9,7,0,11,10,5,0,6,2] [] Required := by
  refine priced 9999 [(208,p 0x366ad435691ab41728e614728f34618830c2),(417,p 0x366ad435691ab41528e612728f34618830c2),(208,p 0x366ad4356916b41524e610728d2c518828c2),(209,p 0xb5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step56699 : Forces 14 118 12 [1,3,0,0,9,7,0,0,10,5,11,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step30614 : Forces 14 118 11 [1,3,0,0,9,7,0,0,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step56694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56695⟩, step56696⟩, True.intro⟩, True.intro⟩, step56697⟩, step56698⟩, True.intro⟩, True.intro⟩, step56699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30615 : Forces 14 118 11 [1,3,0,0,9,7,0,0,0,5,10,6,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step16588 : Forces 14 118 10 [1,3,0,0,9,7,0,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step30609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30610⟩, step30611⟩, True.intro⟩, True.intro⟩, step30612⟩, step30613⟩, step30614⟩, True.intro⟩, step30615⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
