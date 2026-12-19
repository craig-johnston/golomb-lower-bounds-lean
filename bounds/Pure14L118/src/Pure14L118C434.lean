import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32001 : Forces 14 118 11 [1,3,0,8,0,6,0,0,0,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e622394834518828c2),(2,p 0xd9ab51555320e61e314824418820c2),(2,p 0x6ad64d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step32002 : Forces 14 118 11 [1,3,10,8,0,6,0,0,0,9,0,5,2] [] Required := by
  refine priced 10000 [(714,p 0x1b2d6a2a9a239cc3462902946),(1429,p 0xd96b5154d11ce61a2948),(714,p 0x18b5954d11ce61a2948),(1429,p 0x94a439ce)] ?_
  decide +kernel

theorem step59418 : Forces 14 118 12 [1,3,0,8,10,6,0,0,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c834518828c2),(2,p 0x366ad45554c839839ca24418820c2),(2,p 0x356b269a239cc1c318818c2)] ?_
  decide +kernel

theorem step59419 : Forces 14 118 12 [1,3,11,8,10,6,0,0,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step102019 : Forces 14 118 13 [1,3,0,8,10,6,11,0,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step102020 : Forces 14 118 13 [1,3,12,8,10,6,11,0,0,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step142277 : Forces 14 118 14 [1,3,0,8,10,6,11,12,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step142278 : Forces 14 118 14 [1,3,13,8,10,6,11,12,0,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step142279 : Forces 14 118 14 [1,3,0,8,10,6,11,12,13,9,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step142280 : Forces 14 118 14 [1,3,0,8,10,6,11,12,0,9,13,5,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step102021 : Forces 14 118 13 [1,3,0,8,10,6,11,12,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step142277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142279⟩, True.intro⟩, step142280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142281 : Forces 14 118 14 [1,3,0,8,10,6,11,0,12,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step142282 : Forces 14 118 14 [1,3,13,8,10,6,11,0,12,9,0,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step142283 : Forces 14 118 14 [1,3,0,8,10,6,11,13,12,9,0,5,2] [] Required := by
  refine collision 3 6 6 8 24 ?_
  decide +kernel

theorem step142284 : Forces 14 118 14 [1,3,0,8,10,6,11,0,12,9,13,5,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step102022 : Forces 14 118 13 [1,3,0,8,10,6,11,0,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step142281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142282⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142283⟩, True.intro⟩, True.intro⟩, step142284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102023 : Forces 14 118 13 [1,3,0,8,10,6,11,0,0,9,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step59420 : Forces 14 118 12 [1,3,0,8,10,6,11,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step102019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102020⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102021⟩, step102022⟩, True.intro⟩, step102023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102024 : Forces 14 118 13 [1,3,0,8,10,6,0,11,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step102025 : Forces 14 118 13 [1,3,12,8,10,6,0,11,0,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step102026 : Forces 14 118 13 [1,3,0,8,10,6,12,11,0,9,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step102027 : Forces 14 118 13 [1,3,0,8,10,6,0,11,12,9,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step142285 : Forces 14 118 14 [1,3,0,8,10,6,0,11,0,9,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step142286 : Forces 14 118 14 [1,3,13,8,10,6,0,11,0,9,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step142287 : Forces 14 118 14 [1,3,0,8,10,6,13,11,0,9,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step142288 : Forces 14 118 14 [1,3,0,8,10,6,0,11,13,9,12,5,2] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step102028 : Forces 14 118 13 [1,3,0,8,10,6,0,11,0,9,12,5,2] [] Required := by
  refine splitGap ?_ step142285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142286⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142287⟩, True.intro⟩, step142288⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59421 : Forces 14 118 12 [1,3,0,8,10,6,0,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step102024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102025⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102026⟩, True.intro⟩, step102027⟩, True.intro⟩, step102028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102029 : Forces 14 118 13 [1,3,0,8,10,6,0,0,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839439c834518828c2),(2,p 0xd9ab5154c839839ca24418820c2),(2,p 0xd5ac9a239cc1c318818c2)] ?_
  decide +kernel

theorem step102030 : Forces 14 118 13 [1,3,12,8,10,6,0,0,11,9,0,5,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step102031 : Forces 14 118 13 [1,3,0,8,10,6,12,0,11,9,0,5,2] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step102032 : Forces 14 118 13 [1,3,0,8,10,6,0,12,11,9,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step142289 : Forces 14 118 14 [1,3,0,8,10,6,0,0,11,9,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x2ea92730839439c834518828c2),(2,p 0x154c839839ca24418820c2),(2,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step142290 : Forces 14 118 14 [1,3,13,8,10,6,0,0,11,9,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step142291 : Forces 14 118 14 [1,3,0,8,10,6,13,0,11,9,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step142292 : Forces 14 118 14 [1,3,0,8,10,6,0,13,11,9,12,5,2] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step102033 : Forces 14 118 13 [1,3,0,8,10,6,0,0,11,9,12,5,2] [] Required := by
  refine splitGap ?_ step142289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142290⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142291⟩, step142292⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59422 : Forces 14 118 12 [1,3,0,8,10,6,0,0,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step102029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102030⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102031⟩, step102032⟩, True.intro⟩, True.intro⟩, step102033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59423 : Forces 14 118 12 [1,3,0,8,10,6,0,0,0,9,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step32003 : Forces 14 118 11 [1,3,0,8,10,6,0,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step59418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59419⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59420⟩, step59421⟩, step59422⟩, True.intro⟩, step59423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59424 : Forces 14 118 12 [1,3,0,8,0,6,10,0,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step59425 : Forces 14 118 12 [1,3,11,8,0,6,10,0,0,9,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x6cb5a8aa6420e21061a3148)] ?_
  decide +kernel

theorem step102034 : Forces 14 118 13 [1,3,0,8,11,6,10,0,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step102035 : Forces 14 118 13 [1,3,12,8,11,6,10,0,0,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step142293 : Forces 14 118 14 [1,3,0,8,11,6,10,12,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step142294 : Forces 14 118 14 [1,3,13,8,11,6,10,12,0,9,0,5,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step142295 : Forces 14 118 14 [1,3,0,8,11,6,10,12,13,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step142296 : Forces 14 118 14 [1,3,0,8,11,6,10,12,0,9,13,5,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step102036 : Forces 14 118 13 [1,3,0,8,11,6,10,12,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step142293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142294⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142295⟩, True.intro⟩, step142296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142297 : Forces 14 118 14 [1,3,0,8,11,6,10,0,12,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step142298 : Forces 14 118 14 [1,3,13,8,11,6,10,0,12,9,0,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step142299 : Forces 14 118 14 [1,3,0,8,11,6,10,13,12,9,0,5,2] [] Required := by
  refine collision 3 6 7 9 25 ?_
  decide +kernel

theorem step142300 : Forces 14 118 14 [1,3,0,8,11,6,10,0,12,9,13,5,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step102037 : Forces 14 118 13 [1,3,0,8,11,6,10,0,12,9,0,5,2] [] Required := by
  refine splitGap ?_ step142297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142298⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142299⟩, True.intro⟩, True.intro⟩, step142300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102038 : Forces 14 118 13 [1,3,0,8,11,6,10,0,0,9,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step59426 : Forces 14 118 12 [1,3,0,8,11,6,10,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step102034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102035⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102036⟩, step102037⟩, True.intro⟩, step102038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102039 : Forces 14 118 13 [1,3,0,8,0,6,10,11,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step102040 : Forces 14 118 13 [1,3,12,8,0,6,10,11,0,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step142301 : Forces 14 118 14 [1,3,0,8,12,6,10,11,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step142302 : Forces 14 118 14 [1,3,13,8,12,6,10,11,0,9,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step165926 : Forces 14 118 15 [1,3,0,8,12,6,10,11,13,9,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step165927 : Forces 14 118 15 [1,3,14,8,12,6,10,11,13,9,0,5,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step165928 : Forces 14 118 15 [1,3,0,8,12,6,10,11,13,9,14,5,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step142303 : Forces 14 118 14 [1,3,0,8,12,6,10,11,13,9,0,5,2] [] Required := by
  refine splitGap ?_ step165926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165927⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142304 : Forces 14 118 14 [1,3,0,8,12,6,10,11,0,9,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step102041 : Forces 14 118 13 [1,3,0,8,12,6,10,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step142301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142302⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142303⟩, True.intro⟩, step142304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102042 : Forces 14 118 13 [1,3,0,8,0,6,10,11,12,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step102043 : Forces 14 118 13 [1,3,0,8,0,6,10,11,0,9,12,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step59427 : Forces 14 118 12 [1,3,0,8,0,6,10,11,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step102039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102040⟩, True.intro⟩, step102041⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102042⟩, True.intro⟩, step102043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102044 : Forces 14 118 13 [1,3,0,8,0,6,10,0,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step102045 : Forces 14 118 13 [1,3,12,8,0,6,10,0,11,9,0,5,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step102046 : Forces 14 118 13 [1,3,0,8,12,6,10,0,11,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step142305 : Forces 14 118 14 [1,3,0,8,0,6,10,12,11,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step142306 : Forces 14 118 14 [1,3,13,8,0,6,10,12,11,9,0,5,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step165929 : Forces 14 118 15 [1,3,0,8,13,6,10,12,11,9,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step165930 : Forces 14 118 15 [1,3,14,8,13,6,10,12,11,9,0,5,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step165931 : Forces 14 118 15 [1,3,0,8,13,6,10,12,11,9,14,5,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step142307 : Forces 14 118 14 [1,3,0,8,13,6,10,12,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step165929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165930⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142308 : Forces 14 118 14 [1,3,0,8,0,6,10,12,11,9,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step102047 : Forces 14 118 13 [1,3,0,8,0,6,10,12,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step142305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142306⟩, True.intro⟩, step142307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102048 : Forces 14 118 13 [1,3,0,8,0,6,10,0,11,9,12,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step59428 : Forces 14 118 12 [1,3,0,8,0,6,10,0,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step102044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102045⟩, True.intro⟩, step102046⟩, True.intro⟩, True.intro⟩, step102047⟩, True.intro⟩, True.intro⟩, step102048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59429 : Forces 14 118 12 [1,3,0,8,0,6,10,0,0,9,11,5,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step32004 : Forces 14 118 11 [1,3,0,8,0,6,10,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step59424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59425⟩, True.intro⟩, step59426⟩, True.intro⟩, True.intro⟩, step59427⟩, step59428⟩, True.intro⟩, step59429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59430 : Forces 14 118 12 [1,3,0,8,0,6,0,10,0,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step59431 : Forces 14 118 12 [1,3,11,8,0,6,0,10,0,9,0,5,2] [] Required := by
  refine priced 10004 [(417,p 0x366ad46cb4a0a9473111ca40c51862883142),(833,p 0x6cc5a8a94941120e61a3148),(417,p 0x6cb5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step102049 : Forces 14 118 13 [1,3,0,8,11,6,0,10,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step102050 : Forces 14 118 13 [1,3,12,8,11,6,0,10,0,9,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step142309 : Forces 14 118 14 [1,3,0,8,11,6,12,10,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step142310 : Forces 14 118 14 [1,3,13,8,11,6,12,10,0,9,0,5,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step142311 : Forces 14 118 14 [1,3,0,8,11,6,12,10,13,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step142312 : Forces 14 118 14 [1,3,0,8,11,6,12,10,0,9,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step102051 : Forces 14 118 13 [1,3,0,8,11,6,12,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step142309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142310⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142311⟩, True.intro⟩, step142312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102052 : Forces 14 118 13 [1,3,0,8,11,6,0,10,12,9,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step102053 : Forces 14 118 13 [1,3,0,8,11,6,0,10,0,9,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step59432 : Forces 14 118 12 [1,3,0,8,11,6,0,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step102049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102050⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102051⟩, True.intro⟩, step102052⟩, True.intro⟩, step102053⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102054 : Forces 14 118 13 [1,3,0,8,0,6,11,10,0,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step142313 : Forces 14 118 14 [1,3,12,8,0,6,11,10,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a5029271293111ca40c51852882942),(2,p 0x1b356a2a525025271e3148),(2,p 0x6ad64c94a0314a)] ?_
  decide +kernel

theorem step142314 : Forces 14 118 14 [1,3,12,8,13,6,11,10,0,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step142315 : Forces 14 118 14 [1,3,12,8,0,6,11,10,13,9,0,5,2] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step142316 : Forces 14 118 14 [1,3,12,8,0,6,11,10,0,9,13,5,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step102055 : Forces 14 118 13 [1,3,12,8,0,6,11,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step142313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142314⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142315⟩, True.intro⟩, step142316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142317 : Forces 14 118 14 [1,3,0,8,12,6,11,10,0,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step142318 : Forces 14 118 14 [1,3,13,8,12,6,11,10,0,9,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step142319 : Forces 14 118 14 [1,3,0,8,12,6,11,10,13,9,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step142320 : Forces 14 118 14 [1,3,0,8,12,6,11,10,0,9,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step102056 : Forces 14 118 13 [1,3,0,8,12,6,11,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step142317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142318⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142319⟩, True.intro⟩, step142320⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102057 : Forces 14 118 13 [1,3,0,8,0,6,11,10,12,9,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step102058 : Forces 14 118 13 [1,3,0,8,0,6,11,10,0,9,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step59433 : Forces 14 118 12 [1,3,0,8,0,6,11,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step102054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102055⟩, True.intro⟩, step102056⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102057⟩, True.intro⟩, step102058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102059 : Forces 14 118 13 [1,3,0,8,0,6,0,10,11,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step102060 : Forces 14 118 13 [1,3,12,8,0,6,0,10,11,9,0,5,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step102061 : Forces 14 118 13 [1,3,0,8,12,6,0,10,11,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step142321 : Forces 14 118 14 [1,3,0,8,0,6,12,10,11,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step142322 : Forces 14 118 14 [1,3,13,8,0,6,12,10,11,9,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step142323 : Forces 14 118 14 [1,3,0,8,13,6,12,10,11,9,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step142324 : Forces 14 118 14 [1,3,0,8,0,6,12,10,11,9,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step102062 : Forces 14 118 13 [1,3,0,8,0,6,12,10,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step142321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142322⟩, True.intro⟩, step142323⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102063 : Forces 14 118 13 [1,3,0,8,0,6,0,10,11,9,12,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step59434 : Forces 14 118 12 [1,3,0,8,0,6,0,10,11,9,0,5,2] [] Required := by
  refine splitGap ?_ step102059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102060⟩, True.intro⟩, step102061⟩, True.intro⟩, step102062⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102063⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102064 : Forces 14 118 13 [1,3,0,8,0,6,0,10,0,9,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step102065 : Forces 14 118 13 [1,3,12,8,0,6,0,10,0,9,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step102066 : Forces 14 118 13 [1,3,0,8,12,6,0,10,0,9,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step102067 : Forces 14 118 13 [1,3,0,8,0,6,12,10,0,9,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step102068 : Forces 14 118 13 [1,3,0,8,0,6,0,10,12,9,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step59435 : Forces 14 118 12 [1,3,0,8,0,6,0,10,0,9,11,5,2] [] Required := by
  refine splitGap ?_ step102064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102065⟩, True.intro⟩, step102066⟩, True.intro⟩, step102067⟩, True.intro⟩, step102068⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32005 : Forces 14 118 11 [1,3,0,8,0,6,0,10,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step59430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59431⟩, True.intro⟩, step59432⟩, True.intro⟩, step59433⟩, True.intro⟩, step59434⟩, True.intro⟩, step59435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59436 : Forces 14 118 12 [1,3,0,8,0,6,0,0,10,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e622394834518828c2),(2,p 0x366ad455320e61e314824418820c2),(2,p 0x1ab593447398314a1c318818c2)] ?_
  decide +kernel

theorem step59437 : Forces 14 118 12 [1,3,11,8,0,6,0,0,10,9,0,5,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step59438 : Forces 14 118 12 [1,3,0,8,11,6,0,0,10,9,0,5,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step102069 : Forces 14 118 13 [1,3,0,8,0,6,11,0,10,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step142325 : Forces 14 118 14 [1,3,12,8,0,6,11,0,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step142326 : Forces 14 118 14 [1,3,12,8,13,6,11,0,10,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step142327 : Forces 14 118 14 [1,3,12,8,0,6,11,13,10,9,0,5,2] [] Required := by
  refine collision 1 4 7 9 23 ?_
  decide +kernel

theorem step142328 : Forces 14 118 14 [1,3,12,8,0,6,11,0,10,9,13,5,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step102070 : Forces 14 118 13 [1,3,12,8,0,6,11,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step142325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142326⟩, True.intro⟩, True.intro⟩, step142327⟩, True.intro⟩, True.intro⟩, step142328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142329 : Forces 14 118 14 [1,3,0,8,12,6,11,0,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step142330 : Forces 14 118 14 [1,3,13,8,12,6,11,0,10,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step142331 : Forces 14 118 14 [1,3,0,8,12,6,11,13,10,9,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step142332 : Forces 14 118 14 [1,3,0,8,12,6,11,0,10,9,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step102071 : Forces 14 118 13 [1,3,0,8,12,6,11,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step142329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142330⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142331⟩, True.intro⟩, True.intro⟩, step142332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142333 : Forces 14 118 14 [1,3,0,8,0,6,11,12,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step142334 : Forces 14 118 14 [1,3,13,8,0,6,11,12,10,9,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step142335 : Forces 14 118 14 [1,3,0,8,13,6,11,12,10,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step142336 : Forces 14 118 14 [1,3,0,8,0,6,11,12,10,9,13,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step102072 : Forces 14 118 13 [1,3,0,8,0,6,11,12,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step142333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142334⟩, True.intro⟩, step142335⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102073 : Forces 14 118 13 [1,3,0,8,0,6,11,0,10,9,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step59439 : Forces 14 118 12 [1,3,0,8,0,6,11,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step102069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102070⟩, True.intro⟩, step102071⟩, True.intro⟩, True.intro⟩, step102072⟩, True.intro⟩, True.intro⟩, step102073⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102074 : Forces 14 118 13 [1,3,0,8,0,6,0,11,10,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step142337 : Forces 14 118 14 [1,3,12,8,0,6,0,11,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step142338 : Forces 14 118 14 [1,3,12,8,13,6,0,11,10,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step142339 : Forces 14 118 14 [1,3,12,8,0,6,13,11,10,9,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step142340 : Forces 14 118 14 [1,3,12,8,0,6,0,11,10,9,13,5,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step102075 : Forces 14 118 13 [1,3,12,8,0,6,0,11,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step142337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142338⟩, True.intro⟩, step142339⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102076 : Forces 14 118 13 [1,3,0,8,12,6,0,11,10,9,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step142341 : Forces 14 118 14 [1,3,0,8,0,6,12,11,10,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step142342 : Forces 14 118 14 [1,3,13,8,0,6,12,11,10,9,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step142343 : Forces 14 118 14 [1,3,0,8,13,6,12,11,10,9,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step142344 : Forces 14 118 14 [1,3,0,8,0,6,12,11,10,9,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step102077 : Forces 14 118 13 [1,3,0,8,0,6,12,11,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step142341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142342⟩, True.intro⟩, step142343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102078 : Forces 14 118 13 [1,3,0,8,0,6,0,11,10,9,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step59440 : Forces 14 118 12 [1,3,0,8,0,6,0,11,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step102074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102075⟩, True.intro⟩, step102076⟩, True.intro⟩, step102077⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59441 : Forces 14 118 12 [1,3,0,8,0,6,0,0,10,9,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x55320e61e314824418820c2)] ?_
  decide +kernel

theorem step32006 : Forces 14 118 11 [1,3,0,8,0,6,0,0,10,9,0,5,2] [] Required := by
  refine splitGap ?_ step59436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59437⟩, True.intro⟩, step59438⟩, True.intro⟩, step59439⟩, step59440⟩, True.intro⟩, True.intro⟩, step59441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32007 : Forces 14 118 11 [1,3,0,8,0,6,0,0,0,9,10,5,2] [] Required := by
  refine priced 10003 [(556,p 0x1b55320e61e394824418820c2),(1111,p 0x1755120e61e314824418820c2),(555,p 0x44739c294a)] ?_
  decide +kernel

theorem step17374 : Forces 14 118 10 [1,3,0,8,0,6,0,0,0,9,0,5,2] [] Required := by
  refine splitGap ?_ step32001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32002⟩, True.intro⟩, step32003⟩, True.intro⟩, step32004⟩, step32005⟩, step32006⟩, True.intro⟩, step32007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32008 : Forces 14 118 11 [1,3,0,8,0,6,0,0,0,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5d524e622394834518828c2),(2,p 0x6d555320e61e314824418820c2),(2,p 0x154d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step32009 : Forces 14 118 11 [1,3,10,8,0,6,0,0,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step32010 : Forces 14 118 11 [1,3,0,8,10,6,0,0,0,0,9,5,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step32011 : Forces 14 118 11 [1,3,0,8,0,6,10,0,0,0,9,5,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step59442 : Forces 14 118 12 [1,3,0,8,0,6,0,10,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step59443 : Forces 14 118 12 [1,3,11,8,0,6,0,10,0,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step102079 : Forces 14 118 13 [1,3,0,8,11,6,0,10,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step102080 : Forces 14 118 13 [1,3,12,8,11,6,0,10,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step142345 : Forces 14 118 14 [1,3,0,8,11,6,12,10,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step142346 : Forces 14 118 14 [1,3,13,8,11,6,12,10,0,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step176214 : Forces 14 118 16 [1,3,0,8,11,6,12,10,13,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step176215 : Forces 14 118 16 [1,3,15,8,11,6,12,10,13,0,9,5,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step176216 : Forces 14 118 16 [1,3,0,8,11,6,12,10,13,15,9,5,2] [] Required := by
  refine collision 4 7 9 12 29 ?_
  decide +kernel

theorem step165932 : Forces 14 118 15 [1,3,0,8,11,6,12,10,13,0,9,5,2] [] Required := by
  refine splitGap ?_ step176214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176215⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176216⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142347 : Forces 14 118 14 [1,3,0,8,11,6,12,10,13,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step165932
  decide +kernel

theorem step142348 : Forces 14 118 14 [1,3,0,8,11,6,12,10,0,13,9,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step102081 : Forces 14 118 13 [1,3,0,8,11,6,12,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step142345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142346⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142347⟩, step142348⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142349 : Forces 14 118 14 [1,3,0,8,11,6,0,10,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step142350 : Forces 14 118 14 [1,3,13,8,11,6,0,10,12,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step142351 : Forces 14 118 14 [1,3,0,8,11,6,13,10,12,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step142352 : Forces 14 118 14 [1,3,0,8,11,6,0,10,12,13,9,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step102082 : Forces 14 118 13 [1,3,0,8,11,6,0,10,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step142349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142350⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142351⟩, True.intro⟩, True.intro⟩, step142352⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142353 : Forces 14 118 14 [1,3,0,8,11,6,0,10,0,12,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step142354 : Forces 14 118 14 [1,3,13,8,11,6,0,10,0,12,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step142355 : Forces 14 118 14 [1,3,0,8,11,6,13,10,0,12,9,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step142356 : Forces 14 118 14 [1,3,0,8,11,6,0,10,13,12,9,5,2] [] Required := by
  refine collision 3 6 8 10 25 ?_
  decide +kernel

theorem step102083 : Forces 14 118 13 [1,3,0,8,11,6,0,10,0,12,9,5,2] [] Required := by
  refine splitGap ?_ step142353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142354⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142355⟩, True.intro⟩, step142356⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59444 : Forces 14 118 12 [1,3,0,8,11,6,0,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step102079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102080⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102081⟩, True.intro⟩, step102082⟩, step102083⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102084 : Forces 14 118 13 [1,3,0,8,0,6,11,10,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step102085 : Forces 14 118 13 [1,3,12,8,0,6,11,10,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step142357 : Forces 14 118 14 [1,3,0,8,12,6,11,10,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step142358 : Forces 14 118 14 [1,3,13,8,12,6,11,10,0,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step176217 : Forces 14 118 16 [1,3,0,8,12,6,11,10,13,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step176218 : Forces 14 118 16 [1,3,15,8,12,6,11,10,13,0,9,5,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step176219 : Forces 14 118 16 [1,3,0,8,12,6,11,10,13,15,9,5,2] [] Required := by
  refine collision 4 7 9 12 29 ?_
  decide +kernel

theorem step165933 : Forces 14 118 15 [1,3,0,8,12,6,11,10,13,0,9,5,2] [] Required := by
  refine splitGap ?_ step176217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176218⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176219⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142359 : Forces 14 118 14 [1,3,0,8,12,6,11,10,13,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step165933
  decide +kernel

theorem step142360 : Forces 14 118 14 [1,3,0,8,12,6,11,10,0,13,9,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step102086 : Forces 14 118 13 [1,3,0,8,12,6,11,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step142357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142358⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142359⟩, step142360⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142361 : Forces 14 118 14 [1,3,0,8,0,6,11,10,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step142362 : Forces 14 118 14 [1,3,13,8,0,6,11,10,12,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step142363 : Forces 14 118 14 [1,3,0,8,13,6,11,10,12,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step142364 : Forces 14 118 14 [1,3,0,8,0,6,11,10,12,13,9,5,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step102087 : Forces 14 118 13 [1,3,0,8,0,6,11,10,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step142361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142362⟩, True.intro⟩, step142363⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142364⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102088 : Forces 14 118 13 [1,3,0,8,0,6,11,10,0,12,9,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step59445 : Forces 14 118 12 [1,3,0,8,0,6,11,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step102084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102085⟩, True.intro⟩, step102086⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102087⟩, step102088⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102089 : Forces 14 118 13 [1,3,0,8,0,6,0,10,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step102090 : Forces 14 118 13 [1,3,12,8,0,6,0,10,11,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step142365 : Forces 14 118 14 [1,3,0,8,12,6,0,10,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step142366 : Forces 14 118 14 [1,3,13,8,12,6,0,10,11,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step176220 : Forces 14 118 16 [1,3,0,8,12,6,13,10,11,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step176221 : Forces 14 118 16 [1,3,15,8,12,6,13,10,11,0,9,5,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step176222 : Forces 14 118 16 [1,3,0,8,12,6,13,10,11,15,9,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step165934 : Forces 14 118 15 [1,3,0,8,12,6,13,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step176220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176221⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176222⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142367 : Forces 14 118 14 [1,3,0,8,12,6,13,10,11,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step165934
  decide +kernel

theorem step176223 : Forces 14 118 16 [1,3,0,8,12,6,0,10,11,13,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step176224 : Forces 14 118 16 [1,3,15,8,12,6,0,10,11,13,9,5,2] [] Required := by
  refine collision 0 4 9 12 27 ?_
  decide +kernel

theorem step176225 : Forces 14 118 16 [1,3,0,8,12,6,15,10,11,13,9,5,2] [] Required := by
  refine collision 4 7 8 11 33 ?_
  decide +kernel

theorem step165935 : Forces 14 118 15 [1,3,0,8,12,6,0,10,11,13,9,5,2] [] Required := by
  refine splitGap ?_ step176223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176224⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176225⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142368 : Forces 14 118 14 [1,3,0,8,12,6,0,10,11,13,9,5,2] [] Required := by
  refine advance 10 12 ?_ step165935
  decide +kernel

theorem step102091 : Forces 14 118 13 [1,3,0,8,12,6,0,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step142365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142366⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142367⟩, True.intro⟩, True.intro⟩, step142368⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142369 : Forces 14 118 14 [1,3,0,8,0,6,12,10,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step142370 : Forces 14 118 14 [1,3,13,8,0,6,12,10,11,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step142371 : Forces 14 118 14 [1,3,0,8,13,6,12,10,11,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step142372 : Forces 14 118 14 [1,3,0,8,0,6,12,10,11,13,9,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step102092 : Forces 14 118 13 [1,3,0,8,0,6,12,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step142369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142370⟩, True.intro⟩, step142371⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142372⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102093 : Forces 14 118 13 [1,3,0,8,0,6,0,10,11,12,9,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step59446 : Forces 14 118 12 [1,3,0,8,0,6,0,10,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step102089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102090⟩, True.intro⟩, step102091⟩, True.intro⟩, step102092⟩, True.intro⟩, True.intro⟩, step102093⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102094 : Forces 14 118 13 [1,3,0,8,0,6,0,10,0,11,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step102095 : Forces 14 118 13 [1,3,12,8,0,6,0,10,0,11,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step102096 : Forces 14 118 13 [1,3,0,8,12,6,0,10,0,11,9,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step142373 : Forces 14 118 14 [1,3,0,8,0,6,12,10,0,11,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step142374 : Forces 14 118 14 [1,3,13,8,0,6,12,10,0,11,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step142375 : Forces 14 118 14 [1,3,0,8,13,6,12,10,0,11,9,5,2] [] Required := by
  refine collision 3 6 9 13 27 ?_
  decide +kernel

theorem step142376 : Forces 14 118 14 [1,3,0,8,0,6,12,10,13,11,9,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step102097 : Forces 14 118 13 [1,3,0,8,0,6,12,10,0,11,9,5,2] [] Required := by
  refine splitGap ?_ step142373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142374⟩, True.intro⟩, step142375⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102098 : Forces 14 118 13 [1,3,0,8,0,6,0,10,12,11,9,5,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step59447 : Forces 14 118 12 [1,3,0,8,0,6,0,10,0,11,9,5,2] [] Required := by
  refine splitGap ?_ step102094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102095⟩, True.intro⟩, step102096⟩, True.intro⟩, step102097⟩, True.intro⟩, step102098⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32012 : Forces 14 118 11 [1,3,0,8,0,6,0,10,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step59442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59443⟩, True.intro⟩, step59444⟩, True.intro⟩, step59445⟩, True.intro⟩, step59446⟩, step59447⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59448 : Forces 14 118 12 [1,3,0,8,0,6,0,0,10,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step59449 : Forces 14 118 12 [1,3,11,8,0,6,0,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step102099 : Forces 14 118 13 [1,3,0,8,11,6,0,0,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step102100 : Forces 14 118 13 [1,3,12,8,11,6,0,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step142377 : Forces 14 118 14 [1,3,0,8,11,6,12,0,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step142378 : Forces 14 118 14 [1,3,13,8,11,6,12,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step142379 : Forces 14 118 14 [1,3,0,8,11,6,12,13,10,0,9,5,2] [] Required := by
  refine collision 3 6 6 8 25 ?_
  decide +kernel

theorem step142380 : Forces 14 118 14 [1,3,0,8,11,6,12,0,10,13,9,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step102101 : Forces 14 118 13 [1,3,0,8,11,6,12,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step142377 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142378⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142379⟩, True.intro⟩, step142380⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142381 : Forces 14 118 14 [1,3,0,8,11,6,0,12,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step142382 : Forces 14 118 14 [1,3,13,8,11,6,0,12,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step142383 : Forces 14 118 14 [1,3,0,8,11,6,13,12,10,0,9,5,2] [] Required := by
  refine collision 3 6 6 8 25 ?_
  decide +kernel

theorem step142384 : Forces 14 118 14 [1,3,0,8,11,6,0,12,10,13,9,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step102102 : Forces 14 118 13 [1,3,0,8,11,6,0,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step142381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142382⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142383⟩, True.intro⟩, True.intro⟩, step142384⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142385 : Forces 14 118 14 [1,3,0,8,11,6,0,0,10,12,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x2ea92730839439c834518828c2),(2,p 0x154c839839ca24418820c2),(2,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step142386 : Forces 14 118 14 [1,3,13,8,11,6,0,0,10,12,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step142387 : Forces 14 118 14 [1,3,0,8,11,6,13,0,10,12,9,5,2] [] Required := by
  refine collision 3 7 8 13 38 ?_
  decide +kernel

theorem step176226 : Forces 14 118 16 [1,3,0,8,11,6,0,13,10,12,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step176227 : Forces 14 118 16 [1,3,15,8,11,6,0,13,10,12,9,5,2] [] Required := by
  refine collision 1 4 9 12 26 ?_
  decide +kernel

theorem step176228 : Forces 14 118 16 [1,3,0,8,11,6,15,13,10,12,9,5,2] [] Required := by
  refine collision 6 8 9 13 28 ?_
  decide +kernel

theorem step165936 : Forces 14 118 15 [1,3,0,8,11,6,0,13,10,12,9,5,2] [] Required := by
  refine splitGap ?_ step176226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176227⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176228⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142388 : Forces 14 118 14 [1,3,0,8,11,6,0,13,10,12,9,5,2] [] Required := by
  refine advance 10 12 ?_ step165936
  decide +kernel

theorem step102103 : Forces 14 118 13 [1,3,0,8,11,6,0,0,10,12,9,5,2] [] Required := by
  refine splitGap ?_ step142385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142386⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142387⟩, step142388⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59450 : Forces 14 118 12 [1,3,0,8,11,6,0,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step102099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102100⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102101⟩, step102102⟩, True.intro⟩, step102103⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102104 : Forces 14 118 13 [1,3,0,8,0,6,11,0,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step102105 : Forces 14 118 13 [1,3,12,8,0,6,11,0,10,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step142389 : Forces 14 118 14 [1,3,0,8,12,6,11,0,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step142390 : Forces 14 118 14 [1,3,13,8,12,6,11,0,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step176229 : Forces 14 118 16 [1,3,0,8,12,6,11,13,10,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step176230 : Forces 14 118 16 [1,3,15,8,12,6,11,13,10,0,9,5,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step176231 : Forces 14 118 16 [1,3,0,8,12,6,11,13,10,15,9,5,2] [] Required := by
  refine collision 4 7 9 12 29 ?_
  decide +kernel

theorem step165937 : Forces 14 118 15 [1,3,0,8,12,6,11,13,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step176229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176230⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176231⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142391 : Forces 14 118 14 [1,3,0,8,12,6,11,13,10,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step165937
  decide +kernel

theorem step142392 : Forces 14 118 14 [1,3,0,8,12,6,11,0,10,13,9,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step102106 : Forces 14 118 13 [1,3,0,8,12,6,11,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step142389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142390⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142391⟩, True.intro⟩, step142392⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142393 : Forces 14 118 14 [1,3,0,8,0,6,11,12,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step142394 : Forces 14 118 14 [1,3,13,8,0,6,11,12,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step176232 : Forces 14 118 16 [1,3,0,8,13,6,11,12,10,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step176233 : Forces 14 118 16 [1,3,15,8,13,6,11,12,10,0,9,5,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step176234 : Forces 14 118 16 [1,3,0,8,13,6,11,12,10,15,9,5,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step165938 : Forces 14 118 15 [1,3,0,8,13,6,11,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step176232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176233⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176234⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142395 : Forces 14 118 14 [1,3,0,8,13,6,11,12,10,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step165938
  decide +kernel

theorem step142396 : Forces 14 118 14 [1,3,0,8,0,6,11,12,10,13,9,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step102107 : Forces 14 118 13 [1,3,0,8,0,6,11,12,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step142393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142394⟩, True.intro⟩, step142395⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142396⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102108 : Forces 14 118 13 [1,3,0,8,0,6,11,0,10,12,9,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step59451 : Forces 14 118 12 [1,3,0,8,0,6,11,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step102104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102105⟩, True.intro⟩, step102106⟩, True.intro⟩, True.intro⟩, step102107⟩, True.intro⟩, step102108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102109 : Forces 14 118 13 [1,3,0,8,0,6,0,11,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step102110 : Forces 14 118 13 [1,3,12,8,0,6,0,11,10,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step142397 : Forces 14 118 14 [1,3,0,8,12,6,0,11,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step142398 : Forces 14 118 14 [1,3,13,8,12,6,0,11,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step176235 : Forces 14 118 16 [1,3,0,8,12,6,13,11,10,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step176236 : Forces 14 118 16 [1,3,15,8,12,6,13,11,10,0,9,5,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step176237 : Forces 14 118 16 [1,3,0,8,12,6,13,11,10,15,9,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step165939 : Forces 14 118 15 [1,3,0,8,12,6,13,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step176235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176236⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176237⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142399 : Forces 14 118 14 [1,3,0,8,12,6,13,11,10,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step165939
  decide +kernel

theorem step176238 : Forces 14 118 16 [1,3,0,8,12,6,0,11,10,13,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step176239 : Forces 14 118 16 [1,3,15,8,12,6,0,11,10,13,9,5,2] [] Required := by
  refine collision 0 4 9 12 27 ?_
  decide +kernel

theorem step176240 : Forces 14 118 16 [1,3,0,8,12,6,15,11,10,13,9,5,2] [] Required := by
  refine collision 5 8 8 11 32 ?_
  decide +kernel

theorem step165940 : Forces 14 118 15 [1,3,0,8,12,6,0,11,10,13,9,5,2] [] Required := by
  refine splitGap ?_ step176238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176239⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176240⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142400 : Forces 14 118 14 [1,3,0,8,12,6,0,11,10,13,9,5,2] [] Required := by
  refine advance 10 12 ?_ step165940
  decide +kernel

theorem step102111 : Forces 14 118 13 [1,3,0,8,12,6,0,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step142397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142398⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142399⟩, True.intro⟩, True.intro⟩, step142400⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step142401 : Forces 14 118 14 [1,3,0,8,0,6,12,11,10,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step142402 : Forces 14 118 14 [1,3,13,8,0,6,12,11,10,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step142403 : Forces 14 118 14 [1,3,0,8,13,6,12,11,10,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step142404 : Forces 14 118 14 [1,3,0,8,0,6,12,11,10,13,9,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step102112 : Forces 14 118 13 [1,3,0,8,0,6,12,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step142401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step142402⟩, True.intro⟩, step142403⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step142404⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102113 : Forces 14 118 13 [1,3,0,8,0,6,0,11,10,12,9,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step59452 : Forces 14 118 12 [1,3,0,8,0,6,0,11,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step102109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102110⟩, True.intro⟩, step102111⟩, True.intro⟩, step102112⟩, True.intro⟩, True.intro⟩, step102113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59453 : Forces 14 118 12 [1,3,0,8,0,6,0,0,10,11,9,5,2] [] Required := by
  refine priced 6 [(1,p 0x55320e61e314824418820c2)] ?_
  decide +kernel

theorem step32013 : Forces 14 118 11 [1,3,0,8,0,6,0,0,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step59448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59449⟩, True.intro⟩, step59450⟩, True.intro⟩, step59451⟩, step59452⟩, True.intro⟩, step59453⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32014 : Forces 14 118 11 [1,3,0,8,0,6,0,0,0,10,9,5,2] [] Required := by
  refine priced 10003 [(556,p 0x1b55320e61e394824418820c2),(1111,p 0x1755120e61e314824418820c2),(555,p 0x44739c294a)] ?_
  decide +kernel

theorem step17375 : Forces 14 118 10 [1,3,0,8,0,6,0,0,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step32008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32009⟩, True.intro⟩, step32010⟩, True.intro⟩, step32011⟩, step32012⟩, step32013⟩, step32014⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17376 : Forces 14 118 10 [1,3,0,0,8,6,0,0,0,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5d524e610728f34518828c2),(2,p 0x1b6d555320e60e728d24418820c2),(2,p 0xdaa9a688e73091c318818c2)] ?_
  decide +kernel

theorem step17377 : Forces 14 118 10 [1,3,9,0,8,6,0,0,0,0,0,5,2] [] Required := by
  refine priced 10005 [(556,p 0xdb6daa990730839478c41862083102),(2777,p 0x5d54d13c73982108),(2223,p 0x2eaa64210)] ?_
  decide +kernel

end Pure14L118
