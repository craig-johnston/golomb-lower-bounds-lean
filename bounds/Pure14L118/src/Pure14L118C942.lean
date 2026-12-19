import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step21807 : Forces 14 118 10 [1,6,0,8,0,0,0,0,0,4,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa9a2394834518828c2),(2,p 0x1b356a2aaa689e314824418820c2),(2,p 0xd5ac9a689e314a1c318818c2)] ?_
  decide +kernel

theorem step21808 : Forces 14 118 10 [1,6,9,8,0,0,0,0,0,4,0,3,2] [] Required := by
  refine priced 10002 [(357,p 0xd9ab51b5554cf1ca40c51852882942),(357,p 0xd9ab51755544f18a40a51852882942),(715,p 0x366ad45554d13462902946),(357,p 0x2689e318c)] ?_
  decide +kernel

theorem step21809 : Forces 14 118 10 [1,6,0,8,9,0,0,0,0,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab51b55544831439882c518828c2)] ?_
  decide +kernel

theorem step40772 : Forces 14 118 11 [1,6,0,8,0,9,0,0,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e622394834518828c2),(2,p 0xd9ab51555320e61e314824418820c2),(2,p 0x6ad64d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step40773 : Forces 14 118 11 [1,6,10,8,0,9,0,0,0,4,0,3,2] [] Required := by
  refine priced 10004 [(455,p 0x6cd5a8daaa92730f1ca40c51852882942),(454,p 0x1b356a2eaaa41cc3c62902946),(455,p 0x1b356a2aaa641cc3c62902946)] ?_
  decide +kernel

theorem step40774 : Forces 14 118 11 [1,6,0,8,10,9,0,0,0,4,0,3,2] [] Required := by
  refine priced 10000 [(270,p 0x6cd5a8daea92730839439c834518828c2),(541,p 0x6cd5a8daaa90730839439c834518828c2),(270,p 0x6cd5a8daa990730839439c82c418820c2),(270,p 0x2239ce)] ?_
  decide +kernel

theorem step78384 : Forces 14 118 12 [1,6,0,8,0,9,10,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step78385 : Forces 14 118 12 [1,6,11,8,0,9,10,0,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step78386 : Forces 14 118 12 [1,6,0,8,11,9,10,0,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step126437 : Forces 14 118 13 [1,6,0,8,0,9,10,11,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step126438 : Forces 14 118 13 [1,6,12,8,0,9,10,11,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step126439 : Forces 14 118 13 [1,6,0,8,12,9,10,11,0,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step126440 : Forces 14 118 13 [1,6,0,8,0,9,10,11,12,4,0,3,2] [] Required := by
  refine priced 28 [(2,p 0x6cd5a86ad22d6822394834518828c2),(1,p 0x366ad431691e31482c418820c2)] ?_
  decide +kernel

theorem step126441 : Forces 14 118 13 [1,6,0,8,0,9,10,11,0,4,12,3,2] [] Required := by
  refine collision 6 8 9 13 21 ?_
  decide +kernel

theorem step78387 : Forces 14 118 12 [1,6,0,8,0,9,10,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126438⟩, True.intro⟩, step126439⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126440⟩, True.intro⟩, step126441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78388 : Forces 14 118 12 [1,6,0,8,0,9,10,0,11,4,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0x366ad435692a520e290622394834518828c2),(138,p 0x366ad435692a520e25061e394834518828c2),(417,p 0x366ad435692a520e25061e31482c418820c2)] ?_
  decide +kernel

theorem step78389 : Forces 14 118 12 [1,6,0,8,0,9,10,0,0,4,11,3,2] [] Required := by
  refine priced 16 [(2,p 0xdaa420e21061e314824418820c2),(1,p 0x55121071a314824318818c2)] ?_
  decide +kernel

theorem step40775 : Forces 14 118 11 [1,6,0,8,0,9,10,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78385⟩, True.intro⟩, step78386⟩, True.intro⟩, True.intro⟩, step78387⟩, step78388⟩, True.intro⟩, step78389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78390 : Forces 14 118 12 [1,6,0,8,0,9,0,10,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step78391 : Forces 14 118 12 [1,6,11,8,0,9,0,10,0,4,0,3,2] [] Required := by
  refine priced 9997 [(270,p 0x366ad46cc4a0a9473111ca40c51862883142),(541,p 0xd9ab51729282a41cc3c62902946),(540,p 0xd9ab51529282641cc3c62902946)] ?_
  decide +kernel

theorem step126442 : Forces 14 118 13 [1,6,0,8,11,9,0,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step126443 : Forces 14 118 13 [1,6,12,8,11,9,0,10,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step157595 : Forces 14 118 14 [1,6,0,8,11,9,12,10,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step157596 : Forces 14 118 14 [1,6,13,8,11,9,12,10,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step157597 : Forces 14 118 14 [1,6,0,8,11,9,12,10,13,4,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad034518828c2)] ?_
  decide +kernel

theorem step157598 : Forces 14 118 14 [1,6,0,8,11,9,12,10,0,4,13,3,2] [] Required := by
  refine collision 6 8 9 13 22 ?_
  decide +kernel

theorem step126444 : Forces 14 118 13 [1,6,0,8,11,9,12,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157596⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157597⟩, True.intro⟩, step157598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126445 : Forces 14 118 13 [1,6,0,8,11,9,0,10,12,4,0,3,2] [] Required := by
  refine priced 12 [(1,p 0x1b356a1ab48d5a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step126446 : Forces 14 118 13 [1,6,0,8,11,9,0,10,0,4,12,3,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step78392 : Forces 14 118 12 [1,6,0,8,11,9,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126443⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126444⟩, True.intro⟩, step126445⟩, True.intro⟩, step126446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126447 : Forces 14 118 13 [1,6,0,8,0,9,11,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step126448 : Forces 14 118 13 [1,6,12,8,0,9,11,10,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step126449 : Forces 14 118 13 [1,6,0,8,12,9,11,10,0,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step126450 : Forces 14 118 13 [1,6,0,8,0,9,11,10,12,4,0,3,2] [] Required := by
  refine priced 28 [(2,p 0x6cd5a86ad22d6822394834518828c2),(1,p 0x366ad431691e31482c418820c2)] ?_
  decide +kernel

theorem step126451 : Forces 14 118 13 [1,6,0,8,0,9,11,10,0,4,12,3,2] [] Required := by
  refine collision 6 8 9 13 21 ?_
  decide +kernel

theorem step78393 : Forces 14 118 12 [1,6,0,8,0,9,11,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126448⟩, True.intro⟩, step126449⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126450⟩, True.intro⟩, step126451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78394 : Forces 14 118 12 [1,6,0,8,0,9,0,10,11,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab41528e622394834518828c2),(454,p 0x366ad4356916b41524e622394834518828c2),(455,p 0x739c18c6)] ?_
  decide +kernel

theorem step78395 : Forces 14 118 12 [1,6,0,8,0,9,0,10,0,4,11,3,2] [] Required := by
  refine priced 10000 [(645,p 0xd94941320e61e314824418820c2),(323,p 0xa94941320e61e314824418820c2),(645,p 0xa94941120e61e314824418820c2),(322,p 0x29292239cc34529018c6)] ?_
  decide +kernel

theorem step40776 : Forces 14 118 11 [1,6,0,8,0,9,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78391⟩, True.intro⟩, step78392⟩, True.intro⟩, step78393⟩, True.intro⟩, step78394⟩, True.intro⟩, step78395⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40777 : Forces 14 118 11 [1,6,0,8,0,9,0,0,10,4,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25d528e61e394834518828c2)] ?_
  decide +kernel

theorem step40778 : Forces 14 118 11 [1,6,0,8,0,9,0,0,0,4,10,3,2] [] Required := by
  refine priced 10001 [(1053,p 0x1b55120e61e314824418820c2),(789,p 0x154511ce61a314824318818c2),(526,p 0x2a8a239cc34529018c6)] ?_
  decide +kernel

theorem step21810 : Forces 14 118 10 [1,6,0,8,0,9,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step40772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40773⟩, True.intro⟩, step40774⟩, True.intro⟩, step40775⟩, step40776⟩, step40777⟩, True.intro⟩, step40778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40779 : Forces 14 118 11 [1,6,0,8,0,0,9,0,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c9a2394834518828c2),(2,p 0xd9ab51554941c89e314824418820c2),(2,p 0x6ad64d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step40780 : Forces 14 118 11 [1,6,10,8,0,0,9,0,0,4,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x6cd5a8caa520e4cf1ca40a51852882942),(1,p 0x1b356a2aa9283913c62902946),(1,p 0x1b356a2aa9283913c52902946),(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step40781 : Forces 14 118 11 [1,6,0,8,10,0,9,0,0,4,0,3,2] [] Required := by
  refine priced 34 [(1,p 0x6cd5a8daa520e4c831441882c518828c2),(2,p 0x6cd5a8daa520e44831439882c518828c2),(1,p 0x6cd5a8baa4a0e44831439882c418820c2)] ?_
  decide +kernel

theorem step78396 : Forces 14 118 12 [1,6,0,8,0,10,9,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step78397 : Forces 14 118 12 [1,6,11,8,0,10,9,0,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step78398 : Forces 14 118 12 [1,6,0,8,11,10,9,0,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step126452 : Forces 14 118 13 [1,6,0,8,0,10,9,11,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step126453 : Forces 14 118 13 [1,6,12,8,0,10,9,11,0,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step126454 : Forces 14 118 13 [1,6,0,8,12,10,9,11,0,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step126455 : Forces 14 118 13 [1,6,0,8,0,10,9,11,12,4,0,3,2] [] Required := by
  refine priced 28 [(2,p 0x6cd5a86ad22d6822394834518828c2),(1,p 0x366ad431691e31482c418820c2)] ?_
  decide +kernel

theorem step126456 : Forces 14 118 13 [1,6,0,8,0,10,9,11,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step78399 : Forces 14 118 12 [1,6,0,8,0,10,9,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126453⟩, True.intro⟩, step126454⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126455⟩, True.intro⟩, step126456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78400 : Forces 14 118 12 [1,6,0,8,0,10,9,0,11,4,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0x366ad435692a520e290622394834518828c2),(138,p 0x366ad435692a520e25061e394834518828c2),(417,p 0x366ad435692a520e25061e31482c418820c2)] ?_
  decide +kernel

theorem step78401 : Forces 14 118 12 [1,6,0,8,0,10,9,0,0,4,11,3,2] [] Required := by
  refine priced 16 [(2,p 0xdaa420e21061e314824418820c2),(1,p 0x55121071a314824318818c2)] ?_
  decide +kernel

theorem step40782 : Forces 14 118 11 [1,6,0,8,0,10,9,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78397⟩, True.intro⟩, step78398⟩, True.intro⟩, True.intro⟩, step78399⟩, step78400⟩, True.intro⟩, step78401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78402 : Forces 14 118 12 [1,6,0,8,0,0,9,10,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step78403 : Forces 14 118 12 [1,6,11,8,0,0,9,10,0,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step78404 : Forces 14 118 12 [1,6,0,8,11,0,9,10,0,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step126457 : Forces 14 118 13 [1,6,0,8,0,11,9,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step126458 : Forces 14 118 13 [1,6,12,8,0,11,9,10,0,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step126459 : Forces 14 118 13 [1,6,0,8,12,11,9,10,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step126460 : Forces 14 118 13 [1,6,0,8,0,11,9,10,12,4,0,3,2] [] Required := by
  refine priced 28 [(2,p 0x6cd5a86ad22d6822394834518828c2),(1,p 0x366ad431691e31482c418820c2)] ?_
  decide +kernel

theorem step126461 : Forces 14 118 13 [1,6,0,8,0,11,9,10,0,4,12,3,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step78405 : Forces 14 118 12 [1,6,0,8,0,11,9,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126458⟩, True.intro⟩, step126459⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126460⟩, True.intro⟩, step126461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78406 : Forces 14 118 12 [1,6,0,8,0,0,9,10,11,4,0,3,2] [] Required := by
  refine priced 10003 [(769,p 0x1b356a1ab48b5a09a2394834518828c2),(257,p 0xd9ab50d5a499e31482c418820c2),(512,p 0x631818c6)] ?_
  decide +kernel

theorem step78407 : Forces 14 118 12 [1,6,0,8,0,0,9,10,0,4,11,3,2] [] Required := by
  refine priced 10003 [(417,p 0xd94940a49c89e314824418820c2),(1250,p 0xa94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step40783 : Forces 14 118 11 [1,6,0,8,0,0,9,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78403⟩, True.intro⟩, step78404⟩, step78405⟩, True.intro⟩, True.intro⟩, step78406⟩, True.intro⟩, step78407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40784 : Forces 14 118 11 [1,6,0,8,0,0,9,0,10,4,0,3,2] [] Required := by
  refine priced 34 [(1,p 0x6cd5a86ad254a41caa239482c518828c2),(2,p 0x6cd5a86ad254a41c99e39482c518828c2),(1,p 0x6cd5a85ad254a41c99e31482c418820c2)] ?_
  decide +kernel

theorem step40785 : Forces 14 118 11 [1,6,0,8,0,0,9,0,0,4,10,3,2] [] Required := by
  refine priced 10001 [(278,p 0x1b54a41c8a239482c518828c2),(555,p 0x1b54a41c8a239482c418820c2),(556,p 0x154c941c89e294824418820c2),(278,p 0x26890838f2c529018c6)] ?_
  decide +kernel

theorem step21811 : Forces 14 118 10 [1,6,0,8,0,0,9,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step40779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40780⟩, True.intro⟩, step40781⟩, step40782⟩, True.intro⟩, step40783⟩, step40784⟩, True.intro⟩, step40785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40786 : Forces 14 118 11 [1,6,0,8,0,0,0,9,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a2394834518828c2),(2,p 0xd9ab51529282689e314824418820c2),(2,p 0x6ad64c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step40787 : Forces 14 118 11 [1,6,10,8,0,0,0,9,0,4,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94941544f18a40a51852882942),(834,p 0x1b356a2a52504d13452902946),(833,p 0x94a4318c)] ?_
  decide +kernel

theorem step40788 : Forces 14 118 11 [1,6,0,8,10,0,0,9,0,4,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a8d969415448314398834518828c2),(527,p 0x6cd5a8d94941544831439882c518828c2),(526,p 0x1e318c)] ?_
  decide +kernel

theorem step78408 : Forces 14 118 12 [1,6,0,8,0,10,0,9,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step78409 : Forces 14 118 12 [1,6,11,8,0,10,0,9,0,4,0,3,2] [] Required := by
  refine priced 9997 [(270,p 0x366ad46cc4a0a9473111ca40c51862883142),(541,p 0xd9ab51729282a41cc3c62902946),(540,p 0xd9ab51529282641cc3c62902946)] ?_
  decide +kernel

theorem step126462 : Forces 14 118 13 [1,6,0,8,11,10,0,9,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step126463 : Forces 14 118 13 [1,6,12,8,11,10,0,9,0,4,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step126464 : Forces 14 118 13 [1,6,0,8,11,10,12,9,0,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step126465 : Forces 14 118 13 [1,6,0,8,11,10,0,9,12,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step126466 : Forces 14 118 13 [1,6,0,8,11,10,0,9,0,4,12,3,2] [] Required := by
  refine collision 4 6 9 13 21 ?_
  decide +kernel

theorem step78410 : Forces 14 118 12 [1,6,0,8,11,10,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126463⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126464⟩, True.intro⟩, step126465⟩, True.intro⟩, step126466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126467 : Forces 14 118 13 [1,6,0,8,0,10,11,9,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step126468 : Forces 14 118 13 [1,6,12,8,0,10,11,9,0,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step126469 : Forces 14 118 13 [1,6,0,8,12,10,11,9,0,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step126470 : Forces 14 118 13 [1,6,0,8,0,10,11,9,12,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step126471 : Forces 14 118 13 [1,6,0,8,0,10,11,9,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 13 21 ?_
  decide +kernel

theorem step78411 : Forces 14 118 12 [1,6,0,8,0,10,11,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126468⟩, True.intro⟩, step126469⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126470⟩, True.intro⟩, step126471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78412 : Forces 14 118 12 [1,6,0,8,0,10,0,9,11,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x366ad435691ab41528e622394834518828c2),(454,p 0x366ad4356916b41524e622394834518828c2),(455,p 0x739c18c6)] ?_
  decide +kernel

theorem step78413 : Forces 14 118 12 [1,6,0,8,0,10,0,9,0,4,11,3,2] [] Required := by
  refine priced 10000 [(645,p 0xd94941320e61e314824418820c2),(323,p 0xa94941320e61e314824418820c2),(645,p 0xa94941120e61e314824418820c2),(322,p 0x29292239cc34529018c6)] ?_
  decide +kernel

theorem step40789 : Forces 14 118 11 [1,6,0,8,0,10,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78409⟩, True.intro⟩, step78410⟩, True.intro⟩, step78411⟩, True.intro⟩, step78412⟩, True.intro⟩, step78413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78414 : Forces 14 118 12 [1,6,0,8,0,0,10,9,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step78415 : Forces 14 118 12 [1,6,11,8,0,0,10,9,0,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step78416 : Forces 14 118 12 [1,6,0,8,11,0,10,9,0,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step126472 : Forces 14 118 13 [1,6,0,8,0,11,10,9,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step126473 : Forces 14 118 13 [1,6,12,8,0,11,10,9,0,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step157599 : Forces 14 118 14 [1,6,0,8,12,11,10,9,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step157600 : Forces 14 118 14 [1,6,13,8,12,11,10,9,0,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step157601 : Forces 14 118 14 [1,6,0,8,12,11,10,9,13,4,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a45ad02c518828c2),(370,p 0x6cd5a85ad22c518828c2)] ?_
  decide +kernel

theorem step157602 : Forces 14 118 14 [1,6,0,8,12,11,10,9,0,4,13,3,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step126474 : Forces 14 118 13 [1,6,0,8,12,11,10,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157600⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157601⟩, True.intro⟩, step157602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126475 : Forces 14 118 13 [1,6,0,8,0,11,10,9,12,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step126476 : Forces 14 118 13 [1,6,0,8,0,11,10,9,0,4,12,3,2] [] Required := by
  refine collision 5 7 9 13 21 ?_
  decide +kernel

theorem step78417 : Forces 14 118 12 [1,6,0,8,0,11,10,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126473⟩, True.intro⟩, step126474⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126475⟩, True.intro⟩, step126476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78418 : Forces 14 118 12 [1,6,0,8,0,0,10,9,11,4,0,3,2] [] Required := by
  refine priced 10003 [(769,p 0x1b356a1ab48b5a09a2394834518828c2),(257,p 0xd9ab50d5a499e31482c418820c2),(512,p 0x631818c6)] ?_
  decide +kernel

theorem step78419 : Forces 14 118 12 [1,6,0,8,0,0,10,9,0,4,11,3,2] [] Required := by
  refine priced 10003 [(417,p 0xd94940a49c89e314824418820c2),(1250,p 0xa94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step40790 : Forces 14 118 11 [1,6,0,8,0,0,10,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78415⟩, True.intro⟩, step78416⟩, step78417⟩, True.intro⟩, True.intro⟩, step78418⟩, True.intro⟩, step78419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40791 : Forces 14 118 11 [1,6,0,8,0,0,0,9,10,4,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6cd5a86ad22d682a9a2394834518828c2),(167,p 0x6cd5a86ad22d682a99a31482c418820c2),(500,p 0x3c631818c6)] ?_
  decide +kernel

theorem step40792 : Forces 14 118 11 [1,6,0,8,0,0,0,9,0,4,10,3,2] [] Required := by
  refine priced 10000 [(196,p 0x1b35282e9a241482c518828c2),(980,p 0x1529282689e314824418820c2),(589,p 0x1529282279a294824318818c2),(392,p 0x1a294a)] ?_
  decide +kernel

theorem step21812 : Forces 14 118 10 [1,6,0,8,0,0,0,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step40786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40787⟩, True.intro⟩, step40788⟩, step40789⟩, step40790⟩, True.intro⟩, step40791⟩, True.intro⟩, step40792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21813 : Forces 14 118 10 [1,6,0,8,0,0,0,0,9,4,0,3,2] [] Required := by
  refine priced 10002 [(263,p 0xd9ab50d5a4daaaa2394834518828c2),(658,p 0xd9ab50d5a4aaa99e394834518828c2),(132,p 0xd9ab50b5a4aa689a314824418820c2),(526,p 0x89e318c)] ?_
  decide +kernel

theorem step21814 : Forces 14 118 10 [1,6,0,8,0,0,0,0,0,4,9,3,2] [] Required := by
  refine priced 10003 [(952,p 0x36aa689e39482c418820c2),(477,p 0x2eaa289e31482c418820c2),(476,p 0x2279a294a)] ?_
  decide +kernel

theorem step11740 : Forces 14 118 9 [1,6,0,8,0,0,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step21807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21808⟩, True.intro⟩, step21809⟩, step21810⟩, step21811⟩, step21812⟩, step21813⟩, True.intro⟩, step21814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21815 : Forces 14 118 10 [1,6,0,0,8,0,0,0,0,4,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa990628f34518828c2),(2,p 0x1b356a2aaa688e628d24418820c2),(2,p 0x356b269a278c62891c318818c2)] ?_
  decide +kernel

theorem step40793 : Forces 14 118 11 [1,6,9,0,8,0,0,0,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d54c831478c41852082902),(2,p 0xd9ab51555344731468841842082102),(2,p 0x1ab5934d13c63142108)] ?_
  decide +kernel

theorem step40794 : Forces 14 118 11 [1,6,9,10,8,0,0,0,0,4,0,3,2] [] Required := by
  refine priced 10002 [(9,p 0x6cd5a8db6baa518a1cc40c61863083182),(32,p 0x6cd5a8db2baa518a1cc40c61863083182),(21,p 0x366ad46d95d528c50e620630c3184),(9,p 0x366ad46d955520c50e620630c3184),(22,p 0x366ad46d755520c50e620630c3184),(9,p 0x366ad46d755320c50e620630c3184),(459,p 0x1b356a36baa99062873103186),(22,p 0x1b356a36aaa99062873103186),(9,p 0x1b356a36aaa99062863103186),(70,p 0xd9ab5175554483143188),(168,p 0xd9ab5155534473143188),(69,p 0x6cd5a8aaa9a2398a),(343,p 0x6cd5a8aaa8a2398a),(57,p 0xaa279e318a)] ?_
  decide +kernel

theorem step78420 : Forces 14 118 12 [1,6,9,0,8,10,0,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step78421 : Forces 14 118 12 [1,6,9,11,8,10,0,0,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step126477 : Forces 14 118 13 [1,6,9,0,8,10,11,0,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step126478 : Forces 14 118 13 [1,6,9,12,8,10,11,0,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step157603 : Forces 14 118 14 [1,6,9,0,8,10,11,12,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157604 : Forces 14 118 14 [1,6,9,13,8,10,11,12,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step157605 : Forces 14 118 14 [1,6,9,0,8,10,11,12,13,4,0,3,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step157606 : Forces 14 118 14 [1,6,9,0,8,10,11,12,0,4,13,3,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step126479 : Forces 14 118 13 [1,6,9,0,8,10,11,12,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157604⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157605⟩, True.intro⟩, step157606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126480 : Forces 14 118 13 [1,6,9,0,8,10,11,0,12,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step126481 : Forces 14 118 13 [1,6,9,0,8,10,11,0,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step78422 : Forces 14 118 12 [1,6,9,0,8,10,11,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126478⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126479⟩, step126480⟩, True.intro⟩, step126481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126482 : Forces 14 118 13 [1,6,9,0,8,10,0,11,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step126483 : Forces 14 118 13 [1,6,9,12,8,10,0,11,0,4,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step157607 : Forces 14 118 14 [1,6,9,0,8,10,12,11,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157608 : Forces 14 118 14 [1,6,9,13,8,10,12,11,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step172304 : Forces 14 118 15 [1,6,9,0,8,10,12,11,13,4,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step172305 : Forces 14 118 15 [1,6,9,14,8,10,12,11,13,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step172306 : Forces 14 118 15 [1,6,9,0,8,10,12,11,13,4,14,3,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step157609 : Forces 14 118 14 [1,6,9,0,8,10,12,11,13,4,0,3,2] [] Required := by
  refine splitGap ?_ step172304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157610 : Forces 14 118 14 [1,6,9,0,8,10,12,11,0,4,13,3,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step126484 : Forces 14 118 13 [1,6,9,0,8,10,12,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157608⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157609⟩, True.intro⟩, step157610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126485 : Forces 14 118 13 [1,6,9,0,8,10,0,11,12,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step126486 : Forces 14 118 13 [1,6,9,0,8,10,0,11,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step78423 : Forces 14 118 12 [1,6,9,0,8,10,0,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126483⟩, True.intro⟩, True.intro⟩, step126484⟩, True.intro⟩, step126485⟩, True.intro⟩, step126486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78424 : Forces 14 118 12 [1,6,9,0,8,10,0,0,11,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step78425 : Forces 14 118 12 [1,6,9,0,8,10,0,0,0,4,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step40795 : Forces 14 118 11 [1,6,9,0,8,10,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78421⟩, True.intro⟩, True.intro⟩, step78422⟩, step78423⟩, step78424⟩, True.intro⟩, step78425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78426 : Forces 14 118 12 [1,6,9,0,8,0,10,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step78427 : Forces 14 118 12 [1,6,9,11,8,0,10,0,0,4,0,3,2] [] Required := by
  refine priced 10002 [(9,p 0x366ad46db2d072a518a1cc40c61863083182),(32,p 0x366ad46d92d072a518a1cc40c61863083182),(21,p 0x1b356a36c96839528c50e620630c3184),(9,p 0x1b356a36c94839520c50e620630c3184),(22,p 0x1b356a36b94839520c50e620630c3184),(9,p 0x1b356a36b94839320c50e620630c3184),(459,p 0xd9ab51b5ca41c99062873103186),(22,p 0xd9ab51b54a41c99062873103186),(9,p 0xd9ab51b54a41c99062863103186),(70,p 0x6cd5a8baa520e4483143188),(168,p 0x6cd5a8aaa4a0e4473143188),(69,p 0x366ad4555250722398a),(343,p 0x366ad4555210722398a),(57,p 0x1521081e318a)] ?_
  decide +kernel

theorem step126487 : Forces 14 118 13 [1,6,9,0,8,11,10,0,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step126488 : Forces 14 118 13 [1,6,9,12,8,11,10,0,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step157611 : Forces 14 118 14 [1,6,9,0,8,11,10,12,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157612 : Forces 14 118 14 [1,6,9,13,8,11,10,12,0,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step157613 : Forces 14 118 14 [1,6,9,0,8,11,10,12,13,4,0,3,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step157614 : Forces 14 118 14 [1,6,9,0,8,11,10,12,0,4,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step126489 : Forces 14 118 13 [1,6,9,0,8,11,10,12,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157612⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157613⟩, True.intro⟩, step157614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126490 : Forces 14 118 13 [1,6,9,0,8,11,10,0,12,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step126491 : Forces 14 118 13 [1,6,9,0,8,11,10,0,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step78428 : Forces 14 118 12 [1,6,9,0,8,11,10,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126488⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126489⟩, step126490⟩, True.intro⟩, step126491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126492 : Forces 14 118 13 [1,6,9,0,8,0,10,11,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step126493 : Forces 14 118 13 [1,6,9,12,8,0,10,11,0,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step157615 : Forces 14 118 14 [1,6,9,0,8,12,10,11,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157616 : Forces 14 118 14 [1,6,9,13,8,12,10,11,0,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step172307 : Forces 14 118 15 [1,6,9,0,8,12,10,11,13,4,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step172308 : Forces 14 118 15 [1,6,9,14,8,12,10,11,13,4,0,3,2] [] Required := by
  refine collision 0 5 6 10 38 ?_
  decide +kernel

theorem step172309 : Forces 14 118 15 [1,6,9,0,8,12,10,11,13,4,14,3,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step157617 : Forces 14 118 14 [1,6,9,0,8,12,10,11,13,4,0,3,2] [] Required := by
  refine splitGap ?_ step172307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172308⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157618 : Forces 14 118 14 [1,6,9,0,8,12,10,11,0,4,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step126494 : Forces 14 118 13 [1,6,9,0,8,12,10,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157617⟩, True.intro⟩, step157618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126495 : Forces 14 118 13 [1,6,9,0,8,0,10,11,12,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step126496 : Forces 14 118 13 [1,6,9,0,8,0,10,11,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step78429 : Forces 14 118 12 [1,6,9,0,8,0,10,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126493⟩, True.intro⟩, step126494⟩, True.intro⟩, True.intro⟩, step126495⟩, True.intro⟩, step126496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78430 : Forces 14 118 12 [1,6,9,0,8,0,10,0,11,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step78431 : Forces 14 118 12 [1,6,9,0,8,0,10,0,0,4,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step40796 : Forces 14 118 11 [1,6,9,0,8,0,10,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78427⟩, True.intro⟩, step78428⟩, True.intro⟩, step78429⟩, step78430⟩, True.intro⟩, step78431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78432 : Forces 14 118 12 [1,6,9,0,8,0,0,10,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step78433 : Forces 14 118 12 [1,6,9,11,8,0,0,10,0,4,0,3,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0baa518a1cc40c61863083182),(32,p 0x366ad46cc4a0baa518a1cc40c61863083182),(21,p 0x1b356a3662505d528c50e620630c3184),(9,p 0x1b356a36625055520c50e620630c3184),(22,p 0x1b356a365a5055520c50e620630c3184),(9,p 0x1b356a365a5055320c50e620630c3184),(459,p 0xd9ab51b2d282a99062873103186),(22,p 0xd9ab51b29282a99062873103186),(9,p 0xd9ab51b29282a99062863103186),(70,p 0x6cd5a8b9494154483143188),(168,p 0x6cd5a8a9494134473143188),(69,p 0x366ad454a4a09a2398a),(343,p 0x366ad454a4a08a2398a),(57,p 0xa4a479e318a)] ?_
  decide +kernel

theorem step126497 : Forces 14 118 13 [1,6,9,0,8,11,0,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step126498 : Forces 14 118 13 [1,6,9,12,8,11,0,10,0,4,0,3,2] [] Required := by
  refine priced 10002 [(256,p 0x366ad46cd4a0a94730939441c8),(129,p 0x366ad46cd4a0a92730839439c8),(897,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step157619 : Forces 14 118 14 [1,6,9,0,8,11,12,10,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157620 : Forces 14 118 14 [1,6,9,13,8,11,12,10,0,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step157621 : Forces 14 118 14 [1,6,9,0,8,11,12,10,13,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step157622 : Forces 14 118 14 [1,6,9,0,8,11,12,10,0,4,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step126499 : Forces 14 118 13 [1,6,9,0,8,11,12,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157620⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157621⟩, True.intro⟩, step157622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126500 : Forces 14 118 13 [1,6,9,0,8,11,0,10,12,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step126501 : Forces 14 118 13 [1,6,9,0,8,11,0,10,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step78434 : Forces 14 118 12 [1,6,9,0,8,11,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126498⟩, True.intro⟩, True.intro⟩, step126499⟩, True.intro⟩, step126500⟩, True.intro⟩, step126501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126502 : Forces 14 118 13 [1,6,9,0,8,0,11,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step126503 : Forces 14 118 13 [1,6,9,12,8,0,11,10,0,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step157623 : Forces 14 118 14 [1,6,9,0,8,12,11,10,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157624 : Forces 14 118 14 [1,6,9,13,8,12,11,10,0,4,0,3,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step157625 : Forces 14 118 14 [1,6,9,0,8,12,11,10,13,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step157626 : Forces 14 118 14 [1,6,9,0,8,12,11,10,0,4,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step126504 : Forces 14 118 13 [1,6,9,0,8,12,11,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157624⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157625⟩, True.intro⟩, step157626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126505 : Forces 14 118 13 [1,6,9,0,8,0,11,10,12,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step126506 : Forces 14 118 13 [1,6,9,0,8,0,11,10,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step78435 : Forces 14 118 12 [1,6,9,0,8,0,11,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126503⟩, True.intro⟩, step126504⟩, True.intro⟩, True.intro⟩, step126505⟩, True.intro⟩, step126506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78436 : Forces 14 118 12 [1,6,9,0,8,0,0,10,11,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step78437 : Forces 14 118 12 [1,6,9,0,8,0,0,10,0,4,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step40797 : Forces 14 118 11 [1,6,9,0,8,0,0,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78433⟩, True.intro⟩, step78434⟩, step78435⟩, True.intro⟩, step78436⟩, True.intro⟩, step78437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40798 : Forces 14 118 11 [1,6,9,0,8,0,0,0,10,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad255544831468a41852082902),(1,p 0x89e318c)] ?_
  decide +kernel

theorem step40799 : Forces 14 118 11 [1,6,9,0,8,0,0,0,0,4,10,3,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step21816 : Forces 14 118 10 [1,6,9,0,8,0,0,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step40793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40794⟩, True.intro⟩, step40795⟩, step40796⟩, step40797⟩, step40798⟩, True.intro⟩, step40799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21817 : Forces 14 118 10 [1,6,0,9,8,0,0,0,0,4,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab51b55544831439882c518828c2)] ?_
  decide +kernel

end Pure14L118
