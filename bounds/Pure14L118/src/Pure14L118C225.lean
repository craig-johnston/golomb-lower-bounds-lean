import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step27991 : Forces 14 118 11 [1,3,0,0,0,5,0,8,0,6,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step51629 : Forces 14 118 12 [1,3,10,0,0,5,0,8,0,6,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step51630 : Forces 14 118 12 [1,3,10,11,0,5,0,8,0,6,0,7,2] [] Required := by
  refine priced 10000 [(357,p 0x366ad46cb4a0a9473111ca40c51862883142),(357,p 0xd9ab51529282241cc3c62902946),(1072,p 0x6cb5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step90578 : Forces 14 118 13 [1,3,10,0,11,5,0,8,0,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step90579 : Forces 14 118 13 [1,3,10,12,11,5,0,8,0,6,0,7,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step174128 : Forces 14 118 16 [1,3,10,0,11,5,12,8,0,6,0,7,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step174129 : Forces 14 118 16 [1,3,10,15,11,5,12,8,0,6,0,7,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step186450 : Forces 14 118 19 [1,3,10,0,11,5,12,8,15,6,0,7,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186451 : Forces 14 118 19 [1,3,10,18,11,5,12,8,15,6,0,7,2] [] Required := by
  refine collision 3 5 7 10 29 ?_
  decide +kernel

theorem step186452 : Forces 14 118 19 [1,3,10,0,11,5,12,8,15,6,18,7,2] [] Required := by
  refine collision 5 8 10 12 25 ?_
  decide +kernel

theorem step185025 : Forces 14 118 18 [1,3,10,0,11,5,12,8,15,6,0,7,2] [] Required := by
  refine splitGap ?_ step186450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186451⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181020 : Forces 14 118 17 [1,3,10,0,11,5,12,8,15,6,0,7,2] [] Required := by
  refine advance 5 7 ?_ step185025
  decide +kernel

theorem step174130 : Forces 14 118 16 [1,3,10,0,11,5,12,8,15,6,0,7,2] [] Required := by
  refine advance 4 6 ?_ step181020
  decide +kernel

theorem step174131 : Forces 14 118 16 [1,3,10,0,11,5,12,8,0,6,15,7,2] [] Required := by
  refine collision 4 7 9 12 28 ?_
  decide +kernel

theorem step161646 : Forces 14 118 15 [1,3,10,0,11,5,12,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step174128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174129⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174130⟩, True.intro⟩, step174131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134727 : Forces 14 118 14 [1,3,10,0,11,5,12,8,0,6,0,7,2] [] Required := by
  refine advance 0 3 ?_ step161646
  decide +kernel

theorem step90580 : Forces 14 118 13 [1,3,10,0,11,5,12,8,0,6,0,7,2] [] Required := by
  refine advance 1 3 ?_ step134727
  decide +kernel

theorem step90581 : Forces 14 118 13 [1,3,10,0,11,5,0,8,12,6,0,7,2] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step90582 : Forces 14 118 13 [1,3,10,0,11,5,0,8,0,6,12,7,2] [] Required := by
  refine priced 5000 [(769,p 0x5ca4a0890730739468841842082102),(385,p 0x2a4a504473982108)] ?_
  decide +kernel

theorem step51631 : Forces 14 118 12 [1,3,10,0,11,5,0,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step90578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step90579⟩, True.intro⟩, True.intro⟩, step90580⟩, True.intro⟩, step90581⟩, True.intro⟩, step90582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90583 : Forces 14 118 13 [1,3,10,0,0,5,11,8,0,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step90584 : Forces 14 118 13 [1,3,10,12,0,5,11,8,0,6,0,7,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2a525025271e3148),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step90585 : Forces 14 118 13 [1,3,10,0,12,5,11,8,0,6,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step90586 : Forces 14 118 13 [1,3,10,0,0,5,11,8,12,6,0,7,2] [] Required := by
  refine priced 10002 [(1429,p 0x1b356a1e68841842082102),(1428,p 0x2d6b1a2108)] ?_
  decide +kernel

theorem step90587 : Forces 14 118 13 [1,3,10,0,0,5,11,8,0,6,12,7,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step51632 : Forces 14 118 12 [1,3,10,0,0,5,11,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step90583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step90584⟩, step90585⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90586⟩, True.intro⟩, step90587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90588 : Forces 14 118 13 [1,3,10,0,0,5,0,8,11,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step90589 : Forces 14 118 13 [1,3,10,12,0,5,0,8,11,6,0,7,2] [] Required := by
  refine collision 1 4 7 10 25 ?_
  decide +kernel

theorem step90590 : Forces 14 118 13 [1,3,10,0,12,5,0,8,11,6,0,7,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step90591 : Forces 14 118 13 [1,3,10,0,0,5,12,8,11,6,0,7,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step90592 : Forces 14 118 13 [1,3,10,0,0,5,0,8,11,6,12,7,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step51633 : Forces 14 118 12 [1,3,10,0,0,5,0,8,11,6,0,7,2] [] Required := by
  refine splitGap ?_ step90588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step90589⟩, step90590⟩, True.intro⟩, step90591⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51634 : Forces 14 118 12 [1,3,10,0,0,5,0,8,0,6,11,7,2] [] Required := by
  refine priced 10001 [(588,p 0xb94941320e61e68841842082102),(588,p 0xb94941120e61a58841842082102),(589,p 0xa94941120e61a58841842082102),(588,p 0x99294111ce61a2108)] ?_
  decide +kernel

theorem step27992 : Forces 14 118 11 [1,3,10,0,0,5,0,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step51629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step51630⟩, step51631⟩, True.intro⟩, step51632⟩, True.intro⟩, step51633⟩, True.intro⟩, step51634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27993 : Forces 14 118 11 [1,3,0,10,0,5,0,8,0,6,0,7,2] [] Required := by
  refine priced 10003 [(417,p 0x6cd5a8d9a941528e622414834618830c2),(833,p 0x6cd5a8a94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step51635 : Forces 14 118 12 [1,3,0,0,10,5,0,8,0,6,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step51636 : Forces 14 118 12 [1,3,11,0,10,5,0,8,0,6,0,7,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step51637 : Forces 14 118 12 [1,3,0,11,10,5,0,8,0,6,0,7,2] [] Required := by
  refine priced 10004 [(556,p 0x366ad46cd4a0a94730839441c834618830c2),(555,p 0x1b356a2a525044839839ca24418820c2)] ?_
  decide +kernel

theorem step90593 : Forces 14 118 13 [1,3,0,0,10,5,11,8,0,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step90594 : Forces 14 118 13 [1,3,12,0,10,5,11,8,0,6,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step90595 : Forces 14 118 13 [1,3,0,12,10,5,11,8,0,6,0,7,2] [] Required := by
  refine priced 10003 [(556,p 0xd9ab51b2d2814938a4984a4a34618830c2),(555,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step90596 : Forces 14 118 13 [1,3,0,0,10,5,11,8,12,6,0,7,2] [] Required := by
  refine collision 4 7 7 10 26 ?_
  decide +kernel

theorem step90597 : Forces 14 118 13 [1,3,0,0,10,5,11,8,0,6,12,7,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step51638 : Forces 14 118 12 [1,3,0,0,10,5,11,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step90593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90594⟩, step90595⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90596⟩, True.intro⟩, step90597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51639 : Forces 14 118 12 [1,3,0,0,10,5,0,8,11,6,0,7,2] [] Required := by
  refine priced 10003 [(725,p 0x366ad435691ab41528e612728f34618830c2),(289,p 0xd96b5111ce60e728b1c318818c2),(145,p 0xb5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step51640 : Forces 14 118 12 [1,3,0,0,10,5,0,8,0,6,11,7,2] [] Required := by
  refine priced 9999 [(192,p 0xd9a941528e612728f34618830c2),(962,p 0xb94941120e60e728d24418820c2),(192,p 0xa94941120e60e728d24318818c2),(192,p 0xa94941120e60e728d1c318818c2),(193,p 0xa94941120e60e728b1c318818c2)] ?_
  decide +kernel

theorem step27994 : Forces 14 118 11 [1,3,0,0,10,5,0,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step51635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51636⟩, step51637⟩, True.intro⟩, True.intro⟩, step51638⟩, True.intro⟩, step51639⟩, True.intro⟩, step51640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51641 : Forces 14 118 12 [1,3,0,0,0,5,10,8,0,6,0,7,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step51642 : Forces 14 118 12 [1,3,11,0,0,5,10,8,0,6,0,7,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step51643 : Forces 14 118 12 [1,3,0,11,0,5,10,8,0,6,0,7,2] [] Required := by
  refine priced 9997 [(167,p 0x366ad46cd4a05a4e292626414834618830c2),(166,p 0x366ad46cc4a0524e292626414834618830c2),(1000,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step90598 : Forces 14 118 13 [1,3,0,0,11,5,10,8,0,6,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step90599 : Forces 14 118 13 [1,3,12,0,11,5,10,8,0,6,0,7,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step90600 : Forces 14 118 13 [1,3,0,12,11,5,10,8,0,6,0,7,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step90601 : Forces 14 118 13 [1,3,0,0,11,5,10,8,12,6,0,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step90602 : Forces 14 118 13 [1,3,0,0,11,5,10,8,0,6,12,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step51644 : Forces 14 118 12 [1,3,0,0,11,5,10,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step90598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90599⟩, step90600⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step90601⟩, True.intro⟩, step90602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51645 : Forces 14 118 12 [1,3,0,0,0,5,10,8,11,6,0,7,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step51646 : Forces 14 118 12 [1,3,0,0,0,5,10,8,0,6,11,7,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step27995 : Forces 14 118 11 [1,3,0,0,0,5,10,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step51641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51642⟩, step51643⟩, step51644⟩, True.intro⟩, True.intro⟩, True.intro⟩, step51645⟩, True.intro⟩, step51646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27996 : Forces 14 118 11 [1,3,0,0,0,5,0,8,10,6,0,7,2] [] Required := by
  refine priced 50 [(2,p 0x6cd5a86ad235682a51cc4cf34618830c2),(1,p 0x6cd5a86ad235682a51cc44d34618830c2),(2,p 0x366ad42d692a49cc3cd24418820c2)] ?_
  decide +kernel

theorem step27997 : Forces 14 118 11 [1,3,0,0,0,5,0,8,0,6,10,7,2] [] Required := by
  refine priced 10 [(1,p 0x1729282241cc3cd24418820c2),(1,p 0x1729282241cc3cd24318818c2)] ?_
  decide +kernel

theorem step14809 : Forces 14 118 10 [1,3,0,0,0,5,0,8,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step27991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27992⟩, step27993⟩, step27994⟩, True.intro⟩, step27995⟩, True.intro⟩, step27996⟩, True.intro⟩, step27997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7137 : Forces 14 118 9 [1,3,0,0,0,5,0,8,0,6,0,7,2] [] Required := by
  refine advance 11 13 ?_ step14809
  decide +kernel

theorem step27998 : Forces 14 118 11 [1,3,0,0,0,5,0,0,8,6,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4baa49cc44f34518828c2),(2,p 0x6cd5a8aa641cc3cd24418820c2),(2,p 0xd5ac9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step27999 : Forces 14 118 11 [1,3,10,0,0,5,0,0,8,6,0,7,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step28000 : Forces 14 118 11 [1,3,0,10,0,5,0,0,8,6,0,7,2] [] Required := by
  refine priced 10000 [(429,p 0x6cd5a86ad25d528e622394834618830c2),(142,p 0x6cd5a86ad25d528e622394834518828c2),(286,p 0x6cd5a862d255324e61e314824418820c2),(286,p 0x6cd5a85ad255320e61e314824418820c2)] ?_
  decide +kernel

theorem step28001 : Forces 14 118 11 [1,3,0,0,10,5,0,0,8,6,0,7,2] [] Required := by
  refine priced 10000 [(79,p 0x6cd5a86ad26d728e614728f34618830c2),(556,p 0x6cd5a86ad25d528e612728f34618830c2),(238,p 0x6cd5a86ad255320e60e728d24418820c2),(317,p 0x1b2d6a2678e73091c318818c2)] ?_
  decide +kernel

theorem step28002 : Forces 14 118 11 [1,3,0,0,0,5,10,0,8,6,0,7,2] [] Required := by
  refine priced 10002 [(167,p 0x6cd5a86ad25ca41c520c44f34618830c2),(500,p 0x6cd5a86ad25ca41c520c44f34518828c2),(333,p 0x6cd5a86ad254941c4a0c3cd24418820c2),(333,p 0xb5ac42103491c318818c2)] ?_
  decide +kernel

theorem step28003 : Forces 14 118 11 [1,3,0,0,0,5,0,10,8,6,0,7,2] [] Required := by
  refine priced 50 [(2,p 0x6cd5a86ad235682a51cc4cf34618830c2),(1,p 0x6cd5a86ad235682a51cc44d34618830c2),(2,p 0x366ad42d692a49cc3cd24418820c2)] ?_
  decide +kernel

theorem step28004 : Forces 14 118 11 [1,3,0,0,0,5,0,0,8,6,10,7,2] [] Required := by
  refine priced 58 [(4,p 0xbaa49cc44f34518828c2),(2,p 0xaa641cc3cd24418820c2),(2,p 0x9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step14810 : Forces 14 118 10 [1,3,0,0,0,5,0,0,8,6,0,7,2] [] Required := by
  refine splitGap ?_ step27998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27999⟩, step28000⟩, step28001⟩, True.intro⟩, step28002⟩, step28003⟩, True.intro⟩, True.intro⟩, step28004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7138 : Forces 14 118 9 [1,3,0,0,0,5,0,0,8,6,0,7,2] [] Required := by
  refine advance 11 13 ?_ step14810
  decide +kernel

theorem step7139 : Forces 14 118 9 [1,3,0,0,0,5,0,0,0,6,8,7,2] [] Required := by
  refine priced 10002 [(238,p 0x36aa241cc44d24418820c2),(238,p 0x2eaa241cc44d24418820c2),(953,p 0x2eaa241cc3cd24418820c2),(476,p 0x2eaa241cc3cd1c318818c2)] ?_
  decide +kernel

theorem step3129 : Forces 14 118 8 [1,3,0,0,0,5,0,0,0,0,6,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6cd62cdb6baa49cc44f34518828c2),(2,p 0x6cd62cdaaaa641cc3cd24418820c2),(2,p 0x6cd62caa69a239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step3130 : Forces 14 118 8 [1,3,7,0,0,5,0,0,0,0,6,0,2] [] Required := by
  refine priced 10004 [(556,p 0x366b166db5d524e62278c41862083102),(277,p 0x366b165d74d120e61a48841842082102),(556,p 0xd9ac5975534473986922106),(555,p 0x366b165d34d11ce61a2108)] ?_
  decide +kernel

theorem step7140 : Forces 14 118 9 [1,3,0,7,0,5,0,0,0,0,6,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166db5d524e622394834518828c2),(2,p 0x366b166d555320e61e314824418820c2),(2,p 0xd9ac5954d3447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step7141 : Forces 14 118 9 [1,3,8,7,0,5,0,0,0,0,6,0,2] [] Required := by
  refine priced 10002 [(517,p 0x1b358b36daea9273111ca40c51852882942),(62,p 0x1b358b36baa99073111ca40a51852882942),(27,p 0x1b358b36baa990730f18a40a51852882942),(418,p 0x366b166d755320e61e3148),(27,p 0x366b166d74d31ce61e3148),(10,p 0x366b166534d11ce61a3148),(99,p 0x366b165d34d11ce61a2948),(275,p 0xd9ac5954d3447398314a),(89,p 0x366b165534c839c314a),(10,p 0x366b1655344839c294a),(179,p 0xd9ac59344739c294a)] ?_
  decide +kernel

theorem step7142 : Forces 14 118 9 [1,3,0,7,8,5,0,0,0,0,6,0,2] [] Required := by
  refine priced 10002 [(161,p 0x1b358b36daea92730839441c834618830c2),(645,p 0x1b358b36daea92730839439c834518828c2),(162,p 0x1b358b36baa992730839439c834518828c2),(322,p 0x358c2239ce)] ?_
  decide +kernel

theorem step7143 : Forces 14 118 9 [1,3,0,7,0,5,8,0,0,0,6,0,2] [] Required := by
  refine priced 6 [(1,p 0x1b358b36ba64a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step14811 : Forces 14 118 10 [1,3,0,7,0,5,0,8,0,0,6,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b36d96941524e622394834518828c2),(2,p 0x1b358b36a94941320e61e314824418820c2),(2,p 0x6cd62caa64a50447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step14812 : Forces 14 118 10 [1,3,9,7,0,5,0,8,0,0,6,0,2] [] Required := by
  refine priced 10002 [(517,p 0xd9ac59b6cb4a0a9273111ca40c51852882942),(62,p 0xd9ac59b5ca4a099073111ca40a51852882942),(27,p 0xd9ac59b5ca4a0990730f18a40a51852882942),(418,p 0x1b358b36b94941320e61e3148),(27,p 0x1b358b36b9294131ce61e3148),(10,p 0x1b358b3299294111ce61a3148),(99,p 0x1b358b2e99294111ce61a2948),(275,p 0x6cd62caa64a50447398314a),(89,p 0x1b358b2a992940839c314a),(10,p 0x6cd62ca92948839c294a),(179,p 0x1b358b12948739c294a)] ?_
  decide +kernel

theorem step14813 : Forces 14 118 10 [1,3,0,7,9,5,0,8,0,0,6,0,2] [] Required := by
  refine priced 23 [(1,p 0xd9ac59b6cb4a0a92730939441c83c618830c2),(1,p 0xd9ac59b6cb4a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step14814 : Forces 14 118 10 [1,3,0,7,0,5,9,8,0,0,6,0,2] [] Required := by
  refine priced 9998 [(769,p 0xd9ac59b5ca4a04a4e25262239482c418820c2),(769,p 0x6cd62cdaa525025271e314824418820c2),(770,p 0xc6304a52)] ?_
  decide +kernel

theorem step28005 : Forces 14 118 11 [1,3,0,7,0,5,0,8,9,0,6,0,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ac59b354916a41524e622394834518828c2),(2,p 0xd9ac59b294914a41320e61e314824418820c2),(2,p 0x6cd62c5294447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step28006 : Forces 14 118 11 [1,3,10,7,0,5,0,8,9,0,6,0,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step28007 : Forces 14 118 11 [1,3,0,7,10,5,0,8,9,0,6,0,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step28008 : Forces 14 118 11 [1,3,0,7,0,5,10,8,9,0,6,0,2] [] Required := by
  refine priced 10002 [(833,p 0x1b358b365a92294822394824418820c2),(625,p 0x1b358b36529229481e314824418820c2),(209,p 0x366b162d4a1e314824418820c2)] ?_
  decide +kernel

theorem step28009 : Forces 14 118 11 [1,3,0,7,0,5,0,8,9,10,6,0,2] [] Required := by
  refine priced 58 [(4,p 0x366b16358a1ac49524e622394834518828c2),(2,p 0x1b358b1ac51320e61e314824418820c2),(2,p 0x366b16447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step51647 : Forces 14 118 12 [1,3,0,7,0,5,0,8,9,0,6,10,2] [11] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step51648 : Forces 14 118 12 [1,3,11,7,0,5,0,8,9,0,6,10,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step51649 : Forces 14 118 12 [1,3,0,7,11,5,0,8,9,0,6,10,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step51650 : Forces 14 118 12 [1,3,0,7,0,5,11,8,9,0,6,10,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step51651 : Forces 14 118 12 [1,3,0,7,0,5,0,8,9,11,6,10,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step28010 : Forces 14 118 11 [1,3,0,7,0,5,0,8,9,0,6,10,2] [] Required := by
  refine splitGap ?_ step51647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51648⟩, True.intro⟩, step51649⟩, True.intro⟩, step51650⟩, True.intro⟩, True.intro⟩, step51651⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14815 : Forces 14 118 10 [1,3,0,7,0,5,0,8,9,0,6,0,2] [] Required := by
  refine splitGap ?_ step28005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28006⟩, True.intro⟩, step28007⟩, True.intro⟩, step28008⟩, True.intro⟩, True.intro⟩, step28009⟩, True.intro⟩, step28010⟩, True.intro⟩
  decide +kernel

theorem step14816 : Forces 14 118 10 [1,3,0,7,0,5,0,8,0,9,6,0,2] [] Required := by
  refine priced 10003 [(323,p 0xd9ac58d628d9a941728e626414834618830c2),(322,p 0xd9ac58d628b94941320e61e31482c418820c2),(323,p 0xd9ac58d628a94941320e61e314824418820c2),(322,p 0xd9ac58d628a94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step28011 : Forces 14 118 11 [1,3,0,7,0,5,0,8,0,0,6,9,2] [10] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step28012 : Forces 14 118 11 [1,3,10,7,0,5,0,8,0,0,6,9,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step28013 : Forces 14 118 11 [1,3,0,7,10,5,0,8,0,0,6,9,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step28014 : Forces 14 118 11 [1,3,0,7,0,5,10,8,0,0,6,9,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step90603 : Forces 14 118 13 [1,3,0,7,0,5,0,8,10,0,6,9,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step90604 : Forces 14 118 13 [1,3,12,7,0,5,0,8,10,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step90605 : Forces 14 118 13 [1,3,0,7,12,5,0,8,10,0,6,9,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step90606 : Forces 14 118 13 [1,3,0,7,0,5,12,8,10,0,6,9,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step90607 : Forces 14 118 13 [1,3,0,7,0,5,0,8,10,12,6,9,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step51652 : Forces 14 118 12 [1,3,0,7,0,5,0,8,10,0,6,9,2] [] Required := by
  refine splitGap ?_ step90603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90604⟩, True.intro⟩, step90605⟩, True.intro⟩, step90606⟩, True.intro⟩, True.intro⟩, step90607⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28015 : Forces 14 118 11 [1,3,0,7,0,5,0,8,10,0,6,9,2] [] Required := by
  refine advance 11 13 ?_ step51652
  decide +kernel

theorem step28016 : Forces 14 118 11 [1,3,0,7,0,5,0,8,0,10,6,9,2] [] Required := by
  refine priced 10 [(1,p 0xb94941120e61e314824418820c2),(1,p 0xb94941120e61e314824318818c2)] ?_
  decide +kernel

theorem step14817 : Forces 14 118 10 [1,3,0,7,0,5,0,8,0,0,6,9,2] [] Required := by
  refine splitGap ?_ step28011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28012⟩, True.intro⟩, step28013⟩, True.intro⟩, step28014⟩, True.intro⟩, step28015⟩, step28016⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7144 : Forces 14 118 9 [1,3,0,7,0,5,0,8,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step14811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14812⟩, True.intro⟩, step14813⟩, True.intro⟩, step14814⟩, True.intro⟩, step14815⟩, step14816⟩, True.intro⟩, step14817⟩, True.intro⟩
  decide +kernel

theorem step14818 : Forces 14 118 10 [1,3,0,7,0,5,0,0,8,0,6,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a925d524e622394834518828c2),(2,p 0x1b358b36529255320e61e314824418820c2),(2,p 0x1b358b14a513447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step14819 : Forces 14 118 10 [1,3,9,7,0,5,0,0,8,0,6,0,2] [] Required := by
  refine priced 10002 [(517,p 0xd9ac59b35492ea9273111ca40c51852882942),(62,p 0xd9ac59b2d492a99073111ca40a51852882942),(27,p 0xd9ac59b2d492a990730f18a40a51852882942),(418,p 0x1b358b365a9255320e61e3148),(27,p 0x1b358b365a924d31ce61e3148),(10,p 0x6cd62c62944d11ce61a3148),(99,p 0x6cd62c5a944d11ce61a2948),(275,p 0x1b358b14a513447398314a),(89,p 0x6cd62c52944c839c314a),(10,p 0x6cd62c529444839c294a),(179,p 0x366b1644739c294a)] ?_
  decide +kernel

theorem step14820 : Forces 14 118 10 [1,3,0,7,9,5,0,0,8,0,6,0,2] [] Required := by
  refine priced 5002 [(435,p 0xd9ac59b35492ea92730839439c834518828c2),(217,p 0xd9ac58a5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step14821 : Forces 14 118 10 [1,3,0,7,0,5,9,0,8,0,6,0,2] [] Required := by
  refine priced 7 [(1,p 0xd9ac59b2d492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step28017 : Forces 14 118 11 [1,3,0,7,0,5,0,9,8,0,6,0,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ac59b354916a41524e622394834518828c2),(2,p 0xd9ac59b294914a41320e61e314824418820c2),(2,p 0x6cd62c5294447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step28018 : Forces 14 118 11 [1,3,10,7,0,5,0,9,8,0,6,0,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step28019 : Forces 14 118 11 [1,3,0,7,10,5,0,9,8,0,6,0,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step28020 : Forces 14 118 11 [1,3,0,7,0,5,10,9,8,0,6,0,2] [] Required := by
  refine priced 10002 [(833,p 0x1b358b365a92294822394824418820c2),(625,p 0x1b358b36529229481e314824418820c2),(209,p 0x366b162d4a1e314824418820c2)] ?_
  decide +kernel

theorem step28021 : Forces 14 118 11 [1,3,0,7,0,5,0,9,8,10,6,0,2] [] Required := by
  refine priced 58 [(4,p 0x366b16358a1ac49524e622394834518828c2),(2,p 0x1b358b1ac51320e61e314824418820c2),(2,p 0x366b16447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step51653 : Forces 14 118 12 [1,3,0,7,0,5,0,9,8,0,6,10,2] [11] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step51654 : Forces 14 118 12 [1,3,11,7,0,5,0,9,8,0,6,10,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step51655 : Forces 14 118 12 [1,3,0,7,11,5,0,9,8,0,6,10,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step51656 : Forces 14 118 12 [1,3,0,7,0,5,11,9,8,0,6,10,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step51657 : Forces 14 118 12 [1,3,0,7,0,5,0,9,8,11,6,10,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step28022 : Forces 14 118 11 [1,3,0,7,0,5,0,9,8,0,6,10,2] [] Required := by
  refine splitGap ?_ step51653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51654⟩, True.intro⟩, step51655⟩, True.intro⟩, step51656⟩, True.intro⟩, True.intro⟩, step51657⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14822 : Forces 14 118 10 [1,3,0,7,0,5,0,9,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step28017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28018⟩, True.intro⟩, step28019⟩, True.intro⟩, step28020⟩, True.intro⟩, True.intro⟩, step28021⟩, True.intro⟩, step28022⟩, True.intro⟩
  decide +kernel

theorem step14823 : Forces 14 118 10 [1,3,0,7,0,5,0,0,8,9,6,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac58d6286b125d524e622394834518828c2),(2,p 0x6cd62c6b1455320e61e314824418820c2),(2,p 0xd9ac593447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step28023 : Forces 14 118 11 [1,3,0,7,0,5,0,0,8,0,6,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step28024 : Forces 14 118 11 [1,3,10,7,0,5,0,0,8,0,6,9,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step28025 : Forces 14 118 11 [1,3,0,7,10,5,0,0,8,0,6,9,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step28026 : Forces 14 118 11 [1,3,0,7,0,5,10,0,8,0,6,9,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step90608 : Forces 14 118 13 [1,3,0,7,0,5,0,10,8,0,6,9,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step90609 : Forces 14 118 13 [1,3,12,7,0,5,0,10,8,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step90610 : Forces 14 118 13 [1,3,0,7,12,5,0,10,8,0,6,9,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step90611 : Forces 14 118 13 [1,3,0,7,0,5,12,10,8,0,6,9,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step90612 : Forces 14 118 13 [1,3,0,7,0,5,0,10,8,12,6,9,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step51658 : Forces 14 118 12 [1,3,0,7,0,5,0,10,8,0,6,9,2] [] Required := by
  refine splitGap ?_ step90608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90609⟩, True.intro⟩, step90610⟩, True.intro⟩, step90611⟩, True.intro⟩, True.intro⟩, step90612⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28027 : Forces 14 118 11 [1,3,0,7,0,5,0,10,8,0,6,9,2] [] Required := by
  refine advance 11 13 ?_ step51658
  decide +kernel

theorem step28028 : Forces 14 118 11 [1,3,0,7,0,5,0,0,8,10,6,9,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step14824 : Forces 14 118 10 [1,3,0,7,0,5,0,0,8,0,6,9,2] [] Required := by
  refine splitGap ?_ step28023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28024⟩, True.intro⟩, step28025⟩, True.intro⟩, step28026⟩, step28027⟩, True.intro⟩, step28028⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7145 : Forces 14 118 9 [1,3,0,7,0,5,0,0,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step14818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14819⟩, True.intro⟩, step14820⟩, True.intro⟩, step14821⟩, step14822⟩, True.intro⟩, step14823⟩, True.intro⟩, step14824⟩, True.intro⟩
  decide +kernel

theorem step7146 : Forces 14 118 9 [1,3,0,7,0,5,0,0,0,8,6,0,2] [] Required := by
  refine priced 10001 [(500,p 0x1b358b1ac51b5d524e622394834518828c2),(167,p 0x1b358b1ac51b5d524e622394824418820c2),(666,p 0x1b358b1ac5174d120e61e314824418820c2)] ?_
  decide +kernel

theorem step14825 : Forces 14 118 10 [1,3,0,7,0,5,0,0,0,0,6,8,2] [9] Required := by
  refine priced 58 [(4,p 0x6db5d524e622394834518828c2),(2,p 0x6d555320e61e314824418820c2),(2,p 0x154d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step14826 : Forces 14 118 10 [1,3,9,7,0,5,0,0,0,0,6,8,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step14827 : Forces 14 118 10 [1,3,0,7,9,5,0,0,0,0,6,8,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step14828 : Forces 14 118 10 [1,3,0,7,0,5,9,0,0,0,6,8,2] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step51659 : Forces 14 118 12 [1,3,0,7,0,5,0,9,0,0,6,8,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step51660 : Forces 14 118 12 [1,3,11,7,0,5,0,9,0,0,6,8,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step51661 : Forces 14 118 12 [1,3,0,7,11,5,0,9,0,0,6,8,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step51662 : Forces 14 118 12 [1,3,0,7,0,5,11,9,0,0,6,8,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step90613 : Forces 14 118 13 [1,3,0,7,0,5,0,9,11,0,6,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step90614 : Forces 14 118 13 [1,3,12,7,0,5,0,9,11,0,6,8,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step90615 : Forces 14 118 13 [1,3,0,7,12,5,0,9,11,0,6,8,2] [] Required := by
  refine priced 12 [(1,p 0xd9aa48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step134728 : Forces 14 118 14 [1,3,0,7,0,5,12,9,11,0,6,8,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step134729 : Forces 14 118 14 [1,3,13,7,0,5,12,9,11,0,6,8,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step134730 : Forces 14 118 14 [1,3,0,7,13,5,12,9,11,0,6,8,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step134731 : Forces 14 118 14 [1,3,0,7,0,5,12,9,11,13,6,8,2] [] Required := by
  refine priced 7 [(1,p 0x1e39482c418820c2)] ?_
  decide +kernel

theorem step90616 : Forces 14 118 13 [1,3,0,7,0,5,12,9,11,0,6,8,2] [] Required := by
  refine splitGap ?_ step134728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134729⟩, True.intro⟩, step134730⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134731⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90617 : Forces 14 118 13 [1,3,0,7,0,5,0,9,11,12,6,8,2] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step51663 : Forces 14 118 12 [1,3,0,7,0,5,0,9,11,0,6,8,2] [] Required := by
  refine splitGap ?_ step90613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90614⟩, True.intro⟩, step90615⟩, True.intro⟩, step90616⟩, True.intro⟩, True.intro⟩, step90617⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51664 : Forces 14 118 12 [1,3,0,7,0,5,0,9,0,11,6,8,2] [] Required := by
  refine priced 10002 [(278,p 0xd9a941528e622414834618830c2),(555,p 0xb94941320e61e394824418820c2),(556,p 0xb94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step28029 : Forces 14 118 11 [1,3,0,7,0,5,0,9,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step51659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51660⟩, True.intro⟩, step51661⟩, True.intro⟩, step51662⟩, True.intro⟩, step51663⟩, step51664⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14829 : Forces 14 118 10 [1,3,0,7,0,5,0,9,0,0,6,8,2] [] Required := by
  refine advance 11 13 ?_ step28029
  decide +kernel

theorem step51665 : Forces 14 118 12 [1,3,0,7,0,5,0,0,9,0,6,8,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step51666 : Forces 14 118 12 [1,3,11,7,0,5,0,0,9,0,6,8,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step51667 : Forces 14 118 12 [1,3,0,7,11,5,0,0,9,0,6,8,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step51668 : Forces 14 118 12 [1,3,0,7,0,5,11,0,9,0,6,8,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step90618 : Forces 14 118 13 [1,3,0,7,0,5,0,11,9,0,6,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step90619 : Forces 14 118 13 [1,3,12,7,0,5,0,11,9,0,6,8,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step90620 : Forces 14 118 13 [1,3,0,7,12,5,0,11,9,0,6,8,2] [] Required := by
  refine priced 12 [(1,p 0xd9aa48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step134732 : Forces 14 118 14 [1,3,0,7,0,5,12,11,9,0,6,8,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step134733 : Forces 14 118 14 [1,3,13,7,0,5,12,11,9,0,6,8,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step134734 : Forces 14 118 14 [1,3,0,7,13,5,12,11,9,0,6,8,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step134735 : Forces 14 118 14 [1,3,0,7,0,5,12,11,9,13,6,8,2] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step90621 : Forces 14 118 13 [1,3,0,7,0,5,12,11,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step134732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134733⟩, True.intro⟩, step134734⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134735⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step90622 : Forces 14 118 13 [1,3,0,7,0,5,0,11,9,12,6,8,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step51669 : Forces 14 118 12 [1,3,0,7,0,5,0,11,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step90618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step90619⟩, True.intro⟩, step90620⟩, True.intro⟩, step90621⟩, True.intro⟩, True.intro⟩, step90622⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51670 : Forces 14 118 12 [1,3,0,7,0,5,0,0,9,11,6,8,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step28030 : Forces 14 118 11 [1,3,0,7,0,5,0,0,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step51665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51666⟩, True.intro⟩, step51667⟩, True.intro⟩, step51668⟩, step51669⟩, True.intro⟩, step51670⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14830 : Forces 14 118 10 [1,3,0,7,0,5,0,0,9,0,6,8,2] [] Required := by
  refine advance 11 13 ?_ step28030
  decide +kernel

theorem step14831 : Forces 14 118 10 [1,3,0,7,0,5,0,0,0,9,6,8,2] [] Required := by
  refine priced 9997 [(284,p 0x1b6d524e622394834618830c2),(48,p 0x1755320e61e39482c418820c2),(853,p 0x1755320e61e394824418820c2),(47,p 0x1755120e61e394824418820c2),(95,p 0x1755120e61a314824418820c2),(47,p 0x174d120e61a314824418820c2),(285,p 0x4210)] ?_
  decide +kernel

theorem step7147 : Forces 14 118 9 [1,3,0,7,0,5,0,0,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step14825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step14826⟩, True.intro⟩, step14827⟩, True.intro⟩, step14828⟩, step14829⟩, step14830⟩, step14831⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3131 : Forces 14 118 8 [1,3,0,7,0,5,0,0,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step7140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7141⟩, True.intro⟩, step7142⟩, True.intro⟩, step7143⟩, step7144⟩, step7145⟩, step7146⟩, True.intro⟩, step7147⟩, True.intro⟩
  decide +kernel

end Pure14L118
