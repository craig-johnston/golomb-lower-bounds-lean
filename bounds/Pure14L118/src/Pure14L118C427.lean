import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31924 : Forces 14 118 11 [1,3,0,0,6,9,0,0,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step31925 : Forces 14 118 11 [1,3,10,0,6,9,0,0,0,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b59344739c2108)] ?_
  decide +kernel

theorem step59142 : Forces 14 118 12 [1,3,0,10,6,9,0,0,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c834518828c2),(2,p 0x366ad45554c839839ca24418820c2),(2,p 0x356b269a239cc1c318818c2)] ?_
  decide +kernel

theorem step59143 : Forces 14 118 12 [1,3,11,10,6,9,0,0,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step101449 : Forces 14 118 13 [1,3,0,10,6,9,11,0,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step101450 : Forces 14 118 13 [1,3,12,10,6,9,11,0,0,8,0,5,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step141835 : Forces 14 118 14 [1,3,0,10,6,9,11,12,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step141836 : Forces 14 118 14 [1,3,13,10,6,9,11,12,0,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step141837 : Forces 14 118 14 [1,3,0,10,6,9,11,12,13,8,0,5,2] [] Required := by
  refine collision 3 6 7 9 25 ?_
  decide +kernel

theorem step141838 : Forces 14 118 14 [1,3,0,10,6,9,11,12,0,8,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step101451 : Forces 14 118 13 [1,3,0,10,6,9,11,12,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step141835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141836⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141837⟩, True.intro⟩, step141838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101452 : Forces 14 118 13 [1,3,0,10,6,9,11,0,12,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step101453 : Forces 14 118 13 [1,3,0,10,6,9,11,0,0,8,12,5,2] [] Required := by
  refine collision 3 6 9 12 25 ?_
  decide +kernel

theorem step59144 : Forces 14 118 12 [1,3,0,10,6,9,11,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step101449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101450⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101451⟩, step101452⟩, True.intro⟩, step101453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101454 : Forces 14 118 13 [1,3,0,10,6,9,0,11,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step101455 : Forces 14 118 13 [1,3,12,10,6,9,0,11,0,8,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step141839 : Forces 14 118 14 [1,3,0,10,6,9,12,11,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step141840 : Forces 14 118 14 [1,3,13,10,6,9,12,11,0,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step141841 : Forces 14 118 14 [1,3,0,10,6,9,12,11,13,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step141842 : Forces 14 118 14 [1,3,0,10,6,9,12,11,0,8,13,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step101456 : Forces 14 118 13 [1,3,0,10,6,9,12,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step141839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141840⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141841⟩, True.intro⟩, step141842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101457 : Forces 14 118 13 [1,3,0,10,6,9,0,11,12,8,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step101458 : Forces 14 118 13 [1,3,0,10,6,9,0,11,0,8,12,5,2] [] Required := by
  refine collision 3 6 9 12 25 ?_
  decide +kernel

theorem step59145 : Forces 14 118 12 [1,3,0,10,6,9,0,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step101454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101455⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101456⟩, True.intro⟩, step101457⟩, True.intro⟩, step101458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59146 : Forces 14 118 12 [1,3,0,10,6,9,0,0,11,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step59147 : Forces 14 118 12 [1,3,0,10,6,9,0,0,0,8,11,5,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step31926 : Forces 14 118 11 [1,3,0,10,6,9,0,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step59142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59143⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59144⟩, step59145⟩, step59146⟩, True.intro⟩, step59147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59148 : Forces 14 118 12 [1,3,0,0,6,9,10,0,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step59149 : Forces 14 118 12 [1,3,11,0,6,9,10,0,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step101459 : Forces 14 118 13 [1,3,0,11,6,9,10,0,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step101460 : Forces 14 118 13 [1,3,12,11,6,9,10,0,0,8,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step141843 : Forces 14 118 14 [1,3,0,11,6,9,10,12,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step141844 : Forces 14 118 14 [1,3,13,11,6,9,10,12,0,8,0,5,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step141845 : Forces 14 118 14 [1,3,0,11,6,9,10,12,13,8,0,5,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step141846 : Forces 14 118 14 [1,3,0,11,6,9,10,12,0,8,13,5,2] [] Required := by
  refine collision 3 6 9 12 26 ?_
  decide +kernel

theorem step101461 : Forces 14 118 13 [1,3,0,11,6,9,10,12,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step141843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141844⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141845⟩, True.intro⟩, step141846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101462 : Forces 14 118 13 [1,3,0,11,6,9,10,0,12,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step101463 : Forces 14 118 13 [1,3,0,11,6,9,10,0,0,8,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step59150 : Forces 14 118 12 [1,3,0,11,6,9,10,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step101459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101460⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101461⟩, step101462⟩, True.intro⟩, step101463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101464 : Forces 14 118 13 [1,3,0,0,6,9,10,11,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step101465 : Forces 14 118 13 [1,3,12,0,6,9,10,11,0,8,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step141847 : Forces 14 118 14 [1,3,0,12,6,9,10,11,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step141848 : Forces 14 118 14 [1,3,13,12,6,9,10,11,0,8,0,5,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step141849 : Forces 14 118 14 [1,3,0,12,6,9,10,11,13,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step141850 : Forces 14 118 14 [1,3,0,12,6,9,10,11,0,8,13,5,2] [] Required := by
  refine collision 3 5 10 12 18 ?_
  decide +kernel

theorem step101466 : Forces 14 118 13 [1,3,0,12,6,9,10,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step141847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141848⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141849⟩, True.intro⟩, step141850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141851 : Forces 14 118 14 [1,3,0,0,6,9,10,11,12,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step165669 : Forces 14 118 15 [1,3,13,0,6,9,10,11,12,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step165670 : Forces 14 118 15 [1,3,13,14,6,9,10,11,12,8,0,5,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step165671 : Forces 14 118 15 [1,3,13,0,6,9,10,11,12,8,14,5,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step141852 : Forces 14 118 14 [1,3,13,0,6,9,10,11,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step165669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141853 : Forces 14 118 14 [1,3,0,13,6,9,10,11,12,8,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step141854 : Forces 14 118 14 [1,3,0,0,6,9,10,11,12,8,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step101467 : Forces 14 118 13 [1,3,0,0,6,9,10,11,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step141851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141852⟩, step141853⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101468 : Forces 14 118 13 [1,3,0,0,6,9,10,11,0,8,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step59151 : Forces 14 118 12 [1,3,0,0,6,9,10,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step101464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101465⟩, step101466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101467⟩, True.intro⟩, step101468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59152 : Forces 14 118 12 [1,3,0,0,6,9,10,0,11,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step59153 : Forces 14 118 12 [1,3,0,0,6,9,10,0,0,8,11,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step31927 : Forces 14 118 11 [1,3,0,0,6,9,10,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step59148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59149⟩, step59150⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59151⟩, step59152⟩, True.intro⟩, step59153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59154 : Forces 14 118 12 [1,3,0,0,6,9,0,10,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step59155 : Forces 14 118 12 [1,3,11,0,6,9,0,10,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step101469 : Forces 14 118 13 [1,3,0,11,6,9,0,10,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step101470 : Forces 14 118 13 [1,3,12,11,6,9,0,10,0,8,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step141855 : Forces 14 118 14 [1,3,0,11,6,9,12,10,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step141856 : Forces 14 118 14 [1,3,13,11,6,9,12,10,0,8,0,5,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step141857 : Forces 14 118 14 [1,3,0,11,6,9,12,10,13,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step141858 : Forces 14 118 14 [1,3,0,11,6,9,12,10,0,8,13,5,2] [] Required := by
  refine collision 3 6 9 12 26 ?_
  decide +kernel

theorem step101471 : Forces 14 118 13 [1,3,0,11,6,9,12,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step141855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141856⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141857⟩, True.intro⟩, step141858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101472 : Forces 14 118 13 [1,3,0,11,6,9,0,10,12,8,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step101473 : Forces 14 118 13 [1,3,0,11,6,9,0,10,0,8,12,5,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step59156 : Forces 14 118 12 [1,3,0,11,6,9,0,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step101469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101470⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101471⟩, True.intro⟩, step101472⟩, True.intro⟩, step101473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101474 : Forces 14 118 13 [1,3,0,0,6,9,11,10,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step101475 : Forces 14 118 13 [1,3,12,0,6,9,11,10,0,8,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step141859 : Forces 14 118 14 [1,3,0,12,6,9,11,10,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step141860 : Forces 14 118 14 [1,3,13,12,6,9,11,10,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step141861 : Forces 14 118 14 [1,3,0,12,6,9,11,10,13,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step141862 : Forces 14 118 14 [1,3,0,12,6,9,11,10,0,8,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step101476 : Forces 14 118 13 [1,3,0,12,6,9,11,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step141859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141860⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141861⟩, True.intro⟩, step141862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101477 : Forces 14 118 13 [1,3,0,0,6,9,11,10,12,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step101478 : Forces 14 118 13 [1,3,0,0,6,9,11,10,0,8,12,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step59157 : Forces 14 118 12 [1,3,0,0,6,9,11,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step101474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101475⟩, step101476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101477⟩, True.intro⟩, step101478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101479 : Forces 14 118 13 [1,3,0,0,6,9,0,10,11,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step101480 : Forces 14 118 13 [1,3,12,0,6,9,0,10,11,8,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step101481 : Forces 14 118 13 [1,3,0,12,6,9,0,10,11,8,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step101482 : Forces 14 118 13 [1,3,0,0,6,9,12,10,11,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step101483 : Forces 14 118 13 [1,3,0,0,6,9,0,10,11,8,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step59158 : Forces 14 118 12 [1,3,0,0,6,9,0,10,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step101479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101480⟩, step101481⟩, True.intro⟩, True.intro⟩, step101482⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101484 : Forces 14 118 13 [1,3,0,0,6,9,0,10,0,8,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step101485 : Forces 14 118 13 [1,3,12,0,6,9,0,10,0,8,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step101486 : Forces 14 118 13 [1,3,0,12,6,9,0,10,0,8,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step101487 : Forces 14 118 13 [1,3,0,0,6,9,12,10,0,8,11,5,2] [] Required := by
  refine priced 3 [(1,p 0xa92940b1c318818c2)] ?_
  decide +kernel

theorem step101488 : Forces 14 118 13 [1,3,0,0,6,9,0,10,12,8,11,5,2] [] Required := by
  refine priced 13 [(1,p 0x1524e610728f34518828c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step59159 : Forces 14 118 12 [1,3,0,0,6,9,0,10,0,8,11,5,2] [] Required := by
  refine splitGap ?_ step101484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101485⟩, step101486⟩, True.intro⟩, True.intro⟩, step101487⟩, True.intro⟩, step101488⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31928 : Forces 14 118 11 [1,3,0,0,6,9,0,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step59154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59155⟩, step59156⟩, True.intro⟩, True.intro⟩, step59157⟩, True.intro⟩, step59158⟩, True.intro⟩, step59159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59160 : Forces 14 118 12 [1,3,0,0,6,9,0,0,10,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step59161 : Forces 14 118 12 [1,3,11,0,6,9,0,0,10,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step59162 : Forces 14 118 12 [1,3,0,11,6,9,0,0,10,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step101489 : Forces 14 118 13 [1,3,0,0,6,9,11,0,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step101490 : Forces 14 118 13 [1,3,12,0,6,9,11,0,10,8,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step101491 : Forces 14 118 13 [1,3,0,12,6,9,11,0,10,8,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step141863 : Forces 14 118 14 [1,3,0,0,6,9,11,12,10,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step165672 : Forces 14 118 15 [1,3,13,0,6,9,11,12,10,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step165673 : Forces 14 118 15 [1,3,13,14,6,9,11,12,10,8,0,5,2] [] Required := by
  refine collision 1 4 7 10 30 ?_
  decide +kernel

theorem step165674 : Forces 14 118 15 [1,3,13,0,6,9,11,12,10,8,14,5,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step141864 : Forces 14 118 14 [1,3,13,0,6,9,11,12,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step165672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141865 : Forces 14 118 14 [1,3,0,13,6,9,11,12,10,8,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step141866 : Forces 14 118 14 [1,3,0,0,6,9,11,12,10,8,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step101492 : Forces 14 118 13 [1,3,0,0,6,9,11,12,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step141863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141864⟩, step141865⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101493 : Forces 14 118 13 [1,3,0,0,6,9,11,0,10,8,12,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step59163 : Forces 14 118 12 [1,3,0,0,6,9,11,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step101489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101490⟩, step101491⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101492⟩, True.intro⟩, True.intro⟩, step101493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101494 : Forces 14 118 13 [1,3,0,0,6,9,0,11,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step101495 : Forces 14 118 13 [1,3,12,0,6,9,0,11,10,8,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step101496 : Forces 14 118 13 [1,3,0,12,6,9,0,11,10,8,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step101497 : Forces 14 118 13 [1,3,0,0,6,9,12,11,10,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step101498 : Forces 14 118 13 [1,3,0,0,6,9,0,11,10,8,12,5,2] [] Required := by
  refine priced 13 [(1,p 0x1524e610728f34518828c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step59164 : Forces 14 118 12 [1,3,0,0,6,9,0,11,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step101494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101495⟩, step101496⟩, True.intro⟩, True.intro⟩, step101497⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59165 : Forces 14 118 12 [1,3,0,0,6,9,0,0,10,8,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step31929 : Forces 14 118 11 [1,3,0,0,6,9,0,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step59160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59161⟩, step59162⟩, True.intro⟩, True.intro⟩, step59163⟩, step59164⟩, True.intro⟩, True.intro⟩, step59165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31930 : Forces 14 118 11 [1,3,0,0,6,9,0,0,0,8,10,5,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step17355 : Forces 14 118 10 [1,3,0,0,6,9,0,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step31924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31925⟩, step31926⟩, True.intro⟩, True.intro⟩, step31927⟩, step31928⟩, step31929⟩, True.intro⟩, step31930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31931 : Forces 14 118 11 [1,3,0,0,6,0,9,0,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step59166 : Forces 14 118 12 [1,3,10,0,6,0,9,0,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step59167 : Forces 14 118 12 [1,3,10,11,6,0,9,0,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step101499 : Forces 14 118 13 [1,3,10,0,6,11,9,0,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step101500 : Forces 14 118 13 [1,3,10,12,6,11,9,0,0,8,0,5,2] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step176146 : Forces 14 118 16 [1,3,10,0,6,11,9,12,0,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step176147 : Forces 14 118 16 [1,3,10,15,6,11,9,12,0,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step182234 : Forces 14 118 17 [1,3,10,0,6,11,9,12,15,8,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182235 : Forces 14 118 17 [1,3,10,16,6,11,9,12,15,8,0,5,2] [] Required := by
  refine collision 1 5 7 10 35 ?_
  decide +kernel

theorem step182236 : Forces 14 118 17 [1,3,10,0,6,11,9,12,15,8,16,5,2] [] Required := by
  refine collision 8 10 10 13 23 ?_
  decide +kernel

theorem step176148 : Forces 14 118 16 [1,3,10,0,6,11,9,12,15,8,0,5,2] [] Required := by
  refine splitGap ?_ step182234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182235⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176149 : Forces 14 118 16 [1,3,10,0,6,11,9,12,0,8,15,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step165675 : Forces 14 118 15 [1,3,10,0,6,11,9,12,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step176146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176147⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176148⟩, True.intro⟩, step176149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141867 : Forces 14 118 14 [1,3,10,0,6,11,9,12,0,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step165675
  decide +kernel

theorem step101501 : Forces 14 118 13 [1,3,10,0,6,11,9,12,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step141867
  decide +kernel

theorem step101502 : Forces 14 118 13 [1,3,10,0,6,11,9,0,12,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step101503 : Forces 14 118 13 [1,3,10,0,6,11,9,0,0,8,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step59168 : Forces 14 118 12 [1,3,10,0,6,11,9,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step101499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101500⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101501⟩, step101502⟩, True.intro⟩, step101503⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101504 : Forces 14 118 13 [1,3,10,0,6,0,9,11,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step101505 : Forces 14 118 13 [1,3,10,12,6,0,9,11,0,8,0,5,2] [] Required := by
  refine priced 10001 [(9,p 0x1b356a366a502d272a518a1cc40c61863083182),(32,p 0x1b356a3662502d272a518a1cc40c61863083182),(21,p 0xd9ab51b312816939528c50e620630c3184),(9,p 0xd9ab51b312814939520c50e620630c3184),(22,p 0xd9ab51b2d2814939520c50e620630c3184),(9,p 0xd9ab51b2d2814939320c50e620630c3184),(459,p 0x6cd5a8d96940a49c99062873103186),(22,p 0x6cd5a8d94940a49c99062873103186),(9,p 0x6cd5a8d94940a49c99062863103186),(70,p 0x366ad45ca4a0524e4483143188),(168,p 0x366ad454a4a04a4e4473143188),(69,p 0x1b356a2a5250252722398a),(343,p 0xd9ab515292822398a),(57,p 0x29291e318a)] ?_
  decide +kernel

theorem step176150 : Forces 14 118 16 [1,3,10,0,6,12,9,11,0,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step176151 : Forces 14 118 16 [1,3,10,15,6,12,9,11,0,8,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step182237 : Forces 14 118 17 [1,3,10,0,6,12,9,11,15,8,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182238 : Forces 14 118 17 [1,3,10,16,6,12,9,11,15,8,0,5,2] [] Required := by
  refine collision 3 6 7 10 34 ?_
  decide +kernel

theorem step182239 : Forces 14 118 17 [1,3,10,0,6,12,9,11,15,8,16,5,2] [] Required := by
  refine collision 8 10 10 13 23 ?_
  decide +kernel

theorem step176152 : Forces 14 118 16 [1,3,10,0,6,12,9,11,15,8,0,5,2] [] Required := by
  refine splitGap ?_ step182237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182238⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176153 : Forces 14 118 16 [1,3,10,0,6,12,9,11,0,8,15,5,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step165676 : Forces 14 118 15 [1,3,10,0,6,12,9,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step176150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176151⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176152⟩, True.intro⟩, step176153⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141868 : Forces 14 118 14 [1,3,10,0,6,12,9,11,0,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step165676
  decide +kernel

theorem step101506 : Forces 14 118 13 [1,3,10,0,6,12,9,11,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step141868
  decide +kernel

theorem step101507 : Forces 14 118 13 [1,3,10,0,6,0,9,11,12,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step101508 : Forces 14 118 13 [1,3,10,0,6,0,9,11,0,8,12,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step59169 : Forces 14 118 12 [1,3,10,0,6,0,9,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step101504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101505⟩, True.intro⟩, step101506⟩, True.intro⟩, True.intro⟩, step101507⟩, True.intro⟩, step101508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101509 : Forces 14 118 13 [1,3,10,0,6,0,9,0,11,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step101510 : Forces 14 118 13 [1,3,10,12,6,0,9,0,11,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step176154 : Forces 14 118 16 [1,3,10,0,6,12,9,0,11,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step176155 : Forces 14 118 16 [1,3,10,15,6,12,9,0,11,8,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step182240 : Forces 14 118 17 [1,3,10,0,6,12,9,15,11,8,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182241 : Forces 14 118 17 [1,3,10,16,6,12,9,15,11,8,0,5,2] [] Required := by
  refine collision 3 6 7 10 34 ?_
  decide +kernel

theorem step182242 : Forces 14 118 17 [1,3,10,0,6,12,9,15,11,8,16,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step176156 : Forces 14 118 16 [1,3,10,0,6,12,9,15,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step182240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182243 : Forces 14 118 17 [1,3,10,0,6,12,9,0,11,8,15,5,2] [16] Required := by
  refine priced 58 [(4,p 0x17290712830841478c41852082902),(2,p 0xa92838841868841842082102),(2,p 0x4c841c2108)] ?_
  decide +kernel

theorem step182244 : Forces 14 118 17 [1,3,10,16,6,12,9,0,11,8,15,5,2] [] Required := by
  refine collision 3 5 10 13 22 ?_
  decide +kernel

theorem step182245 : Forces 14 118 17 [1,3,10,0,6,12,9,16,11,8,15,5,2] [] Required := by
  refine collision 4 7 7 9 27 ?_
  decide +kernel

theorem step176157 : Forces 14 118 16 [1,3,10,0,6,12,9,0,11,8,15,5,2] [] Required := by
  refine splitGap ?_ step182243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182244⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182245⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165677 : Forces 14 118 15 [1,3,10,0,6,12,9,0,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step176154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176155⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176156⟩, True.intro⟩, True.intro⟩, step176157⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141869 : Forces 14 118 14 [1,3,10,0,6,12,9,0,11,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step165677
  decide +kernel

theorem step101511 : Forces 14 118 13 [1,3,10,0,6,12,9,0,11,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step141869
  decide +kernel

theorem step176158 : Forces 14 118 16 [1,3,10,0,6,0,9,12,11,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step176159 : Forces 14 118 16 [1,3,10,15,6,0,9,12,11,8,0,5,2] [] Required := by
  refine collision 2 5 7 10 31 ?_
  decide +kernel

theorem step176160 : Forces 14 118 16 [1,3,10,0,6,15,9,12,11,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step176161 : Forces 14 118 16 [1,3,10,0,6,0,9,12,11,8,15,5,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step165678 : Forces 14 118 15 [1,3,10,0,6,0,9,12,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step176158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176159⟩, True.intro⟩, step176160⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141870 : Forces 14 118 14 [1,3,10,0,6,0,9,12,11,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step165678
  decide +kernel

theorem step101512 : Forces 14 118 13 [1,3,10,0,6,0,9,12,11,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step141870
  decide +kernel

theorem step101513 : Forces 14 118 13 [1,3,10,0,6,0,9,0,11,8,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step59170 : Forces 14 118 12 [1,3,10,0,6,0,9,0,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step101509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101510⟩, True.intro⟩, step101511⟩, True.intro⟩, step101512⟩, True.intro⟩, True.intro⟩, step101513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59171 : Forces 14 118 12 [1,3,10,0,6,0,9,0,0,8,11,5,2] [] Required := by
  refine priced 9999 [(294,p 0xdae520e44831468a41852082902),(882,p 0xaa6420e3c731458841842082102),(1471,p 0xaa6420e3c63142908)] ?_
  decide +kernel

theorem step31932 : Forces 14 118 11 [1,3,10,0,6,0,9,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step59166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step59167⟩, True.intro⟩, step59168⟩, True.intro⟩, step59169⟩, step59170⟩, True.intro⟩, step59171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31933 : Forces 14 118 11 [1,3,0,10,6,0,9,0,0,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8daa520e44831439882c518828c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step59172 : Forces 14 118 12 [1,3,0,0,6,10,9,0,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step101514 : Forces 14 118 13 [1,3,11,0,6,10,9,0,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step101515 : Forces 14 118 13 [1,3,11,12,6,10,9,0,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step141871 : Forces 14 118 14 [1,3,11,0,6,10,9,12,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step141872 : Forces 14 118 14 [1,3,11,13,6,10,9,12,0,8,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step141873 : Forces 14 118 14 [1,3,11,0,6,10,9,12,13,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step141874 : Forces 14 118 14 [1,3,11,0,6,10,9,12,0,8,13,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step101516 : Forces 14 118 13 [1,3,11,0,6,10,9,12,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step141871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141873⟩, True.intro⟩, step141874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141875 : Forces 14 118 14 [1,3,11,0,6,10,9,0,12,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step141876 : Forces 14 118 14 [1,3,11,13,6,10,9,0,12,8,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step141877 : Forces 14 118 14 [1,3,11,0,6,10,9,13,12,8,0,5,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step141878 : Forces 14 118 14 [1,3,11,0,6,10,9,0,12,8,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step101517 : Forces 14 118 13 [1,3,11,0,6,10,9,0,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step141875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141876⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141877⟩, True.intro⟩, True.intro⟩, step141878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101518 : Forces 14 118 13 [1,3,11,0,6,10,9,0,0,8,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step59173 : Forces 14 118 12 [1,3,11,0,6,10,9,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step101514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101515⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101516⟩, step101517⟩, True.intro⟩, step101518⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101519 : Forces 14 118 13 [1,3,0,11,6,10,9,0,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step101520 : Forces 14 118 13 [1,3,12,11,6,10,9,0,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step141879 : Forces 14 118 14 [1,3,0,11,6,10,9,12,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step141880 : Forces 14 118 14 [1,3,13,11,6,10,9,12,0,8,0,5,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step141881 : Forces 14 118 14 [1,3,0,11,6,10,9,12,13,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step141882 : Forces 14 118 14 [1,3,0,11,6,10,9,12,0,8,13,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step101521 : Forces 14 118 13 [1,3,0,11,6,10,9,12,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step141879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141880⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141881⟩, True.intro⟩, step141882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101522 : Forces 14 118 13 [1,3,0,11,6,10,9,0,12,8,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step101523 : Forces 14 118 13 [1,3,0,11,6,10,9,0,0,8,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step59174 : Forces 14 118 12 [1,3,0,11,6,10,9,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step101519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101521⟩, step101522⟩, True.intro⟩, step101523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101524 : Forces 14 118 13 [1,3,0,0,6,10,9,11,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step101525 : Forces 14 118 13 [1,3,12,0,6,10,9,11,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step141883 : Forces 14 118 14 [1,3,0,12,6,10,9,11,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step141884 : Forces 14 118 14 [1,3,13,12,6,10,9,11,0,8,0,5,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step141885 : Forces 14 118 14 [1,3,0,12,6,10,9,11,13,8,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step141886 : Forces 14 118 14 [1,3,0,12,6,10,9,11,0,8,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step101526 : Forces 14 118 13 [1,3,0,12,6,10,9,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step141883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141885⟩, True.intro⟩, step141886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101527 : Forces 14 118 13 [1,3,0,0,6,10,9,11,12,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step101528 : Forces 14 118 13 [1,3,0,0,6,10,9,11,0,8,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step59175 : Forces 14 118 12 [1,3,0,0,6,10,9,11,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step101524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101525⟩, step101526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101527⟩, True.intro⟩, step101528⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59176 : Forces 14 118 12 [1,3,0,0,6,10,9,0,11,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step59177 : Forces 14 118 12 [1,3,0,0,6,10,9,0,0,8,11,5,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step31934 : Forces 14 118 11 [1,3,0,0,6,10,9,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step59172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59173⟩, step59174⟩, True.intro⟩, True.intro⟩, True.intro⟩, step59175⟩, step59176⟩, True.intro⟩, step59177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59178 : Forces 14 118 12 [1,3,0,0,6,0,9,10,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step101529 : Forces 14 118 13 [1,3,11,0,6,0,9,10,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step101530 : Forces 14 118 13 [1,3,11,12,6,0,9,10,0,8,0,5,2] [] Required := by
  refine priced 10001 [(36,p 0x1b356a366a5035272a518a20c40e61863083182),(572,p 0x6cd5a8d96940a49c99062873103186),(15,p 0x366ad46ca4a0524e4483143188),(483,p 0x366ad454a4a04a4e4473143188),(16,p 0x1b356a2a5250252722398a),(102,p 0xd9ab51525281e398a),(89,p 0x25291a318a)] ?_
  decide +kernel

theorem step141887 : Forces 14 118 14 [1,3,11,0,6,12,9,10,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step141888 : Forces 14 118 14 [1,3,11,13,6,12,9,10,0,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step141889 : Forces 14 118 14 [1,3,11,0,6,12,9,10,13,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step141890 : Forces 14 118 14 [1,3,11,0,6,12,9,10,0,8,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step101531 : Forces 14 118 13 [1,3,11,0,6,12,9,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step141887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141888⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141889⟩, True.intro⟩, step141890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141891 : Forces 14 118 14 [1,3,11,0,6,0,9,10,12,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step141892 : Forces 14 118 14 [1,3,11,13,6,0,9,10,12,8,0,5,2] [] Required := by
  refine collision 2 5 7 10 30 ?_
  decide +kernel

theorem step141893 : Forces 14 118 14 [1,3,11,0,6,13,9,10,12,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step141894 : Forces 14 118 14 [1,3,11,0,6,0,9,10,12,8,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step101532 : Forces 14 118 13 [1,3,11,0,6,0,9,10,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step141891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141892⟩, True.intro⟩, step141893⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101533 : Forces 14 118 13 [1,3,11,0,6,0,9,10,0,8,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step59179 : Forces 14 118 12 [1,3,11,0,6,0,9,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step101529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101530⟩, True.intro⟩, step101531⟩, True.intro⟩, True.intro⟩, step101532⟩, True.intro⟩, step101533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101534 : Forces 14 118 13 [1,3,0,11,6,0,9,10,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step101535 : Forces 14 118 13 [1,3,12,11,6,0,9,10,0,8,0,5,2] [] Required := by
  refine priced 10003 [(31,p 0x6cd5a8d96940a49ca9062873103186),(550,p 0x6cd5a8d96940a49c99062873103186),(31,p 0x366ad46ca4a0524e4c83143188),(168,p 0x366ad464a4a04a4e4473143188),(321,p 0x366ad454a4a04a4e4473143188),(107,p 0xd9ab515292822398a),(31,p 0xa4a4398c),(382,p 0x318c)] ?_
  decide +kernel

theorem step141895 : Forces 14 118 14 [1,3,0,11,6,12,9,10,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step141896 : Forces 14 118 14 [1,3,13,11,6,12,9,10,0,8,0,5,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step141897 : Forces 14 118 14 [1,3,0,11,6,12,9,10,13,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step141898 : Forces 14 118 14 [1,3,0,11,6,12,9,10,0,8,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step101536 : Forces 14 118 13 [1,3,0,11,6,12,9,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step141895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141896⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141897⟩, True.intro⟩, step141898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101537 : Forces 14 118 13 [1,3,0,11,6,0,9,10,12,8,0,5,2] [] Required := by
  refine priced 10001 [(108,p 0xd9ab50d5a46ad0549314418834618830c2),(645,p 0xd9ab50d5a45ad04c831439882c518828c2),(322,p 0x6cd5a85ad244831439882c518828c2)] ?_
  decide +kernel

theorem step101538 : Forces 14 118 13 [1,3,0,11,6,0,9,10,0,8,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step59180 : Forces 14 118 12 [1,3,0,11,6,0,9,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step101534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101535⟩, True.intro⟩, True.intro⟩, step101536⟩, True.intro⟩, True.intro⟩, step101537⟩, True.intro⟩, step101538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101539 : Forces 14 118 13 [1,3,0,0,6,11,9,10,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step141899 : Forces 14 118 14 [1,3,12,0,6,11,9,10,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step141900 : Forces 14 118 14 [1,3,12,13,6,11,9,10,0,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step165679 : Forces 14 118 15 [1,3,12,0,6,11,9,10,13,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step165680 : Forces 14 118 15 [1,3,12,14,6,11,9,10,13,8,0,5,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step165681 : Forces 14 118 15 [1,3,12,0,6,11,9,10,13,8,14,5,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step141901 : Forces 14 118 14 [1,3,12,0,6,11,9,10,13,8,0,5,2] [] Required := by
  refine splitGap ?_ step165679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165680⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141902 : Forces 14 118 14 [1,3,12,0,6,11,9,10,0,8,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step101540 : Forces 14 118 13 [1,3,12,0,6,11,9,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step141899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141900⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141901⟩, True.intro⟩, step141902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141903 : Forces 14 118 14 [1,3,0,12,6,11,9,10,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step141904 : Forces 14 118 14 [1,3,13,12,6,11,9,10,0,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step141905 : Forces 14 118 14 [1,3,0,12,6,11,9,10,13,8,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step141906 : Forces 14 118 14 [1,3,0,12,6,11,9,10,0,8,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step101541 : Forces 14 118 13 [1,3,0,12,6,11,9,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step141903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141905⟩, True.intro⟩, step141906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101542 : Forces 14 118 13 [1,3,0,0,6,11,9,10,12,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step101543 : Forces 14 118 13 [1,3,0,0,6,11,9,10,0,8,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step59181 : Forces 14 118 12 [1,3,0,0,6,11,9,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step101539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101540⟩, step101541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101542⟩, True.intro⟩, step101543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59182 : Forces 14 118 12 [1,3,0,0,6,0,9,10,11,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step59183 : Forces 14 118 12 [1,3,0,0,6,0,9,10,0,8,11,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step31935 : Forces 14 118 11 [1,3,0,0,6,0,9,10,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step59178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59179⟩, step59180⟩, True.intro⟩, step59181⟩, True.intro⟩, True.intro⟩, step59182⟩, True.intro⟩, step59183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59184 : Forces 14 118 12 [1,3,0,0,6,0,9,0,10,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step101544 : Forces 14 118 13 [1,3,11,0,6,0,9,0,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step101545 : Forces 14 118 13 [1,3,11,12,6,0,9,0,10,8,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step101546 : Forces 14 118 13 [1,3,11,0,6,12,9,0,10,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step141907 : Forces 14 118 14 [1,3,11,0,6,0,9,12,10,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step141908 : Forces 14 118 14 [1,3,11,13,6,0,9,12,10,8,0,5,2] [] Required := by
  refine collision 2 5 7 10 30 ?_
  decide +kernel

theorem step141909 : Forces 14 118 14 [1,3,11,0,6,13,9,12,10,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step141910 : Forces 14 118 14 [1,3,11,0,6,0,9,12,10,8,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step101547 : Forces 14 118 13 [1,3,11,0,6,0,9,12,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step141907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141908⟩, True.intro⟩, step141909⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101548 : Forces 14 118 13 [1,3,11,0,6,0,9,0,10,8,12,5,2] [] Required := by
  refine priced 9999 [(952,p 0x2a4a0e44731468a41852082902),(1429,p 0x26420e3c63142108)] ?_
  decide +kernel

theorem step59185 : Forces 14 118 12 [1,3,11,0,6,0,9,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step101544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step101545⟩, True.intro⟩, step101546⟩, True.intro⟩, step101547⟩, True.intro⟩, True.intro⟩, step101548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59186 : Forces 14 118 12 [1,3,0,11,6,0,9,0,10,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step101549 : Forces 14 118 13 [1,3,0,0,6,11,9,0,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step141911 : Forces 14 118 14 [1,3,12,0,6,11,9,0,10,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step141912 : Forces 14 118 14 [1,3,12,13,6,11,9,0,10,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step165682 : Forces 14 118 15 [1,3,12,0,6,11,9,13,10,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step165683 : Forces 14 118 15 [1,3,12,14,6,11,9,13,10,8,0,5,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step165684 : Forces 14 118 15 [1,3,12,0,6,11,9,13,10,8,14,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step141913 : Forces 14 118 14 [1,3,12,0,6,11,9,13,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step165682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165683⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141914 : Forces 14 118 14 [1,3,12,0,6,11,9,0,10,8,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step101550 : Forces 14 118 13 [1,3,12,0,6,11,9,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step141911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141912⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141913⟩, True.intro⟩, True.intro⟩, step141914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101551 : Forces 14 118 13 [1,3,0,12,6,11,9,0,10,8,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step141915 : Forces 14 118 14 [1,3,0,0,6,11,9,12,10,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step141916 : Forces 14 118 14 [1,3,13,0,6,11,9,12,10,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step141917 : Forces 14 118 14 [1,3,0,13,6,11,9,12,10,8,0,5,2] [] Required := by
  refine collision 3 6 7 10 30 ?_
  decide +kernel

theorem step141918 : Forces 14 118 14 [1,3,0,0,6,11,9,12,10,8,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step101552 : Forces 14 118 13 [1,3,0,0,6,11,9,12,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step141915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141916⟩, step141917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101553 : Forces 14 118 13 [1,3,0,0,6,11,9,0,10,8,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step59187 : Forces 14 118 12 [1,3,0,0,6,11,9,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step101549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101550⟩, step101551⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101552⟩, True.intro⟩, True.intro⟩, step101553⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101554 : Forces 14 118 13 [1,3,0,0,6,0,9,11,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step141919 : Forces 14 118 14 [1,3,12,0,6,0,9,11,10,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step141920 : Forces 14 118 14 [1,3,12,13,6,0,9,11,10,8,0,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step165685 : Forces 14 118 15 [1,3,12,0,6,13,9,11,10,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step165686 : Forces 14 118 15 [1,3,12,14,6,13,9,11,10,8,0,5,2] [] Required := by
  refine collision 1 4 7 10 29 ?_
  decide +kernel

theorem step165687 : Forces 14 118 15 [1,3,12,0,6,13,9,11,10,8,14,5,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step141921 : Forces 14 118 14 [1,3,12,0,6,13,9,11,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step165685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165686⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141922 : Forces 14 118 14 [1,3,12,0,6,0,9,11,10,8,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step101555 : Forces 14 118 13 [1,3,12,0,6,0,9,11,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step141919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step141920⟩, True.intro⟩, step141921⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101556 : Forces 14 118 13 [1,3,0,12,6,0,9,11,10,8,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step101557 : Forces 14 118 13 [1,3,0,0,6,12,9,11,10,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step101558 : Forces 14 118 13 [1,3,0,0,6,0,9,11,10,8,12,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step59188 : Forces 14 118 12 [1,3,0,0,6,0,9,11,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step101554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101555⟩, step101556⟩, True.intro⟩, step101557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step101558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59189 : Forces 14 118 12 [1,3,0,0,6,0,9,0,10,8,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step31936 : Forces 14 118 11 [1,3,0,0,6,0,9,0,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step59184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59185⟩, step59186⟩, True.intro⟩, step59187⟩, True.intro⟩, step59188⟩, True.intro⟩, True.intro⟩, step59189⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31937 : Forces 14 118 11 [1,3,0,0,6,0,9,0,0,8,10,5,2] [] Required := by
  refine priced 10003 [(667,p 0x1b5ca41c890628f2c518828c2),(666,p 0x154c841c78e628b1c318818c2),(667,p 0x1544841c78c628b1c318818c2),(667,p 0x84202108)] ?_
  decide +kernel

theorem step17356 : Forces 14 118 10 [1,3,0,0,6,0,9,0,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step31931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31932⟩, step31933⟩, True.intro⟩, step31934⟩, True.intro⟩, step31935⟩, step31936⟩, True.intro⟩, step31937⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
