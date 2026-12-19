import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30616 : Forces 14 118 11 [1,3,0,0,0,7,9,0,0,5,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step56700 : Forces 14 118 12 [1,3,10,0,0,7,9,0,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step97307 : Forces 14 118 13 [1,3,10,11,0,7,9,0,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d729071283111ca40c51852882942),(2,p 0x6cd5a8aaa4a0e21061e3148),(2,p 0x1ab5934c841c314a)] ?_
  decide +kernel

theorem step97308 : Forces 14 118 13 [1,3,10,11,12,7,9,0,0,5,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step97309 : Forces 14 118 13 [1,3,10,11,0,7,9,12,0,5,0,6,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step97310 : Forces 14 118 13 [1,3,10,11,0,7,9,0,12,5,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b588420294a)] ?_
  decide +kernel

theorem step97311 : Forces 14 118 13 [1,3,10,11,0,7,9,0,0,5,12,6,2] [] Required := by
  refine collision 0 4 9 13 25 ?_
  decide +kernel

theorem step56701 : Forces 14 118 12 [1,3,10,11,0,7,9,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97308⟩, True.intro⟩, True.intro⟩, step97309⟩, step97310⟩, True.intro⟩, step97311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97312 : Forces 14 118 13 [1,3,10,0,11,7,9,0,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step97313 : Forces 14 118 13 [1,3,10,12,11,7,9,0,0,5,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step175173 : Forces 14 118 16 [1,3,10,0,11,7,9,12,0,5,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step175174 : Forces 14 118 16 [1,3,10,15,11,7,9,12,0,5,0,6,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step175175 : Forces 14 118 16 [1,3,10,0,11,7,9,12,15,5,0,6,2] [] Required := by
  refine collision 4 7 7 9 27 ?_
  decide +kernel

theorem step175176 : Forces 14 118 16 [1,3,10,0,11,7,9,12,0,5,15,6,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step164433 : Forces 14 118 15 [1,3,10,0,11,7,9,12,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step175173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175174⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175175⟩, True.intro⟩, step175176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138629 : Forces 14 118 14 [1,3,10,0,11,7,9,12,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step164433
  decide +kernel

theorem step97314 : Forces 14 118 13 [1,3,10,0,11,7,9,12,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step138629
  decide +kernel

theorem step97315 : Forces 14 118 13 [1,3,10,0,11,7,9,0,12,5,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step97316 : Forces 14 118 13 [1,3,10,0,11,7,9,0,0,5,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step56702 : Forces 14 118 12 [1,3,10,0,11,7,9,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97313⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97314⟩, step97315⟩, True.intro⟩, step97316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97317 : Forces 14 118 13 [1,3,10,0,0,7,9,11,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step97318 : Forces 14 118 13 [1,3,10,12,0,7,9,11,0,5,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a2a525025271e3148),(1666,p 0x94a4294a)] ?_
  decide +kernel

theorem step175177 : Forces 14 118 16 [1,3,10,0,12,7,9,11,0,5,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step175178 : Forces 14 118 16 [1,3,10,15,12,7,9,11,0,5,0,6,2] [] Required := by
  refine collision 3 5 5 8 27 ?_
  decide +kernel

theorem step175179 : Forces 14 118 16 [1,3,10,0,12,7,9,11,15,5,0,6,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step175180 : Forces 14 118 16 [1,3,10,0,12,7,9,11,0,5,15,6,2] [] Required := by
  refine collision 4 7 9 13 28 ?_
  decide +kernel

theorem step164434 : Forces 14 118 15 [1,3,10,0,12,7,9,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step175177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175178⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175179⟩, True.intro⟩, step175180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138630 : Forces 14 118 14 [1,3,10,0,12,7,9,11,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step164434
  decide +kernel

theorem step97319 : Forces 14 118 13 [1,3,10,0,12,7,9,11,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step138630
  decide +kernel

theorem step97320 : Forces 14 118 13 [1,3,10,0,0,7,9,11,12,5,0,6,2] [] Required := by
  refine priced 8 [(1,p 0x366ad42d691e58841842082102),(1,p 0x2d6b162108),(2,p 0x162108),(1,p 0x294a)] ?_
  decide +kernel

theorem step97321 : Forces 14 118 13 [1,3,10,0,0,7,9,11,0,5,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step56703 : Forces 14 118 12 [1,3,10,0,0,7,9,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97318⟩, step97319⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97320⟩, True.intro⟩, step97321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56704 : Forces 14 118 12 [1,3,10,0,0,7,9,0,11,5,0,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step56705 : Forces 14 118 12 [1,3,10,0,0,7,9,0,0,5,11,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step30617 : Forces 14 118 11 [1,3,10,0,0,7,9,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56701⟩, step56702⟩, True.intro⟩, True.intro⟩, step56703⟩, step56704⟩, True.intro⟩, step56705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56706 : Forces 14 118 12 [1,3,0,10,0,7,9,0,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step97322 : Forces 14 118 13 [1,3,11,10,0,7,9,0,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d729071283111ca40c51852882942),(2,p 0x6cd5a8aaa4a0e21061e3148),(2,p 0x1ab5934c841c314a)] ?_
  decide +kernel

theorem step97323 : Forces 14 118 13 [1,3,11,10,12,7,9,0,0,5,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a),(2,p 0xd9ab51554941c420c),(2,p 0xd5ac9a6420e)] ?_
  decide +kernel

theorem step97324 : Forces 14 118 13 [1,3,11,10,0,7,9,12,0,5,0,6,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step138631 : Forces 14 118 14 [1,3,11,10,0,7,9,0,12,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step138632 : Forces 14 118 14 [1,3,11,10,13,7,9,0,12,5,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step138633 : Forces 14 118 14 [1,3,11,10,0,7,9,13,12,5,0,6,2] [] Required := by
  refine collision 0 4 7 9 25 ?_
  decide +kernel

theorem step138634 : Forces 14 118 14 [1,3,11,10,0,7,9,0,12,5,13,6,2] [] Required := by
  refine collision 2 4 10 13 21 ?_
  decide +kernel

theorem step97325 : Forces 14 118 13 [1,3,11,10,0,7,9,0,12,5,0,6,2] [] Required := by
  refine splitGap ?_ step138631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138632⟩, True.intro⟩, True.intro⟩, step138633⟩, True.intro⟩, True.intro⟩, step138634⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97326 : Forces 14 118 13 [1,3,11,10,0,7,9,0,0,5,12,6,2] [] Required := by
  refine collision 0 4 9 13 25 ?_
  decide +kernel

theorem step56707 : Forces 14 118 12 [1,3,11,10,0,7,9,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97323⟩, True.intro⟩, True.intro⟩, step97324⟩, step97325⟩, True.intro⟩, step97326⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97327 : Forces 14 118 13 [1,3,0,10,11,7,9,0,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step97328 : Forces 14 118 13 [1,3,12,10,11,7,9,0,0,5,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step97329 : Forces 14 118 13 [1,3,0,10,11,7,9,12,0,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step97330 : Forces 14 118 13 [1,3,0,10,11,7,9,0,12,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step97331 : Forces 14 118 13 [1,3,0,10,11,7,9,0,0,5,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step56708 : Forces 14 118 12 [1,3,0,10,11,7,9,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97328⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97329⟩, step97330⟩, True.intro⟩, step97331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97332 : Forces 14 118 13 [1,3,0,10,0,7,9,11,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step97333 : Forces 14 118 13 [1,3,12,10,0,7,9,11,0,5,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step138635 : Forces 14 118 14 [1,3,0,10,12,7,9,11,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step138636 : Forces 14 118 14 [1,3,13,10,12,7,9,11,0,5,0,6,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step138637 : Forces 14 118 14 [1,3,0,10,12,7,9,11,13,5,0,6,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step138638 : Forces 14 118 14 [1,3,0,10,12,7,9,11,0,5,13,6,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step97334 : Forces 14 118 13 [1,3,0,10,12,7,9,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138636⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138637⟩, True.intro⟩, step138638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138639 : Forces 14 118 14 [1,3,0,10,0,7,9,11,12,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step138640 : Forces 14 118 14 [1,3,13,10,0,7,9,11,12,5,0,6,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step138641 : Forces 14 118 14 [1,3,0,10,13,7,9,11,12,5,0,6,2] [] Required := by
  refine collision 3 5 7 9 23 ?_
  decide +kernel

theorem step138642 : Forces 14 118 14 [1,3,0,10,0,7,9,11,12,5,13,6,2] [] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step97335 : Forces 14 118 13 [1,3,0,10,0,7,9,11,12,5,0,6,2] [] Required := by
  refine splitGap ?_ step138639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138640⟩, True.intro⟩, step138641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97336 : Forces 14 118 13 [1,3,0,10,0,7,9,11,0,5,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step56709 : Forces 14 118 12 [1,3,0,10,0,7,9,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97333⟩, True.intro⟩, step97334⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97335⟩, True.intro⟩, step97336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56710 : Forces 14 118 12 [1,3,0,10,0,7,9,0,11,5,0,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step56711 : Forces 14 118 12 [1,3,0,10,0,7,9,0,0,5,11,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step30618 : Forces 14 118 11 [1,3,0,10,0,7,9,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56707⟩, True.intro⟩, step56708⟩, True.intro⟩, True.intro⟩, step56709⟩, step56710⟩, True.intro⟩, step56711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56712 : Forces 14 118 12 [1,3,0,0,10,7,9,0,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step97337 : Forces 14 118 13 [1,3,11,0,10,7,9,0,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step97338 : Forces 14 118 13 [1,3,11,12,10,7,9,0,0,5,0,6,2] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step138643 : Forces 14 118 14 [1,3,11,0,10,7,9,12,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step138644 : Forces 14 118 14 [1,3,11,13,10,7,9,12,0,5,0,6,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step138645 : Forces 14 118 14 [1,3,11,0,10,7,9,12,13,5,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac2108)] ?_
  decide +kernel

theorem step138646 : Forces 14 118 14 [1,3,11,0,10,7,9,12,0,5,13,6,2] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step97339 : Forces 14 118 13 [1,3,11,0,10,7,9,12,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138644⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138645⟩, True.intro⟩, step138646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97340 : Forces 14 118 13 [1,3,11,0,10,7,9,0,12,5,0,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step97341 : Forces 14 118 13 [1,3,11,0,10,7,9,0,0,5,12,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step56713 : Forces 14 118 12 [1,3,11,0,10,7,9,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97338⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97339⟩, step97340⟩, True.intro⟩, step97341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97342 : Forces 14 118 13 [1,3,0,11,10,7,9,0,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step97343 : Forces 14 118 13 [1,3,12,11,10,7,9,0,0,5,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step97344 : Forces 14 118 13 [1,3,0,11,10,7,9,12,0,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step97345 : Forces 14 118 13 [1,3,0,11,10,7,9,0,12,5,0,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step97346 : Forces 14 118 13 [1,3,0,11,10,7,9,0,0,5,12,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step56714 : Forces 14 118 12 [1,3,0,11,10,7,9,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97343⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97344⟩, step97345⟩, True.intro⟩, step97346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97347 : Forces 14 118 13 [1,3,0,0,10,7,9,11,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step97348 : Forces 14 118 13 [1,3,12,0,10,7,9,11,0,5,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step138647 : Forces 14 118 14 [1,3,0,12,10,7,9,11,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step138648 : Forces 14 118 14 [1,3,13,12,10,7,9,11,0,5,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step138649 : Forces 14 118 14 [1,3,0,12,10,7,9,11,13,5,0,6,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step138650 : Forces 14 118 14 [1,3,0,12,10,7,9,11,0,5,13,6,2] [] Required := by
  refine collision 4 7 9 13 26 ?_
  decide +kernel

theorem step97349 : Forces 14 118 13 [1,3,0,12,10,7,9,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138648⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138649⟩, True.intro⟩, step138650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97350 : Forces 14 118 13 [1,3,0,0,10,7,9,11,12,5,0,6,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step97351 : Forces 14 118 13 [1,3,0,0,10,7,9,11,0,5,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step56715 : Forces 14 118 12 [1,3,0,0,10,7,9,11,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97348⟩, step97349⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97350⟩, True.intro⟩, step97351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56716 : Forces 14 118 12 [1,3,0,0,10,7,9,0,11,5,0,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step56717 : Forces 14 118 12 [1,3,0,0,10,7,9,0,0,5,11,6,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step30619 : Forces 14 118 11 [1,3,0,0,10,7,9,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56713⟩, step56714⟩, True.intro⟩, True.intro⟩, True.intro⟩, step56715⟩, step56716⟩, True.intro⟩, step56717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56718 : Forces 14 118 12 [1,3,0,0,0,7,9,10,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step97352 : Forces 14 118 13 [1,3,11,0,0,7,9,10,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step97353 : Forces 14 118 13 [1,3,11,12,0,7,9,10,0,5,0,6,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step97354 : Forces 14 118 13 [1,3,11,0,12,7,9,10,0,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step138651 : Forces 14 118 14 [1,3,11,0,0,7,9,10,12,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step138652 : Forces 14 118 14 [1,3,11,13,0,7,9,10,12,5,0,6,2] [] Required := by
  refine collision 1 4 7 10 27 ?_
  decide +kernel

theorem step138653 : Forces 14 118 14 [1,3,11,0,13,7,9,10,12,5,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xb5ac2108)] ?_
  decide +kernel

theorem step138654 : Forces 14 118 14 [1,3,11,0,0,7,9,10,12,5,13,6,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step97355 : Forces 14 118 13 [1,3,11,0,0,7,9,10,12,5,0,6,2] [] Required := by
  refine splitGap ?_ step138651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138652⟩, step138653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97356 : Forces 14 118 13 [1,3,11,0,0,7,9,10,0,5,12,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x2a525025271e68841842082102),(1428,p 0x1325281a2108)] ?_
  decide +kernel

theorem step56719 : Forces 14 118 12 [1,3,11,0,0,7,9,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step97353⟩, step97354⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97355⟩, True.intro⟩, step97356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97357 : Forces 14 118 13 [1,3,0,11,0,7,9,10,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step97358 : Forces 14 118 13 [1,3,12,11,0,7,9,10,0,5,0,6,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step97359 : Forces 14 118 13 [1,3,0,11,12,7,9,10,0,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step97360 : Forces 14 118 13 [1,3,0,11,0,7,9,10,12,5,0,6,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a86ad22d6822394834518828c2),(370,p 0x366ad42d691e314824418820c2)] ?_
  decide +kernel

theorem step97361 : Forces 14 118 13 [1,3,0,11,0,7,9,10,0,5,12,6,2] [] Required := by
  refine priced 6 [(1,p 0x2e5250252722314824418820c2)] ?_
  decide +kernel

theorem step56720 : Forces 14 118 12 [1,3,0,11,0,7,9,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97358⟩, True.intro⟩, step97359⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97360⟩, True.intro⟩, step97361⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97362 : Forces 14 118 13 [1,3,0,0,11,7,9,10,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step97363 : Forces 14 118 13 [1,3,12,0,11,7,9,10,0,5,0,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step138655 : Forces 14 118 14 [1,3,0,12,11,7,9,10,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step138656 : Forces 14 118 14 [1,3,13,12,11,7,9,10,0,5,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step138657 : Forces 14 118 14 [1,3,0,12,11,7,9,10,13,5,0,6,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step138658 : Forces 14 118 14 [1,3,0,12,11,7,9,10,0,5,13,6,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step97364 : Forces 14 118 13 [1,3,0,12,11,7,9,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138656⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138657⟩, True.intro⟩, step138658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97365 : Forces 14 118 13 [1,3,0,0,11,7,9,10,12,5,0,6,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step97366 : Forces 14 118 13 [1,3,0,0,11,7,9,10,0,5,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step56721 : Forces 14 118 12 [1,3,0,0,11,7,9,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97363⟩, step97364⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97365⟩, True.intro⟩, step97366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56722 : Forces 14 118 12 [1,3,0,0,0,7,9,10,11,5,0,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step56723 : Forces 14 118 12 [1,3,0,0,0,7,9,10,0,5,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step30620 : Forces 14 118 11 [1,3,0,0,0,7,9,10,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56719⟩, step56720⟩, step56721⟩, True.intro⟩, True.intro⟩, True.intro⟩, step56722⟩, True.intro⟩, step56723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56724 : Forces 14 118 12 [1,3,0,0,0,7,9,0,10,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step56725 : Forces 14 118 12 [1,3,11,0,0,7,9,0,10,5,0,6,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step97367 : Forces 14 118 13 [1,3,0,11,0,7,9,0,10,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step97368 : Forces 14 118 13 [1,3,12,11,0,7,9,0,10,5,0,6,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step97369 : Forces 14 118 13 [1,3,0,11,12,7,9,0,10,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step97370 : Forces 14 118 13 [1,3,0,11,0,7,9,12,10,5,0,6,2] [] Required := by
  refine priced 17 [(1,p 0x6cd5a86ad22d6822394834518828c2),(1,p 0x366ad42d691e31482c418820c2)] ?_
  decide +kernel

theorem step97371 : Forces 14 118 13 [1,3,0,11,0,7,9,0,10,5,12,6,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step56726 : Forces 14 118 12 [1,3,0,11,0,7,9,0,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step97367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97368⟩, True.intro⟩, step97369⟩, True.intro⟩, True.intro⟩, step97370⟩, True.intro⟩, True.intro⟩, step97371⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97372 : Forces 14 118 13 [1,3,0,0,11,7,9,0,10,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step97373 : Forces 14 118 13 [1,3,12,0,11,7,9,0,10,5,0,6,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step97374 : Forces 14 118 13 [1,3,0,12,11,7,9,0,10,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step97375 : Forces 14 118 13 [1,3,0,0,11,7,9,12,10,5,0,6,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step97376 : Forces 14 118 13 [1,3,0,0,11,7,9,0,10,5,12,6,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step56727 : Forces 14 118 12 [1,3,0,0,11,7,9,0,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step97372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97373⟩, step97374⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97375⟩, True.intro⟩, True.intro⟩, step97376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56728 : Forces 14 118 12 [1,3,0,0,0,7,9,11,10,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad044f2c518828c2)] ?_
  decide +kernel

theorem step56729 : Forces 14 118 12 [1,3,0,0,0,7,9,0,10,5,11,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step30621 : Forces 14 118 11 [1,3,0,0,0,7,9,0,10,5,0,6,2] [] Required := by
  refine splitGap ?_ step56724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56725⟩, step56726⟩, step56727⟩, True.intro⟩, True.intro⟩, step56728⟩, True.intro⟩, True.intro⟩, step56729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30622 : Forces 14 118 11 [1,3,0,0,0,7,9,0,0,5,10,6,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step16589 : Forces 14 118 10 [1,3,0,0,0,7,9,0,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step30616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30617⟩, step30618⟩, step30619⟩, True.intro⟩, True.intro⟩, step30620⟩, step30621⟩, True.intro⟩, step30622⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
