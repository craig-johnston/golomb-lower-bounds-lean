import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32708 : Forces 14 118 11 [1,3,0,0,0,9,0,6,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step32709 : Forces 14 118 11 [1,3,10,0,0,9,0,6,8,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step61944 : Forces 14 118 12 [1,3,0,10,0,9,0,6,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step61945 : Forces 14 118 12 [1,3,11,10,0,9,0,6,8,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step107355 : Forces 14 118 13 [1,3,0,10,11,9,0,6,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c834518828c2),(2,p 0x1b6ca52452904c839839ca24418820c2),(2,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step146851 : Forces 14 118 14 [1,3,12,10,11,9,0,6,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step146852 : Forces 14 118 14 [1,3,12,10,11,9,13,6,8,0,0,5,2] [] Required := by
  refine collision 1 5 5 9 36 ?_
  decide +kernel

theorem step146853 : Forces 14 118 14 [1,3,12,10,11,9,0,6,8,13,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step146854 : Forces 14 118 14 [1,3,12,10,11,9,0,6,8,0,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step107356 : Forces 14 118 13 [1,3,12,10,11,9,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step146851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146852⟩, True.intro⟩, True.intro⟩, step146853⟩, step146854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107357 : Forces 14 118 13 [1,3,0,10,11,9,12,6,8,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step107358 : Forces 14 118 13 [1,3,0,10,11,9,0,6,8,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step146855 : Forces 14 118 14 [1,3,0,10,11,9,0,6,8,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step146856 : Forces 14 118 14 [1,3,13,10,11,9,0,6,8,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step146857 : Forces 14 118 14 [1,3,0,10,11,9,13,6,8,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step146858 : Forces 14 118 14 [1,3,0,10,11,9,0,6,8,13,12,5,2] [] Required := by
  refine collision 3 6 9 12 30 ?_
  decide +kernel

theorem step107359 : Forces 14 118 13 [1,3,0,10,11,9,0,6,8,0,12,5,2] [] Required := by
  refine splitGap ?_ step146855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146856⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146857⟩, True.intro⟩, True.intro⟩, step146858⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61946 : Forces 14 118 12 [1,3,0,10,11,9,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step107355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107356⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107357⟩, True.intro⟩, True.intro⟩, step107358⟩, step107359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107360 : Forces 14 118 13 [1,3,0,10,0,9,11,6,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step107361 : Forces 14 118 13 [1,3,12,10,0,9,11,6,8,0,0,5,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step146859 : Forces 14 118 14 [1,3,0,10,12,9,11,6,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step146860 : Forces 14 118 14 [1,3,13,10,12,9,11,6,8,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step146861 : Forces 14 118 14 [1,3,0,10,12,9,11,6,8,13,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step146862 : Forces 14 118 14 [1,3,0,10,12,9,11,6,8,0,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step107362 : Forces 14 118 13 [1,3,0,10,12,9,11,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step146859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146860⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146861⟩, step146862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107363 : Forces 14 118 13 [1,3,0,10,0,9,11,6,8,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step107364 : Forces 14 118 13 [1,3,0,10,0,9,11,6,8,0,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step61947 : Forces 14 118 12 [1,3,0,10,0,9,11,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step107360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107361⟩, True.intro⟩, step107362⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107363⟩, step107364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107365 : Forces 14 118 13 [1,3,0,10,0,9,0,6,8,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step107366 : Forces 14 118 13 [1,3,12,10,0,9,0,6,8,11,0,5,2] [] Required := by
  refine collision 1 4 7 10 25 ?_
  decide +kernel

theorem step107367 : Forces 14 118 13 [1,3,0,10,12,9,0,6,8,11,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step146863 : Forces 14 118 14 [1,3,0,10,0,9,12,6,8,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step146864 : Forces 14 118 14 [1,3,13,10,0,9,12,6,8,11,0,5,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step146865 : Forces 14 118 14 [1,3,0,10,13,9,12,6,8,11,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step146866 : Forces 14 118 14 [1,3,0,10,0,9,12,6,8,11,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step107368 : Forces 14 118 13 [1,3,0,10,0,9,12,6,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step146863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146864⟩, True.intro⟩, step146865⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107369 : Forces 14 118 13 [1,3,0,10,0,9,0,6,8,11,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step61948 : Forces 14 118 12 [1,3,0,10,0,9,0,6,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step107365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107366⟩, True.intro⟩, step107367⟩, True.intro⟩, step107368⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107370 : Forces 14 118 13 [1,3,0,10,0,9,0,6,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step107371 : Forces 14 118 13 [1,3,12,10,0,9,0,6,8,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step146867 : Forces 14 118 14 [1,3,0,10,12,9,0,6,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step146868 : Forces 14 118 14 [1,3,13,10,12,9,0,6,8,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step146869 : Forces 14 118 14 [1,3,0,10,12,9,13,6,8,0,11,5,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step146870 : Forces 14 118 14 [1,3,0,10,12,9,0,6,8,13,11,5,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step107372 : Forces 14 118 13 [1,3,0,10,12,9,0,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step146867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146868⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146869⟩, True.intro⟩, True.intro⟩, step146870⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107373 : Forces 14 118 13 [1,3,0,10,0,9,12,6,8,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step107374 : Forces 14 118 13 [1,3,0,10,0,9,0,6,8,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step61949 : Forces 14 118 12 [1,3,0,10,0,9,0,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step107370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107371⟩, True.intro⟩, step107372⟩, True.intro⟩, step107373⟩, True.intro⟩, True.intro⟩, step107374⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32710 : Forces 14 118 11 [1,3,0,10,0,9,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step61944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61945⟩, True.intro⟩, step61946⟩, True.intro⟩, step61947⟩, True.intro⟩, True.intro⟩, step61948⟩, step61949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61950 : Forces 14 118 12 [1,3,0,0,10,9,0,6,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step61951 : Forces 14 118 12 [1,3,11,0,10,9,0,6,8,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step107375 : Forces 14 118 13 [1,3,0,11,10,9,0,6,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c834518828c2),(2,p 0x1b6ca52452904c839839ca24418820c2),(2,p 0x1b294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step146871 : Forces 14 118 14 [1,3,12,11,10,9,0,6,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839439c8),(2,p 0x1b6ca52452904c839839ca),(2,p 0x1b294a2239cc)] ?_
  decide +kernel

theorem step146872 : Forces 14 118 14 [1,3,12,11,10,9,13,6,8,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step146873 : Forces 14 118 14 [1,3,12,11,10,9,0,6,8,13,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step146874 : Forces 14 118 14 [1,3,12,11,10,9,0,6,8,0,13,5,2] [] Required := by
  refine priced 1 [(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step107376 : Forces 14 118 13 [1,3,12,11,10,9,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step146871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146872⟩, True.intro⟩, True.intro⟩, step146873⟩, step146874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107377 : Forces 14 118 13 [1,3,0,11,10,9,12,6,8,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step107378 : Forces 14 118 13 [1,3,0,11,10,9,0,6,8,12,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step107379 : Forces 14 118 13 [1,3,0,11,10,9,0,6,8,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step61952 : Forces 14 118 12 [1,3,0,11,10,9,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step107375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107376⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107377⟩, True.intro⟩, True.intro⟩, step107378⟩, step107379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107380 : Forces 14 118 13 [1,3,0,0,10,9,11,6,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step107381 : Forces 14 118 13 [1,3,12,0,10,9,11,6,8,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ca5282108)] ?_
  decide +kernel

theorem step146875 : Forces 14 118 14 [1,3,0,12,10,9,11,6,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step146876 : Forces 14 118 14 [1,3,13,12,10,9,11,6,8,0,0,5,2] [] Required := by
  refine collision 2 4 6 9 25 ?_
  decide +kernel

theorem step146877 : Forces 14 118 14 [1,3,0,12,10,9,11,6,8,13,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step146878 : Forces 14 118 14 [1,3,0,12,10,9,11,6,8,0,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step107382 : Forces 14 118 13 [1,3,0,12,10,9,11,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step146875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146876⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146877⟩, step146878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107383 : Forces 14 118 13 [1,3,0,0,10,9,11,6,8,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step107384 : Forces 14 118 13 [1,3,0,0,10,9,11,6,8,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step61953 : Forces 14 118 12 [1,3,0,0,10,9,11,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step107380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107381⟩, step107382⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107383⟩, step107384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61954 : Forces 14 118 12 [1,3,0,0,10,9,0,6,8,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step107385 : Forces 14 118 13 [1,3,0,0,10,9,0,6,8,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step107386 : Forces 14 118 13 [1,3,12,0,10,9,0,6,8,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step146879 : Forces 14 118 14 [1,3,0,12,10,9,0,6,8,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step146880 : Forces 14 118 14 [1,3,13,12,10,9,0,6,8,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step146881 : Forces 14 118 14 [1,3,0,12,10,9,13,6,8,0,11,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step146882 : Forces 14 118 14 [1,3,0,12,10,9,0,6,8,13,11,5,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step107387 : Forces 14 118 13 [1,3,0,12,10,9,0,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step146879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146880⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146881⟩, True.intro⟩, True.intro⟩, step146882⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107388 : Forces 14 118 13 [1,3,0,0,10,9,12,6,8,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step107389 : Forces 14 118 13 [1,3,0,0,10,9,0,6,8,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step61955 : Forces 14 118 12 [1,3,0,0,10,9,0,6,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step107385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107386⟩, step107387⟩, True.intro⟩, True.intro⟩, step107388⟩, True.intro⟩, True.intro⟩, step107389⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32711 : Forces 14 118 11 [1,3,0,0,10,9,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step61950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61951⟩, step61952⟩, True.intro⟩, True.intro⟩, step61953⟩, True.intro⟩, True.intro⟩, step61954⟩, step61955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61956 : Forces 14 118 12 [1,3,0,0,0,9,10,6,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e44f34518828c2),(2,p 0x1b6ca52452903cd24418820c2),(2,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step61957 : Forces 14 118 12 [1,3,11,0,0,9,10,6,8,0,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step107390 : Forces 14 118 13 [1,3,0,11,0,9,10,6,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step107391 : Forces 14 118 13 [1,3,12,11,0,9,10,6,8,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step146883 : Forces 14 118 14 [1,3,0,11,12,9,10,6,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step146884 : Forces 14 118 14 [1,3,13,11,12,9,10,6,8,0,0,5,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step146885 : Forces 14 118 14 [1,3,0,11,12,9,10,6,8,13,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step176849 : Forces 14 118 16 [1,3,0,11,12,9,10,6,8,0,13,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step176850 : Forces 14 118 16 [1,3,15,11,12,9,10,6,8,0,13,5,2] [] Required := by
  refine collision 1 3 10 12 18 ?_
  decide +kernel

theorem step176851 : Forces 14 118 16 [1,3,0,11,12,9,10,6,8,15,13,5,2] [] Required := by
  refine collision 5 9 9 12 33 ?_
  decide +kernel

theorem step166687 : Forces 14 118 15 [1,3,0,11,12,9,10,6,8,0,13,5,2] [] Required := by
  refine splitGap ?_ step176849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176850⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176851⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146886 : Forces 14 118 14 [1,3,0,11,12,9,10,6,8,0,13,5,2] [] Required := by
  refine advance 7 9 ?_ step166687
  decide +kernel

theorem step107392 : Forces 14 118 13 [1,3,0,11,12,9,10,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step146883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146885⟩, step146886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146887 : Forces 14 118 14 [1,3,0,11,0,9,10,6,8,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step146888 : Forces 14 118 14 [1,3,13,11,0,9,10,6,8,12,0,5,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step146889 : Forces 14 118 14 [1,3,0,11,13,9,10,6,8,12,0,5,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step146890 : Forces 14 118 14 [1,3,0,11,0,9,10,6,8,12,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step107393 : Forces 14 118 13 [1,3,0,11,0,9,10,6,8,12,0,5,2] [] Required := by
  refine splitGap ?_ step146887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146888⟩, True.intro⟩, step146889⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107394 : Forces 14 118 13 [1,3,0,11,0,9,10,6,8,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step61958 : Forces 14 118 12 [1,3,0,11,0,9,10,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step107390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107391⟩, True.intro⟩, step107392⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107393⟩, step107394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107395 : Forces 14 118 13 [1,3,0,0,11,9,10,6,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step107396 : Forces 14 118 13 [1,3,12,0,11,9,10,6,8,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step146891 : Forces 14 118 14 [1,3,0,12,11,9,10,6,8,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step146892 : Forces 14 118 14 [1,3,13,12,11,9,10,6,8,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step146893 : Forces 14 118 14 [1,3,0,12,11,9,10,6,8,13,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step146894 : Forces 14 118 14 [1,3,0,12,11,9,10,6,8,0,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step107397 : Forces 14 118 13 [1,3,0,12,11,9,10,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step146891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146893⟩, step146894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107398 : Forces 14 118 13 [1,3,0,0,11,9,10,6,8,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step107399 : Forces 14 118 13 [1,3,0,0,11,9,10,6,8,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step61959 : Forces 14 118 12 [1,3,0,0,11,9,10,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step107395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107396⟩, step107397⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107398⟩, step107399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61960 : Forces 14 118 12 [1,3,0,0,0,9,10,6,8,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step61961 : Forces 14 118 12 [1,3,0,0,0,9,10,6,8,0,11,5,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step32712 : Forces 14 118 11 [1,3,0,0,0,9,10,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step61956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61957⟩, step61958⟩, step61959⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61960⟩, step61961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61962 : Forces 14 118 12 [1,3,0,0,0,9,0,6,8,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a49cc44f34518828c2),(2,p 0x1b356a2641cc3cd24418820c2),(2,p 0x356b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step61963 : Forces 14 118 12 [1,3,11,0,0,9,0,6,8,10,0,5,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step107400 : Forces 14 118 13 [1,3,0,11,0,9,0,6,8,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step146895 : Forces 14 118 14 [1,3,12,11,0,9,0,6,8,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step146896 : Forces 14 118 14 [1,3,12,11,13,9,0,6,8,10,0,5,2] [] Required := by
  refine collision 3 5 7 10 24 ?_
  decide +kernel

theorem step146897 : Forces 14 118 14 [1,3,12,11,0,9,13,6,8,10,0,5,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step146898 : Forces 14 118 14 [1,3,12,11,0,9,0,6,8,10,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step107401 : Forces 14 118 13 [1,3,12,11,0,9,0,6,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step146895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146896⟩, True.intro⟩, step146897⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107402 : Forces 14 118 13 [1,3,0,11,12,9,0,6,8,10,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step107403 : Forces 14 118 13 [1,3,0,11,0,9,12,6,8,10,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step107404 : Forces 14 118 13 [1,3,0,11,0,9,0,6,8,10,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step61964 : Forces 14 118 12 [1,3,0,11,0,9,0,6,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step107400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107401⟩, True.intro⟩, step107402⟩, True.intro⟩, step107403⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61965 : Forces 14 118 12 [1,3,0,0,11,9,0,6,8,10,0,5,2] [] Required := by
  refine priced 49 [(3,p 0x366ad435691ab41528e612728f34618830c2),(1,p 0x366ad435691ab41528e612728d2c518828c2),(1,p 0x2d6b1073891c318818c2)] ?_
  decide +kernel

theorem step107405 : Forces 14 118 13 [1,3,0,0,0,9,11,6,8,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step107406 : Forces 14 118 13 [1,3,12,0,0,9,11,6,8,10,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x366ad42d691e58841842082102),(1,p 0x2d6b162108),(2,p 0x162108),(1,p 0x294a)] ?_
  decide +kernel

theorem step107407 : Forces 14 118 13 [1,3,0,12,0,9,11,6,8,10,0,5,2] [] Required := by
  refine priced 102 [(5,p 0xd9ab50d5a46ad02d6726414834618830c2),(3,p 0x366ad42d691e314824418820c2),(4,p 0x1b2d6a1a294824418820c2)] ?_
  decide +kernel

theorem step107408 : Forces 14 118 13 [1,3,0,0,12,9,11,6,8,10,0,5,2] [] Required := by
  refine priced 38 [(2,p 0x6cd5a86ad2356816b39134618830c2),(1,p 0x366ad435691ab40f2c518828c2)] ?_
  decide +kernel

theorem step107409 : Forces 14 118 13 [1,3,0,0,0,9,11,6,8,10,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step61966 : Forces 14 118 12 [1,3,0,0,0,9,11,6,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step107405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107406⟩, step107407⟩, step107408⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61967 : Forces 14 118 12 [1,3,0,0,0,9,0,6,8,10,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step32713 : Forces 14 118 11 [1,3,0,0,0,9,0,6,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step61962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61963⟩, step61964⟩, step61965⟩, True.intro⟩, step61966⟩, True.intro⟩, True.intro⟩, True.intro⟩, step61967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61968 : Forces 14 118 12 [1,3,0,0,0,9,0,6,8,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step61969 : Forces 14 118 12 [1,3,11,0,0,9,0,6,8,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step107410 : Forces 14 118 13 [1,3,0,11,0,9,0,6,8,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step107411 : Forces 14 118 13 [1,3,12,11,0,9,0,6,8,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step146899 : Forces 14 118 14 [1,3,0,11,12,9,0,6,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step146900 : Forces 14 118 14 [1,3,13,11,12,9,0,6,8,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step182704 : Forces 14 118 17 [1,3,0,11,12,9,13,6,8,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182705 : Forces 14 118 17 [1,3,16,11,12,9,13,6,8,0,10,5,2] [] Required := by
  refine collision 2 4 6 9 27 ?_
  decide +kernel

theorem step182706 : Forces 14 118 17 [1,3,0,11,12,9,13,6,8,16,10,5,2] [] Required := by
  refine collision 4 7 8 11 34 ?_
  decide +kernel

theorem step176852 : Forces 14 118 16 [1,3,0,11,12,9,13,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step182704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182706⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166688 : Forces 14 118 15 [1,3,0,11,12,9,13,6,8,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step176852
  decide +kernel

theorem step146901 : Forces 14 118 14 [1,3,0,11,12,9,13,6,8,0,10,5,2] [] Required := by
  refine advance 7 9 ?_ step166688
  decide +kernel

theorem step146902 : Forces 14 118 14 [1,3,0,11,12,9,0,6,8,13,10,5,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step107412 : Forces 14 118 13 [1,3,0,11,12,9,0,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step146899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146900⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146901⟩, True.intro⟩, True.intro⟩, step146902⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146903 : Forces 14 118 14 [1,3,0,11,0,9,12,6,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step146904 : Forces 14 118 14 [1,3,13,11,0,9,12,6,8,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step182707 : Forces 14 118 17 [1,3,0,11,13,9,12,6,8,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182708 : Forces 14 118 17 [1,3,16,11,13,9,12,6,8,0,10,5,2] [] Required := by
  refine collision 2 4 5 8 27 ?_
  decide +kernel

theorem step182709 : Forces 14 118 17 [1,3,0,11,13,9,12,6,8,16,10,5,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step176853 : Forces 14 118 16 [1,3,0,11,13,9,12,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step182707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182709⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166689 : Forces 14 118 15 [1,3,0,11,13,9,12,6,8,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step176853
  decide +kernel

theorem step146905 : Forces 14 118 14 [1,3,0,11,13,9,12,6,8,0,10,5,2] [] Required := by
  refine advance 7 9 ?_ step166689
  decide +kernel

theorem step146906 : Forces 14 118 14 [1,3,0,11,0,9,12,6,8,13,10,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step107413 : Forces 14 118 13 [1,3,0,11,0,9,12,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step146903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146904⟩, True.intro⟩, step146905⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146906⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107414 : Forces 14 118 13 [1,3,0,11,0,9,0,6,8,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step61970 : Forces 14 118 12 [1,3,0,11,0,9,0,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step107410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107411⟩, True.intro⟩, step107412⟩, True.intro⟩, step107413⟩, True.intro⟩, True.intro⟩, step107414⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107415 : Forces 14 118 13 [1,3,0,0,11,9,0,6,8,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step107416 : Forces 14 118 13 [1,3,12,0,11,9,0,6,8,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step146907 : Forces 14 118 14 [1,3,0,12,11,9,0,6,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step146908 : Forces 14 118 14 [1,3,13,12,11,9,0,6,8,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step182710 : Forces 14 118 17 [1,3,0,12,11,9,13,6,8,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182711 : Forces 14 118 17 [1,3,16,12,11,9,13,6,8,0,10,5,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step182712 : Forces 14 118 17 [1,3,0,12,11,9,13,6,8,16,10,5,2] [] Required := by
  refine collision 4 7 9 13 33 ?_
  decide +kernel

theorem step176854 : Forces 14 118 16 [1,3,0,12,11,9,13,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step182710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182711⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182712⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166690 : Forces 14 118 15 [1,3,0,12,11,9,13,6,8,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step176854
  decide +kernel

theorem step146909 : Forces 14 118 14 [1,3,0,12,11,9,13,6,8,0,10,5,2] [] Required := by
  refine advance 7 9 ?_ step166690
  decide +kernel

theorem step146910 : Forces 14 118 14 [1,3,0,12,11,9,0,6,8,13,10,5,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step107417 : Forces 14 118 13 [1,3,0,12,11,9,0,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step146907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146908⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146909⟩, True.intro⟩, True.intro⟩, step146910⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146911 : Forces 14 118 14 [1,3,0,0,11,9,12,6,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step146912 : Forces 14 118 14 [1,3,13,0,11,9,12,6,8,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step182713 : Forces 14 118 17 [1,3,0,13,11,9,12,6,8,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182714 : Forces 14 118 17 [1,3,16,13,11,9,12,6,8,0,10,5,2] [] Required := by
  refine collision 1 4 4 7 32 ?_
  decide +kernel

theorem step182715 : Forces 14 118 17 [1,3,0,13,11,9,12,6,8,16,10,5,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step176855 : Forces 14 118 16 [1,3,0,13,11,9,12,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step182713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182715⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166691 : Forces 14 118 15 [1,3,0,13,11,9,12,6,8,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step176855
  decide +kernel

theorem step146913 : Forces 14 118 14 [1,3,0,13,11,9,12,6,8,0,10,5,2] [] Required := by
  refine advance 7 9 ?_ step166691
  decide +kernel

theorem step146914 : Forces 14 118 14 [1,3,0,0,11,9,12,6,8,13,10,5,2] [] Required := by
  refine collision 4 8 8 13 38 ?_
  decide +kernel

theorem step107418 : Forces 14 118 13 [1,3,0,0,11,9,12,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step146911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146912⟩, step146913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146914⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107419 : Forces 14 118 13 [1,3,0,0,11,9,0,6,8,12,10,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step61971 : Forces 14 118 12 [1,3,0,0,11,9,0,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step107415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107416⟩, step107417⟩, True.intro⟩, True.intro⟩, step107418⟩, True.intro⟩, True.intro⟩, step107419⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step61972 : Forces 14 118 12 [1,3,0,0,0,9,11,6,8,0,10,5,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step61973 : Forces 14 118 12 [1,3,0,0,0,9,0,6,8,11,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step32714 : Forces 14 118 11 [1,3,0,0,0,9,0,6,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step61968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step61969⟩, step61970⟩, step61971⟩, True.intro⟩, step61972⟩, True.intro⟩, True.intro⟩, step61973⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17516 : Forces 14 118 10 [1,3,0,0,0,9,0,6,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step32708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32709⟩, step32710⟩, step32711⟩, True.intro⟩, step32712⟩, True.intro⟩, True.intro⟩, step32713⟩, step32714⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
