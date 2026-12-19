import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32218 : Forces 14 118 11 [1,3,0,0,0,6,0,0,9,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4baa49cc44f34518828c2),(2,p 0x6cd5a8aa641cc3cd24418820c2),(2,p 0xd5ac9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step60156 : Forces 14 118 12 [1,3,10,0,0,6,0,0,9,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e62278c41852082902),(2,p 0x366ad455320e61e68841842082102),(2,p 0x6ad64d11ce61a2108)] ?_
  decide +kernel

theorem step103650 : Forces 14 118 13 [1,3,10,11,0,6,0,0,9,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea9273111ca40c51852882942),(2,p 0x366ad455320e61e3148),(2,p 0x1ab593447398314a)] ?_
  decide +kernel

theorem step103651 : Forces 14 118 13 [1,3,10,11,12,6,0,0,9,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839439c8),(2,p 0xd9ab5154c839839ca),(2,p 0xd5ac9a239cc)] ?_
  decide +kernel

theorem step176455 : Forces 14 118 16 [1,3,10,11,0,6,12,0,9,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step176456 : Forces 14 118 16 [1,3,10,11,15,6,12,0,9,8,0,5,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step176457 : Forces 14 118 16 [1,3,10,11,0,6,12,15,9,8,0,5,2] [] Required := by
  refine collision 1 4 7 9 24 ?_
  decide +kernel

theorem step176458 : Forces 14 118 16 [1,3,10,11,0,6,12,0,9,8,15,5,2] [] Required := by
  refine priced 3 [(1,p 0x4c841c314a)] ?_
  decide +kernel

theorem step166070 : Forces 14 118 15 [1,3,10,11,0,6,12,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step176455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176456⟩, True.intro⟩, True.intro⟩, step176457⟩, True.intro⟩, True.intro⟩, step176458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143805 : Forces 14 118 14 [1,3,10,11,0,6,12,0,9,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166070
  decide +kernel

theorem step103652 : Forces 14 118 13 [1,3,10,11,0,6,12,0,9,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step143805
  decide +kernel

theorem step103653 : Forces 14 118 13 [1,3,10,11,0,6,0,12,9,8,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step103654 : Forces 14 118 13 [1,3,10,11,0,6,0,0,9,8,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step60157 : Forces 14 118 12 [1,3,10,11,0,6,0,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step103650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103651⟩, True.intro⟩, step103652⟩, step103653⟩, True.intro⟩, True.intro⟩, step103654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60158 : Forces 14 118 12 [1,3,10,0,11,6,0,0,9,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step60159 : Forces 14 118 12 [1,3,10,0,0,6,11,0,9,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step103655 : Forces 14 118 13 [1,3,10,0,0,6,0,11,9,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step176459 : Forces 14 118 16 [1,3,10,12,0,6,0,11,9,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step182421 : Forces 14 118 17 [1,3,10,12,15,6,0,11,9,8,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step182422 : Forces 14 118 17 [1,3,10,12,15,6,16,11,9,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 27 ?_
  decide +kernel

theorem step182423 : Forces 14 118 17 [1,3,10,12,15,6,0,11,9,8,16,5,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step176460 : Forces 14 118 16 [1,3,10,12,15,6,0,11,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step182421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182422⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176461 : Forces 14 118 16 [1,3,10,12,0,6,15,11,9,8,0,5,2] [] Required := by
  refine collision 0 4 6 8 26 ?_
  decide +kernel

theorem step176462 : Forces 14 118 16 [1,3,10,12,0,6,0,11,9,8,15,5,2] [] Required := by
  refine collision 2 4 10 13 22 ?_
  decide +kernel

theorem step166071 : Forces 14 118 15 [1,3,10,12,0,6,0,11,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step176459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176460⟩, True.intro⟩, step176461⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143806 : Forces 14 118 14 [1,3,10,12,0,6,0,11,9,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166071
  decide +kernel

theorem step103656 : Forces 14 118 13 [1,3,10,12,0,6,0,11,9,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step143806
  decide +kernel

theorem step176463 : Forces 14 118 16 [1,3,10,0,12,6,0,11,9,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step176464 : Forces 14 118 16 [1,3,10,15,12,6,0,11,9,8,0,5,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step182424 : Forces 14 118 17 [1,3,10,0,12,6,15,11,9,8,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182425 : Forces 14 118 17 [1,3,10,16,12,6,15,11,9,8,0,5,2] [] Required := by
  refine collision 3 5 7 10 28 ?_
  decide +kernel

theorem step182426 : Forces 14 118 17 [1,3,10,0,12,6,15,11,9,8,16,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step176465 : Forces 14 118 16 [1,3,10,0,12,6,15,11,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step182424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182425⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176466 : Forces 14 118 16 [1,3,10,0,12,6,0,11,9,8,15,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step166072 : Forces 14 118 15 [1,3,10,0,12,6,0,11,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step176463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176464⟩, True.intro⟩, True.intro⟩, step176465⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143807 : Forces 14 118 14 [1,3,10,0,12,6,0,11,9,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166072
  decide +kernel

theorem step103657 : Forces 14 118 13 [1,3,10,0,12,6,0,11,9,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step143807
  decide +kernel

theorem step176467 : Forces 14 118 16 [1,3,10,0,0,6,12,11,9,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step176468 : Forces 14 118 16 [1,3,10,15,0,6,12,11,9,8,0,5,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step182427 : Forces 14 118 17 [1,3,10,0,15,6,12,11,9,8,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182428 : Forces 14 118 17 [1,3,10,16,15,6,12,11,9,8,0,5,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step182429 : Forces 14 118 17 [1,3,10,0,15,6,12,11,9,8,16,5,2] [] Required := by
  refine collision 6 8 10 13 23 ?_
  decide +kernel

theorem step176469 : Forces 14 118 16 [1,3,10,0,15,6,12,11,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step182427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176470 : Forces 14 118 16 [1,3,10,0,0,6,12,11,9,8,15,5,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step166073 : Forces 14 118 15 [1,3,10,0,0,6,12,11,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step176467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176468⟩, step176469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143808 : Forces 14 118 14 [1,3,10,0,0,6,12,11,9,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166073
  decide +kernel

theorem step103658 : Forces 14 118 13 [1,3,10,0,0,6,12,11,9,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step143808
  decide +kernel

theorem step103659 : Forces 14 118 13 [1,3,10,0,0,6,0,11,9,8,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step60160 : Forces 14 118 12 [1,3,10,0,0,6,0,11,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step103655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step103656⟩, step103657⟩, True.intro⟩, step103658⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60161 : Forces 14 118 12 [1,3,10,0,0,6,0,0,9,8,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x55320e61e68841842082102)] ?_
  decide +kernel

theorem step32219 : Forces 14 118 11 [1,3,10,0,0,6,0,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step60156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step60157⟩, step60158⟩, True.intro⟩, step60159⟩, step60160⟩, True.intro⟩, True.intro⟩, step60161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60162 : Forces 14 118 12 [1,3,0,10,0,6,0,0,9,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e622394834518828c2),(2,p 0x366ad455320e61e314824418820c2),(2,p 0x1ab593447398314a1c318818c2)] ?_
  decide +kernel

theorem step103660 : Forces 14 118 13 [1,3,11,10,0,6,0,0,9,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea9273111ca40c51852882942),(2,p 0x366ad455320e61e3148),(2,p 0x1ab593447398314a)] ?_
  decide +kernel

theorem step103661 : Forces 14 118 13 [1,3,11,10,12,6,0,0,9,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839439c8),(2,p 0xd9ab5154c839839ca),(2,p 0xd5ac9a239cc)] ?_
  decide +kernel

theorem step143809 : Forces 14 118 14 [1,3,11,10,0,6,12,0,9,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step143810 : Forces 14 118 14 [1,3,11,10,13,6,12,0,9,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step143811 : Forces 14 118 14 [1,3,11,10,0,6,12,13,9,8,0,5,2] [] Required := by
  refine collision 0 4 6 8 25 ?_
  decide +kernel

theorem step143812 : Forces 14 118 14 [1,3,11,10,0,6,12,0,9,8,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step103662 : Forces 14 118 13 [1,3,11,10,0,6,12,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step143809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143810⟩, True.intro⟩, True.intro⟩, step143811⟩, True.intro⟩, True.intro⟩, step143812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103663 : Forces 14 118 13 [1,3,11,10,0,6,0,12,9,8,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step103664 : Forces 14 118 13 [1,3,11,10,0,6,0,0,9,8,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step60163 : Forces 14 118 12 [1,3,11,10,0,6,0,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step103660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103661⟩, True.intro⟩, step103662⟩, step103663⟩, True.intro⟩, True.intro⟩, step103664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60164 : Forces 14 118 12 [1,3,0,10,11,6,0,0,9,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step60165 : Forces 14 118 12 [1,3,0,10,0,6,11,0,9,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step103665 : Forces 14 118 13 [1,3,0,10,0,6,0,11,9,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step143813 : Forces 14 118 14 [1,3,12,10,0,6,0,11,9,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step143814 : Forces 14 118 14 [1,3,12,10,13,6,0,11,9,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step166074 : Forces 14 118 15 [1,3,12,10,0,6,13,11,9,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4111ca40c51852882942),(2,p 0x1b356a1e3148),(2,p 0xd5ac314a)] ?_
  decide +kernel

theorem step166075 : Forces 14 118 15 [1,3,12,10,14,6,13,11,9,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step166076 : Forces 14 118 15 [1,3,12,10,0,6,13,11,9,8,14,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step143815 : Forces 14 118 14 [1,3,12,10,0,6,13,11,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step166074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166075⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143816 : Forces 14 118 14 [1,3,12,10,0,6,0,11,9,8,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step103666 : Forces 14 118 13 [1,3,12,10,0,6,0,11,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step143813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143814⟩, True.intro⟩, step143815⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103667 : Forces 14 118 13 [1,3,0,10,12,6,0,11,9,8,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step143817 : Forces 14 118 14 [1,3,0,10,0,6,12,11,9,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step143818 : Forces 14 118 14 [1,3,13,10,0,6,12,11,9,8,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step143819 : Forces 14 118 14 [1,3,0,10,13,6,12,11,9,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step143820 : Forces 14 118 14 [1,3,0,10,0,6,12,11,9,8,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step103668 : Forces 14 118 13 [1,3,0,10,0,6,12,11,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step143817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143818⟩, True.intro⟩, step143819⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103669 : Forces 14 118 13 [1,3,0,10,0,6,0,11,9,8,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step60166 : Forces 14 118 12 [1,3,0,10,0,6,0,11,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step103665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103666⟩, True.intro⟩, step103667⟩, True.intro⟩, step103668⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60167 : Forces 14 118 12 [1,3,0,10,0,6,0,0,9,8,11,5,2] [] Required := by
  refine priced 10001 [(113,p 0x6d528e62a394834618830c2),(440,p 0x5d524e622394834518828c2),(11,p 0x55320e622314824418820c2),(599,p 0x55320e61e314824418820c2),(11,p 0x55120e61e294824318818c2),(130,p 0x113c7398314a1c318818c2),(50,p 0x8420314a1c318818c2)] ?_
  decide +kernel

theorem step32220 : Forces 14 118 11 [1,3,0,10,0,6,0,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step60162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60163⟩, True.intro⟩, step60164⟩, True.intro⟩, step60165⟩, step60166⟩, True.intro⟩, True.intro⟩, step60167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60168 : Forces 14 118 12 [1,3,0,0,10,6,0,0,9,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step103670 : Forces 14 118 13 [1,3,11,0,10,6,0,0,9,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839478c41852082902),(2,p 0x1b356a2a990730739468841842082102),(2,p 0x1ab5934473982108)] ?_
  decide +kernel

theorem step103671 : Forces 14 118 13 [1,3,11,12,10,6,0,0,9,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839439c8),(2,p 0xd9ab5154c839839ca),(2,p 0xd5ac9a239cc)] ?_
  decide +kernel

theorem step103672 : Forces 14 118 13 [1,3,11,0,10,6,12,0,9,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step143821 : Forces 14 118 14 [1,3,11,0,10,6,0,12,9,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step143822 : Forces 14 118 14 [1,3,11,13,10,6,0,12,9,8,0,5,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step143823 : Forces 14 118 14 [1,3,11,0,10,6,13,12,9,8,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step143824 : Forces 14 118 14 [1,3,11,0,10,6,0,12,9,8,13,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step103673 : Forces 14 118 13 [1,3,11,0,10,6,0,12,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step143821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143822⟩, True.intro⟩, True.intro⟩, step143823⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103674 : Forces 14 118 13 [1,3,11,0,10,6,0,0,9,8,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step60169 : Forces 14 118 12 [1,3,11,0,10,6,0,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step103670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step103671⟩, True.intro⟩, True.intro⟩, step103672⟩, step103673⟩, True.intro⟩, True.intro⟩, step103674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103675 : Forces 14 118 13 [1,3,0,11,10,6,0,0,9,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839439c834518828c2),(2,p 0xd9ab5154c839839ca24418820c2),(2,p 0xd5ac9a239cc1c318818c2)] ?_
  decide +kernel

theorem step103676 : Forces 14 118 13 [1,3,12,11,10,6,0,0,9,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step143825 : Forces 14 118 14 [1,3,0,11,10,6,12,0,9,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step143826 : Forces 14 118 14 [1,3,13,11,10,6,12,0,9,8,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step143827 : Forces 14 118 14 [1,3,0,11,10,6,12,13,9,8,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step143828 : Forces 14 118 14 [1,3,0,11,10,6,12,0,9,8,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step103677 : Forces 14 118 13 [1,3,0,11,10,6,12,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step143825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143826⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143827⟩, True.intro⟩, True.intro⟩, step143828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103678 : Forces 14 118 13 [1,3,0,11,10,6,0,12,9,8,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step103679 : Forces 14 118 13 [1,3,0,11,10,6,0,0,9,8,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step60170 : Forces 14 118 12 [1,3,0,11,10,6,0,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step103675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103676⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103677⟩, step103678⟩, True.intro⟩, True.intro⟩, step103679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60171 : Forces 14 118 12 [1,3,0,0,10,6,11,0,9,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step103680 : Forces 14 118 13 [1,3,0,0,10,6,0,11,9,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step103681 : Forces 14 118 13 [1,3,12,0,10,6,0,11,9,8,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step103682 : Forces 14 118 13 [1,3,0,12,10,6,0,11,9,8,0,5,2] [] Required := by
  refine collision 3 6 7 10 28 ?_
  decide +kernel

theorem step103683 : Forces 14 118 13 [1,3,0,0,10,6,12,11,9,8,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step103684 : Forces 14 118 13 [1,3,0,0,10,6,0,11,9,8,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step60172 : Forces 14 118 12 [1,3,0,0,10,6,0,11,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step103680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103681⟩, step103682⟩, True.intro⟩, True.intro⟩, step103683⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60173 : Forces 14 118 12 [1,3,0,0,10,6,0,0,9,8,11,5,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step32221 : Forces 14 118 11 [1,3,0,0,10,6,0,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step60168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60169⟩, step60170⟩, True.intro⟩, True.intro⟩, step60171⟩, step60172⟩, True.intro⟩, True.intro⟩, step60173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60174 : Forces 14 118 12 [1,3,0,0,0,6,10,0,9,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step103685 : Forces 14 118 13 [1,3,11,0,0,6,10,0,9,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e25062278c41852082902),(2,p 0x1b356a2a4a0e21061e68841842082102),(2,p 0x1ab59321071a2108)] ?_
  decide +kernel

theorem step143829 : Forces 14 118 14 [1,3,11,12,0,6,10,0,9,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab49729071283111ca40c51852882942),(2,p 0x1b356a2a4a0e21061e3148),(2,p 0x6ad64c841c314a)] ?_
  decide +kernel

theorem step143830 : Forces 14 118 14 [1,3,11,12,13,6,10,0,9,8,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4a94838a418420a)] ?_
  decide +kernel

theorem step143831 : Forces 14 118 14 [1,3,11,12,0,6,10,13,9,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step143832 : Forces 14 118 14 [1,3,11,12,0,6,10,0,9,8,13,5,2] [] Required := by
  refine collision 1 4 9 12 26 ?_
  decide +kernel

theorem step103686 : Forces 14 118 13 [1,3,11,12,0,6,10,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step143829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143830⟩, True.intro⟩, True.intro⟩, step143831⟩, True.intro⟩, True.intro⟩, step143832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103687 : Forces 14 118 13 [1,3,11,0,12,6,10,0,9,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step143833 : Forces 14 118 14 [1,3,11,0,0,6,10,12,9,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step143834 : Forces 14 118 14 [1,3,11,13,0,6,10,12,9,8,0,5,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step143835 : Forces 14 118 14 [1,3,11,0,13,6,10,12,9,8,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step143836 : Forces 14 118 14 [1,3,11,0,0,6,10,12,9,8,13,5,2] [] Required := by
  refine collision 5 8 9 13 28 ?_
  decide +kernel

theorem step103688 : Forces 14 118 13 [1,3,11,0,0,6,10,12,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step143833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143834⟩, step143835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103689 : Forces 14 118 13 [1,3,11,0,0,6,10,0,9,8,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step60175 : Forces 14 118 12 [1,3,11,0,0,6,10,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step103685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step103686⟩, step103687⟩, True.intro⟩, True.intro⟩, step103688⟩, True.intro⟩, True.intro⟩, step103689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103690 : Forces 14 118 13 [1,3,0,11,0,6,10,0,9,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step103691 : Forces 14 118 13 [1,3,12,11,0,6,10,0,9,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step143837 : Forces 14 118 14 [1,3,0,11,12,6,10,0,9,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step143838 : Forces 14 118 14 [1,3,13,11,12,6,10,0,9,8,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step143839 : Forces 14 118 14 [1,3,0,11,12,6,10,13,9,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step143840 : Forces 14 118 14 [1,3,0,11,12,6,10,0,9,8,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step103692 : Forces 14 118 13 [1,3,0,11,12,6,10,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step143837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143838⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143839⟩, True.intro⟩, True.intro⟩, step143840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143841 : Forces 14 118 14 [1,3,0,11,0,6,10,12,9,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step143842 : Forces 14 118 14 [1,3,13,11,0,6,10,12,9,8,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step143843 : Forces 14 118 14 [1,3,0,11,13,6,10,12,9,8,0,5,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step143844 : Forces 14 118 14 [1,3,0,11,0,6,10,12,9,8,13,5,2] [] Required := by
  refine collision 5 8 9 13 28 ?_
  decide +kernel

theorem step103693 : Forces 14 118 13 [1,3,0,11,0,6,10,12,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step143841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143842⟩, True.intro⟩, step143843⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103694 : Forces 14 118 13 [1,3,0,11,0,6,10,0,9,8,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step60176 : Forces 14 118 12 [1,3,0,11,0,6,10,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step103690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103691⟩, True.intro⟩, step103692⟩, True.intro⟩, True.intro⟩, step103693⟩, True.intro⟩, True.intro⟩, step103694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60177 : Forces 14 118 12 [1,3,0,0,11,6,10,0,9,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step103695 : Forces 14 118 13 [1,3,0,0,0,6,10,11,9,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step103696 : Forces 14 118 13 [1,3,12,0,0,6,10,11,9,8,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step143845 : Forces 14 118 14 [1,3,0,12,0,6,10,11,9,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step143846 : Forces 14 118 14 [1,3,13,12,0,6,10,11,9,8,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step143847 : Forces 14 118 14 [1,3,0,12,13,6,10,11,9,8,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step143848 : Forces 14 118 14 [1,3,0,12,0,6,10,11,9,8,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step103697 : Forces 14 118 13 [1,3,0,12,0,6,10,11,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step143845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143846⟩, True.intro⟩, step143847⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103698 : Forces 14 118 13 [1,3,0,0,12,6,10,11,9,8,0,5,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step103699 : Forces 14 118 13 [1,3,0,0,0,6,10,11,9,8,12,5,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step60178 : Forces 14 118 12 [1,3,0,0,0,6,10,11,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step103695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103696⟩, step103697⟩, step103698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60179 : Forces 14 118 12 [1,3,0,0,0,6,10,0,9,8,11,5,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step32222 : Forces 14 118 11 [1,3,0,0,0,6,10,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step60174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60175⟩, step60176⟩, step60177⟩, True.intro⟩, True.intro⟩, step60178⟩, True.intro⟩, True.intro⟩, step60179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60180 : Forces 14 118 12 [1,3,0,0,0,6,0,10,9,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a49cc44f34518828c2),(2,p 0x1b356a2641cc3cd24418820c2),(2,p 0x356b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step103700 : Forces 14 118 13 [1,3,11,0,0,6,0,10,9,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step103701 : Forces 14 118 13 [1,3,11,12,0,6,0,10,9,8,0,5,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step143849 : Forces 14 118 14 [1,3,11,0,12,6,0,10,9,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step143850 : Forces 14 118 14 [1,3,11,13,12,6,0,10,9,8,0,5,2] [] Required := by
  refine collision 1 4 7 10 27 ?_
  decide +kernel

theorem step143851 : Forces 14 118 14 [1,3,11,0,12,6,13,10,9,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step143852 : Forces 14 118 14 [1,3,11,0,12,6,0,10,9,8,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step103702 : Forces 14 118 13 [1,3,11,0,12,6,0,10,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step143849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143850⟩, True.intro⟩, True.intro⟩, step143851⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143852⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143853 : Forces 14 118 14 [1,3,11,0,0,6,12,10,9,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step143854 : Forces 14 118 14 [1,3,11,13,0,6,12,10,9,8,0,5,2] [] Required := by
  refine collision 1 4 7 10 27 ?_
  decide +kernel

theorem step143855 : Forces 14 118 14 [1,3,11,0,13,6,12,10,9,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step143856 : Forces 14 118 14 [1,3,11,0,0,6,12,10,9,8,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step103703 : Forces 14 118 13 [1,3,11,0,0,6,12,10,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step143853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step143854⟩, step143855⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103704 : Forces 14 118 13 [1,3,11,0,0,6,0,10,9,8,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step60181 : Forces 14 118 12 [1,3,11,0,0,6,0,10,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step103700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step103701⟩, step103702⟩, True.intro⟩, step103703⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103705 : Forces 14 118 13 [1,3,0,11,0,6,0,10,9,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step103706 : Forces 14 118 13 [1,3,12,11,0,6,0,10,9,8,0,5,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step103707 : Forces 14 118 13 [1,3,0,11,12,6,0,10,9,8,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step143857 : Forces 14 118 14 [1,3,0,11,0,6,12,10,9,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step143858 : Forces 14 118 14 [1,3,13,11,0,6,12,10,9,8,0,5,2] [] Required := by
  refine collision 0 3 8 10 17 ?_
  decide +kernel

theorem step143859 : Forces 14 118 14 [1,3,0,11,13,6,12,10,9,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step143860 : Forces 14 118 14 [1,3,0,11,0,6,12,10,9,8,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step103708 : Forces 14 118 13 [1,3,0,11,0,6,12,10,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step143857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143858⟩, True.intro⟩, step143859⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step143860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103709 : Forces 14 118 13 [1,3,0,11,0,6,0,10,9,8,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step60182 : Forces 14 118 12 [1,3,0,11,0,6,0,10,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step103705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103706⟩, True.intro⟩, step103707⟩, True.intro⟩, step103708⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60183 : Forces 14 118 12 [1,3,0,0,11,6,0,10,9,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step60184 : Forces 14 118 12 [1,3,0,0,0,6,11,10,9,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step60185 : Forces 14 118 12 [1,3,0,0,0,6,0,10,9,8,11,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step32223 : Forces 14 118 11 [1,3,0,0,0,6,0,10,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step60180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60181⟩, step60182⟩, step60183⟩, True.intro⟩, step60184⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32224 : Forces 14 118 11 [1,3,0,0,0,6,0,0,9,8,10,5,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step17414 : Forces 14 118 10 [1,3,0,0,0,6,0,0,9,8,0,5,2] [] Required := by
  refine splitGap ?_ step32218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32219⟩, step32220⟩, step32221⟩, True.intro⟩, step32222⟩, step32223⟩, True.intro⟩, True.intro⟩, step32224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17415 : Forces 14 118 10 [1,3,0,0,0,6,0,0,0,8,9,5,2] [] Required := by
  refine priced 100 [(2,p 0x36aa641cc3cd24418820c2),(3,p 0x36aa241cc3cd24418820c2),(2,p 0x2eaa241cc3cd24418820c2),(1,p 0x2e9a241cc3cd24418820c2),(8,p 0x2e9a241cc3cd24318818c2),(3,p 0x2e9a241cc34d24318818c2),(1,p 0x2a9a241cc34d24318818c2),(1,p 0x2a89e39cc34d24318818c2)] ?_
  decide +kernel

theorem step17416 : Forces 14 118 10 [1,3,0,0,0,6,0,0,0,0,8,5,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6baa49cc44f34518828c2),(2,p 0xdaaaa641cc3cd24418820c2),(2,p 0xaa69a239cc3491c318818c2)] ?_
  decide +kernel

theorem step17417 : Forces 14 118 10 [1,3,9,0,0,6,0,0,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

end Pure14L118
