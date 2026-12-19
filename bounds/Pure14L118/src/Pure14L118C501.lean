import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32750 : Forces 14 118 11 [1,3,0,0,0,9,0,6,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a49cc44f34518828c2),(2,p 0xd9ab51529282641cc3cd24418820c2),(2,p 0x1ab59325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step62088 : Forces 14 118 12 [1,3,10,0,0,9,0,6,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step62089 : Forces 14 118 12 [1,3,10,11,0,9,0,6,0,8,0,5,2] [] Required := by
  refine priced 5001 [(278,p 0x366ad454a4a0990730f18a40a51852882942),(833,p 0x6cb5a8a94941120e61a2948),(278,p 0x94a4294a)] ?_
  decide +kernel

theorem step107637 : Forces 14 118 13 [1,3,10,0,11,9,0,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step107638 : Forces 14 118 13 [1,3,10,12,11,9,0,6,0,8,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step176891 : Forces 14 118 16 [1,3,10,0,11,9,12,6,0,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step182721 : Forces 14 118 17 [1,3,10,15,11,9,12,6,0,8,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step185581 : Forces 14 118 18 [1,3,10,15,11,9,12,6,16,8,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad0),(2,p 0x366ad4),(2,p 0x6ad6)] ?_
  decide +kernel

theorem step185582 : Forces 14 118 18 [1,3,10,15,11,9,12,6,16,8,17,5,2] [] Required := by
  refine collision 8 10 10 13 24 ?_
  decide +kernel

theorem step182722 : Forces 14 118 17 [1,3,10,15,11,9,12,6,16,8,0,5,2] [] Required := by
  refine splitGap ?_ step185581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182723 : Forces 14 118 17 [1,3,10,15,11,9,12,6,0,8,16,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step176892 : Forces 14 118 16 [1,3,10,15,11,9,12,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step182721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182722⟩, True.intro⟩, step182723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176893 : Forces 14 118 16 [1,3,10,0,11,9,12,6,15,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step176894 : Forces 14 118 16 [1,3,10,0,11,9,12,6,0,8,15,5,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step166718 : Forces 14 118 15 [1,3,10,0,11,9,12,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step176891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176893⟩, True.intro⟩, step176894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147101 : Forces 14 118 14 [1,3,10,0,11,9,12,6,0,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166718
  decide +kernel

theorem step107639 : Forces 14 118 13 [1,3,10,0,11,9,12,6,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step147101
  decide +kernel

theorem step107640 : Forces 14 118 13 [1,3,10,0,11,9,0,6,12,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step107641 : Forces 14 118 13 [1,3,10,0,11,9,0,6,0,8,12,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step62090 : Forces 14 118 12 [1,3,10,0,11,9,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step107637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step107638⟩, True.intro⟩, True.intro⟩, step107639⟩, True.intro⟩, step107640⟩, True.intro⟩, step107641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107642 : Forces 14 118 13 [1,3,10,0,0,9,11,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step107643 : Forces 14 118 13 [1,3,10,12,0,9,11,6,0,8,0,5,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step176895 : Forces 14 118 16 [1,3,10,0,12,9,11,6,0,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step182724 : Forces 14 118 17 [1,3,10,15,12,9,11,6,0,8,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step182725 : Forces 14 118 17 [1,3,10,15,12,9,11,6,16,8,0,5,2] [] Required := by
  refine collision 0 5 6 10 41 ?_
  decide +kernel

theorem step182726 : Forces 14 118 17 [1,3,10,15,12,9,11,6,0,8,16,5,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step176896 : Forces 14 118 16 [1,3,10,15,12,9,11,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step182724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182725⟩, True.intro⟩, step182726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176897 : Forces 14 118 16 [1,3,10,0,12,9,11,6,15,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step176898 : Forces 14 118 16 [1,3,10,0,12,9,11,6,0,8,15,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step166719 : Forces 14 118 15 [1,3,10,0,12,9,11,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step176895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176896⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176897⟩, True.intro⟩, step176898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147102 : Forces 14 118 14 [1,3,10,0,12,9,11,6,0,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166719
  decide +kernel

theorem step107644 : Forces 14 118 13 [1,3,10,0,12,9,11,6,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step147102
  decide +kernel

theorem step107645 : Forces 14 118 13 [1,3,10,0,0,9,11,6,12,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step107646 : Forces 14 118 13 [1,3,10,0,0,9,11,6,0,8,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step62091 : Forces 14 118 12 [1,3,10,0,0,9,11,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step107642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step107643⟩, step107644⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107645⟩, True.intro⟩, step107646⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107647 : Forces 14 118 13 [1,3,10,0,0,9,0,6,11,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step107648 : Forces 14 118 13 [1,3,10,12,0,9,0,6,11,8,0,5,2] [] Required := by
  refine collision 1 4 7 10 25 ?_
  decide +kernel

theorem step176899 : Forces 14 118 16 [1,3,10,0,12,9,0,6,11,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step176900 : Forces 14 118 16 [1,3,10,15,12,9,0,6,11,8,0,5,2] [] Required := by
  refine collision 2 4 7 10 25 ?_
  decide +kernel

theorem step176901 : Forces 14 118 16 [1,3,10,0,12,9,15,6,11,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step176902 : Forces 14 118 16 [1,3,10,0,12,9,0,6,11,8,15,5,2] [] Required := by
  refine priced 28 [(1,p 0xa94730839468c41852082902),(2,p 0xa92730839468a41852082902)] ?_
  decide +kernel

theorem step166720 : Forces 14 118 15 [1,3,10,0,12,9,0,6,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step176899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176900⟩, True.intro⟩, True.intro⟩, step176901⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176902⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147103 : Forces 14 118 14 [1,3,10,0,12,9,0,6,11,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step166720
  decide +kernel

theorem step107649 : Forces 14 118 13 [1,3,10,0,12,9,0,6,11,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step147103
  decide +kernel

theorem step107650 : Forces 14 118 13 [1,3,10,0,0,9,12,6,11,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b162108)] ?_
  decide +kernel

theorem step107651 : Forces 14 118 13 [1,3,10,0,0,9,0,6,11,8,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step62092 : Forces 14 118 12 [1,3,10,0,0,9,0,6,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step107647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step107648⟩, step107649⟩, True.intro⟩, step107650⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62093 : Forces 14 118 12 [1,3,10,0,0,9,0,6,0,8,11,5,2] [] Required := by
  refine priced 10001 [(833,p 0xb94941320e61e68841842082102),(834,p 0xa9494111ce61a58841842082102),(833,p 0x99294111ce61a2108)] ?_
  decide +kernel

theorem step32751 : Forces 14 118 11 [1,3,10,0,0,9,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step62088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step62089⟩, step62090⟩, True.intro⟩, step62091⟩, True.intro⟩, step62092⟩, True.intro⟩, step62093⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62094 : Forces 14 118 12 [1,3,0,10,0,9,0,6,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step107652 : Forces 14 118 13 [1,3,11,10,0,9,0,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a9273111ca40c51852882942),(2,p 0x6cd5a8a94941320e61e3148),(2,p 0x356b264a50447398314a)] ?_
  decide +kernel

theorem step107653 : Forces 14 118 13 [1,3,11,10,12,9,0,6,0,8,0,5,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step107654 : Forces 14 118 13 [1,3,11,10,0,9,12,6,0,8,0,5,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step147104 : Forces 14 118 14 [1,3,11,10,0,9,0,6,12,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step182727 : Forces 14 118 17 [1,3,11,10,13,9,0,6,12,8,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step182728 : Forces 14 118 17 [1,3,11,10,13,9,16,6,12,8,0,5,2] [] Required := by
  refine collision 2 5 6 9 34 ?_
  decide +kernel

theorem step182729 : Forces 14 118 17 [1,3,11,10,13,9,0,6,12,8,16,5,2] [] Required := by
  refine collision 3 5 10 13 23 ?_
  decide +kernel

theorem step176903 : Forces 14 118 16 [1,3,11,10,13,9,0,6,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step182727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182728⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166721 : Forces 14 118 15 [1,3,11,10,13,9,0,6,12,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step176903
  decide +kernel

theorem step147105 : Forces 14 118 14 [1,3,11,10,13,9,0,6,12,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step166721
  decide +kernel

theorem step147106 : Forces 14 118 14 [1,3,11,10,0,9,13,6,12,8,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x1b2d6a1a3148)] ?_
  decide +kernel

theorem step147107 : Forces 14 118 14 [1,3,11,10,0,9,0,6,12,8,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step107655 : Forces 14 118 13 [1,3,11,10,0,9,0,6,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step147104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147105⟩, True.intro⟩, step147106⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107656 : Forces 14 118 13 [1,3,11,10,0,9,0,6,0,8,12,5,2] [] Required := by
  refine collision 0 4 9 12 25 ?_
  decide +kernel

theorem step62095 : Forces 14 118 12 [1,3,11,10,0,9,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step107652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107653⟩, True.intro⟩, step107654⟩, True.intro⟩, step107655⟩, True.intro⟩, step107656⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107657 : Forces 14 118 13 [1,3,0,10,11,9,0,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step107658 : Forces 14 118 13 [1,3,12,10,11,9,0,6,0,8,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step107659 : Forces 14 118 13 [1,3,0,10,11,9,12,6,0,8,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step107660 : Forces 14 118 13 [1,3,0,10,11,9,0,6,12,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step107661 : Forces 14 118 13 [1,3,0,10,11,9,0,6,0,8,12,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step62096 : Forces 14 118 12 [1,3,0,10,11,9,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step107657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107658⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107659⟩, True.intro⟩, step107660⟩, True.intro⟩, step107661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107662 : Forces 14 118 13 [1,3,0,10,0,9,11,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step107663 : Forces 14 118 13 [1,3,12,10,0,9,11,6,0,8,0,5,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step147108 : Forces 14 118 14 [1,3,0,10,12,9,11,6,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step147109 : Forces 14 118 14 [1,3,13,10,12,9,11,6,0,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step147110 : Forces 14 118 14 [1,3,0,10,12,9,11,6,13,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step147111 : Forces 14 118 14 [1,3,0,10,12,9,11,6,0,8,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step107664 : Forces 14 118 13 [1,3,0,10,12,9,11,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step147108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147109⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147110⟩, True.intro⟩, step147111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107665 : Forces 14 118 13 [1,3,0,10,0,9,11,6,12,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step107666 : Forces 14 118 13 [1,3,0,10,0,9,11,6,0,8,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step62097 : Forces 14 118 12 [1,3,0,10,0,9,11,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step107662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107663⟩, True.intro⟩, step107664⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107665⟩, True.intro⟩, step107666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107667 : Forces 14 118 13 [1,3,0,10,0,9,0,6,11,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step107668 : Forces 14 118 13 [1,3,12,10,0,9,0,6,11,8,0,5,2] [] Required := by
  refine collision 1 4 7 10 25 ?_
  decide +kernel

theorem step107669 : Forces 14 118 13 [1,3,0,10,12,9,0,6,11,8,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step147112 : Forces 14 118 14 [1,3,0,10,0,9,12,6,11,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step147113 : Forces 14 118 14 [1,3,13,10,0,9,12,6,11,8,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step147114 : Forces 14 118 14 [1,3,0,10,13,9,12,6,11,8,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step147115 : Forces 14 118 14 [1,3,0,10,0,9,12,6,11,8,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step107670 : Forces 14 118 13 [1,3,0,10,0,9,12,6,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step147112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147113⟩, True.intro⟩, step147114⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107671 : Forces 14 118 13 [1,3,0,10,0,9,0,6,11,8,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step62098 : Forces 14 118 12 [1,3,0,10,0,9,0,6,11,8,0,5,2] [] Required := by
  refine splitGap ?_ step107667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107668⟩, True.intro⟩, step107669⟩, True.intro⟩, step107670⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107672 : Forces 14 118 13 [1,3,0,10,0,9,0,6,0,8,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step107673 : Forces 14 118 13 [1,3,12,10,0,9,0,6,0,8,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step147116 : Forces 14 118 14 [1,3,0,10,12,9,0,6,0,8,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step147117 : Forces 14 118 14 [1,3,13,10,12,9,0,6,0,8,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step147118 : Forces 14 118 14 [1,3,0,10,12,9,13,6,0,8,11,5,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step147119 : Forces 14 118 14 [1,3,0,10,12,9,0,6,13,8,11,5,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step107674 : Forces 14 118 13 [1,3,0,10,12,9,0,6,0,8,11,5,2] [] Required := by
  refine splitGap ?_ step147116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147117⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147118⟩, True.intro⟩, step147119⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107675 : Forces 14 118 13 [1,3,0,10,0,9,12,6,0,8,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step107676 : Forces 14 118 13 [1,3,0,10,0,9,0,6,12,8,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step62099 : Forces 14 118 12 [1,3,0,10,0,9,0,6,0,8,11,5,2] [] Required := by
  refine splitGap ?_ step107672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107673⟩, True.intro⟩, step107674⟩, True.intro⟩, step107675⟩, True.intro⟩, step107676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32752 : Forces 14 118 11 [1,3,0,10,0,9,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step62094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62095⟩, True.intro⟩, step62096⟩, True.intro⟩, step62097⟩, True.intro⟩, step62098⟩, True.intro⟩, step62099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62100 : Forces 14 118 12 [1,3,0,0,10,9,0,6,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step107677 : Forces 14 118 13 [1,3,11,0,10,9,0,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step107678 : Forces 14 118 13 [1,3,11,12,10,9,0,6,0,8,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x366ad46cb4a0a92730839439c8),(1,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step147120 : Forces 14 118 14 [1,3,11,0,10,9,12,6,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step147121 : Forces 14 118 14 [1,3,11,13,10,9,12,6,0,8,0,5,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step147122 : Forces 14 118 14 [1,3,11,0,10,9,12,6,13,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step147123 : Forces 14 118 14 [1,3,11,0,10,9,12,6,0,8,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step107679 : Forces 14 118 13 [1,3,11,0,10,9,12,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step147120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147121⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147122⟩, True.intro⟩, step147123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147124 : Forces 14 118 14 [1,3,11,0,10,9,0,6,12,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step182730 : Forces 14 118 17 [1,3,11,13,10,9,0,6,12,8,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step182731 : Forces 14 118 17 [1,3,11,13,10,9,16,6,12,8,0,5,2] [] Required := by
  refine collision 2 5 6 9 34 ?_
  decide +kernel

theorem step182732 : Forces 14 118 17 [1,3,11,13,10,9,0,6,12,8,16,5,2] [] Required := by
  refine collision 3 5 10 13 23 ?_
  decide +kernel

theorem step176904 : Forces 14 118 16 [1,3,11,13,10,9,0,6,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step182730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182731⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166722 : Forces 14 118 15 [1,3,11,13,10,9,0,6,12,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step176904
  decide +kernel

theorem step147125 : Forces 14 118 14 [1,3,11,13,10,9,0,6,12,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step166722
  decide +kernel

theorem step147126 : Forces 14 118 14 [1,3,11,0,10,9,13,6,12,8,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step147127 : Forces 14 118 14 [1,3,11,0,10,9,0,6,12,8,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step107680 : Forces 14 118 13 [1,3,11,0,10,9,0,6,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step147124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147125⟩, True.intro⟩, True.intro⟩, step147126⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107681 : Forces 14 118 13 [1,3,11,0,10,9,0,6,0,8,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step62101 : Forces 14 118 12 [1,3,11,0,10,9,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step107677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step107678⟩, True.intro⟩, True.intro⟩, step107679⟩, True.intro⟩, step107680⟩, True.intro⟩, step107681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107682 : Forces 14 118 13 [1,3,0,11,10,9,0,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step107683 : Forces 14 118 13 [1,3,12,11,10,9,0,6,0,8,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x366ad46cb4a0a92730839439c8),(1,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step107684 : Forces 14 118 13 [1,3,0,11,10,9,12,6,0,8,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step107685 : Forces 14 118 13 [1,3,0,11,10,9,0,6,12,8,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step107686 : Forces 14 118 13 [1,3,0,11,10,9,0,6,0,8,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step62102 : Forces 14 118 12 [1,3,0,11,10,9,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step107682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107683⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107684⟩, True.intro⟩, step107685⟩, True.intro⟩, step107686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107687 : Forces 14 118 13 [1,3,0,0,10,9,11,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step147128 : Forces 14 118 14 [1,3,12,0,10,9,11,6,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step147129 : Forces 14 118 14 [1,3,12,13,10,9,11,6,0,8,0,5,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c),(834,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step147130 : Forces 14 118 14 [1,3,12,0,10,9,11,6,13,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step147131 : Forces 14 118 14 [1,3,12,0,10,9,11,6,0,8,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step107688 : Forces 14 118 13 [1,3,12,0,10,9,11,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step147128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147129⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147130⟩, True.intro⟩, step147131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147132 : Forces 14 118 14 [1,3,0,12,10,9,11,6,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step147133 : Forces 14 118 14 [1,3,13,12,10,9,11,6,0,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step147134 : Forces 14 118 14 [1,3,0,12,10,9,11,6,13,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step147135 : Forces 14 118 14 [1,3,0,12,10,9,11,6,0,8,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step107689 : Forces 14 118 13 [1,3,0,12,10,9,11,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step147132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147134⟩, True.intro⟩, step147135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107690 : Forces 14 118 13 [1,3,0,0,10,9,11,6,12,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step107691 : Forces 14 118 13 [1,3,0,0,10,9,11,6,0,8,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step62103 : Forces 14 118 12 [1,3,0,0,10,9,11,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step107687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107688⟩, step107689⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107690⟩, True.intro⟩, step107691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62104 : Forces 14 118 12 [1,3,0,0,10,9,0,6,11,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step62105 : Forces 14 118 12 [1,3,0,0,10,9,0,6,0,8,11,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step32753 : Forces 14 118 11 [1,3,0,0,10,9,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step62100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62101⟩, step62102⟩, True.intro⟩, True.intro⟩, step62103⟩, True.intro⟩, step62104⟩, True.intro⟩, step62105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62106 : Forces 14 118 12 [1,3,0,0,0,9,10,6,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step107692 : Forces 14 118 13 [1,3,11,0,0,9,10,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step147136 : Forces 14 118 14 [1,3,11,12,0,9,10,6,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a5029271293111ca40c51852882942),(2,p 0x1b356a2a525025271e3148),(2,p 0x6ad64c94a0314a)] ?_
  decide +kernel

theorem step147137 : Forces 14 118 14 [1,3,11,12,13,9,10,6,0,8,0,5,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step147138 : Forces 14 118 14 [1,3,11,12,0,9,10,6,13,8,0,5,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step147139 : Forces 14 118 14 [1,3,11,12,0,9,10,6,0,8,13,5,2] [] Required := by
  refine collision 1 4 9 12 26 ?_
  decide +kernel

theorem step107693 : Forces 14 118 13 [1,3,11,12,0,9,10,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step147136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147137⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147138⟩, True.intro⟩, step147139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147140 : Forces 14 118 14 [1,3,11,0,12,9,10,6,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step147141 : Forces 14 118 14 [1,3,11,13,12,9,10,6,0,8,0,5,2] [] Required := by
  refine collision 3 5 5 8 25 ?_
  decide +kernel

theorem step147142 : Forces 14 118 14 [1,3,11,0,12,9,10,6,13,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step147143 : Forces 14 118 14 [1,3,11,0,12,9,10,6,0,8,13,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step107694 : Forces 14 118 13 [1,3,11,0,12,9,10,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step147140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147141⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147142⟩, True.intro⟩, step147143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107695 : Forces 14 118 13 [1,3,11,0,0,9,10,6,12,8,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b162108)] ?_
  decide +kernel

theorem step107696 : Forces 14 118 13 [1,3,11,0,0,9,10,6,0,8,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step62107 : Forces 14 118 12 [1,3,11,0,0,9,10,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step107692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step107693⟩, step107694⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107695⟩, True.intro⟩, step107696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107697 : Forces 14 118 13 [1,3,0,11,0,9,10,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step107698 : Forces 14 118 13 [1,3,12,11,0,9,10,6,0,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step147144 : Forces 14 118 14 [1,3,0,11,12,9,10,6,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step147145 : Forces 14 118 14 [1,3,13,11,12,9,10,6,0,8,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step147146 : Forces 14 118 14 [1,3,0,11,12,9,10,6,13,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step147147 : Forces 14 118 14 [1,3,0,11,12,9,10,6,0,8,13,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step107699 : Forces 14 118 13 [1,3,0,11,12,9,10,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step147144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147145⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147146⟩, True.intro⟩, step147147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147148 : Forces 14 118 14 [1,3,0,11,0,9,10,6,12,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step147149 : Forces 14 118 14 [1,3,13,11,0,9,10,6,12,8,0,5,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step147150 : Forces 14 118 14 [1,3,0,11,13,9,10,6,12,8,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step147151 : Forces 14 118 14 [1,3,0,11,0,9,10,6,12,8,13,5,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step107700 : Forces 14 118 13 [1,3,0,11,0,9,10,6,12,8,0,5,2] [] Required := by
  refine splitGap ?_ step147148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147149⟩, True.intro⟩, step147150⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107701 : Forces 14 118 13 [1,3,0,11,0,9,10,6,0,8,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step62108 : Forces 14 118 12 [1,3,0,11,0,9,10,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step107697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107698⟩, True.intro⟩, step107699⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107700⟩, True.intro⟩, step107701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107702 : Forces 14 118 13 [1,3,0,0,11,9,10,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step107703 : Forces 14 118 13 [1,3,12,0,11,9,10,6,0,8,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step147152 : Forces 14 118 14 [1,3,0,12,11,9,10,6,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step147153 : Forces 14 118 14 [1,3,13,12,11,9,10,6,0,8,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step147154 : Forces 14 118 14 [1,3,0,12,11,9,10,6,13,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step147155 : Forces 14 118 14 [1,3,0,12,11,9,10,6,0,8,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step107704 : Forces 14 118 13 [1,3,0,12,11,9,10,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step147152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147153⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147154⟩, True.intro⟩, step147155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107705 : Forces 14 118 13 [1,3,0,0,11,9,10,6,12,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step107706 : Forces 14 118 13 [1,3,0,0,11,9,10,6,0,8,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step62109 : Forces 14 118 12 [1,3,0,0,11,9,10,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step107702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107703⟩, step107704⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107705⟩, True.intro⟩, step107706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62110 : Forces 14 118 12 [1,3,0,0,0,9,10,6,11,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step62111 : Forces 14 118 12 [1,3,0,0,0,9,10,6,0,8,11,5,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step32754 : Forces 14 118 11 [1,3,0,0,0,9,10,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step62106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62107⟩, step62108⟩, step62109⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62110⟩, True.intro⟩, step62111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62112 : Forces 14 118 12 [1,3,0,0,0,9,0,6,10,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a49cc44f34518828c2),(2,p 0x1b356a2641cc3cd24418820c2),(2,p 0x356b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step107707 : Forces 14 118 13 [1,3,11,0,0,9,0,6,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e62278c41852082902),(2,p 0xd9ab51320e61e68841842082102),(2,p 0x1ab5911ce61a2108)] ?_
  decide +kernel

theorem step147156 : Forces 14 118 14 [1,3,11,12,0,9,0,6,10,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a9273111ca40c51852882942),(2,p 0xd9ab51320e61e3148),(2,p 0x6ad6447398314a)] ?_
  decide +kernel

theorem step147157 : Forces 14 118 14 [1,3,11,12,13,9,0,6,10,8,0,5,2] [] Required := by
  refine priced 12 [(1,p 0x1b356a1ab48d5a0a94730939439c8)] ?_
  decide +kernel

theorem step147158 : Forces 14 118 14 [1,3,11,12,0,9,13,6,10,8,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x1b2d6a1a2948)] ?_
  decide +kernel

theorem step147159 : Forces 14 118 14 [1,3,11,12,0,9,0,6,10,8,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step107708 : Forces 14 118 13 [1,3,11,12,0,9,0,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step147156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147157⟩, True.intro⟩, step147158⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147160 : Forces 14 118 14 [1,3,11,0,12,9,0,6,10,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step147161 : Forces 14 118 14 [1,3,11,13,12,9,0,6,10,8,0,5,2] [] Required := by
  refine collision 2 4 7 10 24 ?_
  decide +kernel

theorem step185583 : Forces 14 118 18 [1,3,11,0,12,9,13,6,10,8,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185584 : Forces 14 118 18 [1,3,11,17,12,9,13,6,10,8,0,5,2] [] Required := by
  refine collision 3 5 6 9 29 ?_
  decide +kernel

theorem step185585 : Forces 14 118 18 [1,3,11,0,12,9,13,6,10,8,17,5,2] [] Required := by
  refine collision 7 10 10 13 24 ?_
  decide +kernel

theorem step182733 : Forces 14 118 17 [1,3,11,0,12,9,13,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step185583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185584⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176905 : Forces 14 118 16 [1,3,11,0,12,9,13,6,10,8,0,5,2] [] Required := by
  refine advance 7 9 ?_ step182733
  decide +kernel

theorem step166723 : Forces 14 118 15 [1,3,11,0,12,9,13,6,10,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step176905
  decide +kernel

theorem step147162 : Forces 14 118 14 [1,3,11,0,12,9,13,6,10,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step166723
  decide +kernel

theorem step147163 : Forces 14 118 14 [1,3,11,0,12,9,0,6,10,8,13,5,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step107709 : Forces 14 118 13 [1,3,11,0,12,9,0,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step147160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step147161⟩, True.intro⟩, True.intro⟩, step147162⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147163⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107710 : Forces 14 118 13 [1,3,11,0,0,9,12,6,10,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step107711 : Forces 14 118 13 [1,3,11,0,0,9,0,6,10,8,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e62278c41852082902),(2,p 0x1320e61e68841842082102),(2,p 0x111ce61a2108)] ?_
  decide +kernel

theorem step62113 : Forces 14 118 12 [1,3,11,0,0,9,0,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step107707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step107708⟩, step107709⟩, True.intro⟩, step107710⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107712 : Forces 14 118 13 [1,3,0,11,0,9,0,6,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step107713 : Forces 14 118 13 [1,3,12,11,0,9,0,6,10,8,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step107714 : Forces 14 118 13 [1,3,0,11,12,9,0,6,10,8,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step107715 : Forces 14 118 13 [1,3,0,11,0,9,12,6,10,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step107716 : Forces 14 118 13 [1,3,0,11,0,9,0,6,10,8,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step62114 : Forces 14 118 12 [1,3,0,11,0,9,0,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step107712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107713⟩, True.intro⟩, step107714⟩, True.intro⟩, step107715⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107717 : Forces 14 118 13 [1,3,0,0,11,9,0,6,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step107718 : Forces 14 118 13 [1,3,12,0,11,9,0,6,10,8,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step107719 : Forces 14 118 13 [1,3,0,12,11,9,0,6,10,8,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step107720 : Forces 14 118 13 [1,3,0,0,11,9,12,6,10,8,0,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step107721 : Forces 14 118 13 [1,3,0,0,11,9,0,6,10,8,12,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step62115 : Forces 14 118 12 [1,3,0,0,11,9,0,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step107717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107718⟩, step107719⟩, True.intro⟩, True.intro⟩, step107720⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107722 : Forces 14 118 13 [1,3,0,0,0,9,11,6,10,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step107723 : Forces 14 118 13 [1,3,12,0,0,9,11,6,10,8,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step147164 : Forces 14 118 14 [1,3,0,12,0,9,11,6,10,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step147165 : Forces 14 118 14 [1,3,13,12,0,9,11,6,10,8,0,5,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step147166 : Forces 14 118 14 [1,3,0,12,13,9,11,6,10,8,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step147167 : Forces 14 118 14 [1,3,0,12,0,9,11,6,10,8,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step107724 : Forces 14 118 13 [1,3,0,12,0,9,11,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step147164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147165⟩, True.intro⟩, step147166⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147168 : Forces 14 118 14 [1,3,0,0,12,9,11,6,10,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step147169 : Forces 14 118 14 [1,3,13,0,12,9,11,6,10,8,0,5,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step147170 : Forces 14 118 14 [1,3,0,13,12,9,11,6,10,8,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step147171 : Forces 14 118 14 [1,3,0,0,12,9,11,6,10,8,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step107725 : Forces 14 118 13 [1,3,0,0,12,9,11,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step147168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147169⟩, step147170⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107726 : Forces 14 118 13 [1,3,0,0,0,9,11,6,10,8,12,5,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step62116 : Forces 14 118 12 [1,3,0,0,0,9,11,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step107722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107723⟩, step107724⟩, step107725⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62117 : Forces 14 118 12 [1,3,0,0,0,9,0,6,10,8,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step32755 : Forces 14 118 11 [1,3,0,0,0,9,0,6,10,8,0,5,2] [] Required := by
  refine splitGap ?_ step62112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62113⟩, step62114⟩, step62115⟩, True.intro⟩, step62116⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32756 : Forces 14 118 11 [1,3,0,0,0,9,0,6,0,8,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x1729282641cc3cd24418820c2),(1,p 0x1525282239cc34b1c318818c2),(1,p 0x162108)] ?_
  decide +kernel

theorem step17524 : Forces 14 118 10 [1,3,0,0,0,9,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step32750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32751⟩, step32752⟩, step32753⟩, True.intro⟩, step32754⟩, True.intro⟩, step32755⟩, True.intro⟩, step32756⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
