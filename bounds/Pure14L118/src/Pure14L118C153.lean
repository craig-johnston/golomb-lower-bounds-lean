import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13673 : Forces 14 118 10 [1,6,8,0,0,0,0,0,0,4,0,2,3] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa9a278c41852082902),(2,p 0x1b356a2aaa689e68841842082102),(2,p 0x356b269a279a2108)] ?_
  decide +kernel

theorem step13674 : Forces 14 118 10 [1,6,8,9,0,0,0,0,0,4,0,2,3] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b5d54d11ca40c51852882942),(1,p 0x1b356a2aaa689e3148)] ?_
  decide +kernel

theorem step26424 : Forces 14 118 11 [1,6,8,0,9,0,0,0,0,4,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d54c831478c41852082902),(2,p 0xd9ab51555344731468841842082102),(2,p 0x1ab5934d13c63142108)] ?_
  decide +kernel

theorem step26425 : Forces 14 118 11 [1,6,8,10,9,0,0,0,0,4,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x1b356a36baa99062873103186),(2,p 0xd9ab5155534473143188),(2,p 0xd5ac9a689e318a)] ?_
  decide +kernel

theorem step48803 : Forces 14 118 12 [1,6,8,0,9,10,0,0,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step48804 : Forces 14 118 12 [1,6,8,11,9,10,0,0,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step86870 : Forces 14 118 13 [1,6,8,0,9,10,11,0,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step86871 : Forces 14 118 13 [1,6,8,12,9,10,11,0,0,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step132870 : Forces 14 118 14 [1,6,8,0,9,10,11,12,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132871 : Forces 14 118 14 [1,6,8,13,9,10,11,12,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step180723 : Forces 14 118 17 [1,6,8,0,9,10,11,12,13,4,0,2,3] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180724 : Forces 14 118 17 [1,6,8,16,9,10,11,12,13,4,0,2,3] [] Required := by
  refine collision 3 5 7 9 25 ?_
  decide +kernel

theorem step180725 : Forces 14 118 17 [1,6,8,0,9,10,11,12,13,4,16,2,3] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step173724 : Forces 14 118 16 [1,6,8,0,9,10,11,12,13,4,0,2,3] [] Required := by
  refine splitGap ?_ step180723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180724⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160653 : Forces 14 118 15 [1,6,8,0,9,10,11,12,13,4,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173724
  decide +kernel

theorem step132872 : Forces 14 118 14 [1,6,8,0,9,10,11,12,13,4,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160653
  decide +kernel

theorem step132873 : Forces 14 118 14 [1,6,8,0,9,10,11,12,0,4,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step86872 : Forces 14 118 13 [1,6,8,0,9,10,11,12,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step132870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132872⟩, True.intro⟩, step132873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86873 : Forces 14 118 13 [1,6,8,0,9,10,11,0,12,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x1b356a1ab495290710830841468a41852082902)] ?_
  decide +kernel

theorem step86874 : Forces 14 118 13 [1,6,8,0,9,10,11,0,0,4,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step48805 : Forces 14 118 12 [1,6,8,0,9,10,11,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step86870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86871⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86872⟩, step86873⟩, True.intro⟩, step86874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86875 : Forces 14 118 13 [1,6,8,0,9,10,0,11,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step86876 : Forces 14 118 13 [1,6,8,12,9,10,0,11,0,4,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step132874 : Forces 14 118 14 [1,6,8,0,9,10,12,11,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132875 : Forces 14 118 14 [1,6,8,13,9,10,12,11,0,4,0,2,3] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step180726 : Forces 14 118 17 [1,6,8,0,9,10,12,11,13,4,0,2,3] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180727 : Forces 14 118 17 [1,6,8,16,9,10,12,11,13,4,0,2,3] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step180728 : Forces 14 118 17 [1,6,8,0,9,10,12,11,13,4,16,2,3] [] Required := by
  refine collision 5 7 9 12 22 ?_
  decide +kernel

theorem step173725 : Forces 14 118 16 [1,6,8,0,9,10,12,11,13,4,0,2,3] [] Required := by
  refine splitGap ?_ step180726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180727⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160654 : Forces 14 118 15 [1,6,8,0,9,10,12,11,13,4,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173725
  decide +kernel

theorem step132876 : Forces 14 118 14 [1,6,8,0,9,10,12,11,13,4,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160654
  decide +kernel

theorem step132877 : Forces 14 118 14 [1,6,8,0,9,10,12,11,0,4,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step86877 : Forces 14 118 13 [1,6,8,0,9,10,12,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step132874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132875⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132876⟩, True.intro⟩, step132877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86878 : Forces 14 118 13 [1,6,8,0,9,10,0,11,12,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a90730839468a41852082902)] ?_
  decide +kernel

theorem step86879 : Forces 14 118 13 [1,6,8,0,9,10,0,11,0,4,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step48806 : Forces 14 118 12 [1,6,8,0,9,10,0,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step86875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86876⟩, True.intro⟩, True.intro⟩, step86877⟩, True.intro⟩, step86878⟩, True.intro⟩, step86879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48807 : Forces 14 118 12 [1,6,8,0,9,10,0,0,11,4,0,2,3] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step48808 : Forces 14 118 12 [1,6,8,0,9,10,0,0,0,4,11,2,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step26426 : Forces 14 118 11 [1,6,8,0,9,10,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step48803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48804⟩, True.intro⟩, True.intro⟩, step48805⟩, step48806⟩, step48807⟩, True.intro⟩, step48808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26427 : Forces 14 118 11 [1,6,8,0,9,0,10,0,0,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8daa520e44831468a41852082902),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step26428 : Forces 14 118 11 [1,6,8,0,9,0,0,10,0,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8d94941544831468a41852082902),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step26429 : Forces 14 118 11 [1,6,8,0,9,0,0,0,10,4,0,2,3] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step26430 : Forces 14 118 11 [1,6,8,0,9,0,0,0,0,4,10,2,3] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step13675 : Forces 14 118 10 [1,6,8,0,9,0,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step26424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26425⟩, True.intro⟩, step26426⟩, step26427⟩, step26428⟩, step26429⟩, True.intro⟩, step26430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26431 : Forces 14 118 11 [1,6,8,0,0,9,0,0,0,4,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e62278c41852082902),(2,p 0xd9ab51555320e61e68841842082102),(2,p 0x1ab5934d11ce61a2108)] ?_
  decide +kernel

theorem step26432 : Forces 14 118 11 [1,6,8,10,0,9,0,0,0,4,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x1b356a2aaa641cc3c62902946)] ?_
  decide +kernel

theorem step48809 : Forces 14 118 12 [1,6,8,0,10,9,0,0,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step48810 : Forces 14 118 12 [1,6,8,11,10,9,0,0,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step86880 : Forces 14 118 13 [1,6,8,0,10,9,11,0,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step86881 : Forces 14 118 13 [1,6,8,12,10,9,11,0,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step132878 : Forces 14 118 14 [1,6,8,0,10,9,11,12,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132879 : Forces 14 118 14 [1,6,8,13,10,9,11,12,0,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step180729 : Forces 14 118 17 [1,6,8,0,10,9,11,12,13,4,0,2,3] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180730 : Forces 14 118 17 [1,6,8,16,10,9,11,12,13,4,0,2,3] [] Required := by
  refine collision 1 5 6 10 40 ?_
  decide +kernel

theorem step180731 : Forces 14 118 17 [1,6,8,0,10,9,11,12,13,4,16,2,3] [] Required := by
  refine collision 7 9 9 13 25 ?_
  decide +kernel

theorem step173726 : Forces 14 118 16 [1,6,8,0,10,9,11,12,13,4,0,2,3] [] Required := by
  refine splitGap ?_ step180729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180730⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160655 : Forces 14 118 15 [1,6,8,0,10,9,11,12,13,4,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173726
  decide +kernel

theorem step132880 : Forces 14 118 14 [1,6,8,0,10,9,11,12,13,4,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160655
  decide +kernel

theorem step132881 : Forces 14 118 14 [1,6,8,0,10,9,11,12,0,4,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step86882 : Forces 14 118 13 [1,6,8,0,10,9,11,12,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step132878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132879⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132880⟩, True.intro⟩, step132881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132882 : Forces 14 118 14 [1,6,8,0,10,9,11,0,12,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step132883 : Forces 14 118 14 [1,6,8,13,10,9,11,0,12,4,0,2,3] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step184902 : Forces 14 118 18 [1,6,8,0,10,9,11,13,12,4,0,2,3] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184903 : Forces 14 118 18 [1,6,8,17,10,9,11,13,12,4,0,2,3] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step184904 : Forces 14 118 18 [1,6,8,0,10,9,11,13,12,4,17,2,3] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step180732 : Forces 14 118 17 [1,6,8,0,10,9,11,13,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step184902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184903⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173727 : Forces 14 118 16 [1,6,8,0,10,9,11,13,12,4,0,2,3] [] Required := by
  refine advance 8 10 ?_ step180732
  decide +kernel

theorem step160656 : Forces 14 118 15 [1,6,8,0,10,9,11,13,12,4,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173727
  decide +kernel

theorem step132884 : Forces 14 118 14 [1,6,8,0,10,9,11,13,12,4,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160656
  decide +kernel

theorem step132885 : Forces 14 118 14 [1,6,8,0,10,9,11,0,12,4,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step86883 : Forces 14 118 13 [1,6,8,0,10,9,11,0,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step132882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132883⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132884⟩, True.intro⟩, True.intro⟩, step132885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86884 : Forces 14 118 13 [1,6,8,0,10,9,11,0,0,4,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step48811 : Forces 14 118 12 [1,6,8,0,10,9,11,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step86880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86881⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86882⟩, step86883⟩, True.intro⟩, step86884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86885 : Forces 14 118 13 [1,6,8,0,10,9,0,11,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step86886 : Forces 14 118 13 [1,6,8,12,10,9,0,11,0,4,0,2,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step132886 : Forces 14 118 14 [1,6,8,0,10,9,12,11,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132887 : Forces 14 118 14 [1,6,8,13,10,9,12,11,0,4,0,2,3] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step180733 : Forces 14 118 17 [1,6,8,0,10,9,12,11,13,4,0,2,3] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180734 : Forces 14 118 17 [1,6,8,16,10,9,12,11,13,4,0,2,3] [] Required := by
  refine collision 2 4 7 9 24 ?_
  decide +kernel

theorem step180735 : Forces 14 118 17 [1,6,8,0,10,9,12,11,13,4,16,2,3] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step173728 : Forces 14 118 16 [1,6,8,0,10,9,12,11,13,4,0,2,3] [] Required := by
  refine splitGap ?_ step180733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180734⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160657 : Forces 14 118 15 [1,6,8,0,10,9,12,11,13,4,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173728
  decide +kernel

theorem step132888 : Forces 14 118 14 [1,6,8,0,10,9,12,11,13,4,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160657
  decide +kernel

theorem step132889 : Forces 14 118 14 [1,6,8,0,10,9,12,11,0,4,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step86887 : Forces 14 118 13 [1,6,8,0,10,9,12,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step132886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132887⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132888⟩, True.intro⟩, step132889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132890 : Forces 14 118 14 [1,6,8,0,10,9,0,11,12,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step132891 : Forces 14 118 14 [1,6,8,13,10,9,0,11,12,4,0,2,3] [] Required := by
  refine collision 1 4 7 10 27 ?_
  decide +kernel

theorem step184905 : Forces 14 118 18 [1,6,8,0,10,9,13,11,12,4,0,2,3] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184906 : Forces 14 118 18 [1,6,8,17,10,9,13,11,12,4,0,2,3] [] Required := by
  refine collision 3 5 7 10 27 ?_
  decide +kernel

theorem step184907 : Forces 14 118 18 [1,6,8,0,10,9,13,11,12,4,17,2,3] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step180736 : Forces 14 118 17 [1,6,8,0,10,9,13,11,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step184905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184906⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184907⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173729 : Forces 14 118 16 [1,6,8,0,10,9,13,11,12,4,0,2,3] [] Required := by
  refine advance 8 10 ?_ step180736
  decide +kernel

theorem step160658 : Forces 14 118 15 [1,6,8,0,10,9,13,11,12,4,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173729
  decide +kernel

theorem step132892 : Forces 14 118 14 [1,6,8,0,10,9,13,11,12,4,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160658
  decide +kernel

theorem step132893 : Forces 14 118 14 [1,6,8,0,10,9,0,11,12,4,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step86888 : Forces 14 118 13 [1,6,8,0,10,9,0,11,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step132890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132891⟩, True.intro⟩, True.intro⟩, step132892⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86889 : Forces 14 118 13 [1,6,8,0,10,9,0,11,0,4,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step48812 : Forces 14 118 12 [1,6,8,0,10,9,0,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step86885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86886⟩, True.intro⟩, True.intro⟩, step86887⟩, True.intro⟩, step86888⟩, True.intro⟩, step86889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48813 : Forces 14 118 12 [1,6,8,0,10,9,0,0,11,4,0,2,3] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step48814 : Forces 14 118 12 [1,6,8,0,10,9,0,0,0,4,11,2,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step26433 : Forces 14 118 11 [1,6,8,0,10,9,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step48809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48810⟩, True.intro⟩, True.intro⟩, step48811⟩, step48812⟩, step48813⟩, True.intro⟩, step48814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48815 : Forces 14 118 12 [1,6,8,0,0,9,10,0,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step48816 : Forces 14 118 12 [1,6,8,11,0,9,10,0,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step86890 : Forces 14 118 13 [1,6,8,0,11,9,10,0,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step86891 : Forces 14 118 13 [1,6,8,12,11,9,10,0,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step132894 : Forces 14 118 14 [1,6,8,0,11,9,10,12,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132895 : Forces 14 118 14 [1,6,8,13,11,9,10,12,0,4,0,2,3] [] Required := by
  refine priced 9998 [(444,p 0x6cd5a8d96940a49c4a4c),(223,p 0x6cd5a8b94940a49c4a4c),(666,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step180737 : Forces 14 118 17 [1,6,8,0,11,9,10,12,13,4,0,2,3] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180738 : Forces 14 118 17 [1,6,8,16,11,9,10,12,13,4,0,2,3] [] Required := by
  refine collision 2 5 6 9 35 ?_
  decide +kernel

theorem step180739 : Forces 14 118 17 [1,6,8,0,11,9,10,12,13,4,16,2,3] [] Required := by
  refine collision 7 9 9 13 25 ?_
  decide +kernel

theorem step173730 : Forces 14 118 16 [1,6,8,0,11,9,10,12,13,4,0,2,3] [] Required := by
  refine splitGap ?_ step180737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180738⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160659 : Forces 14 118 15 [1,6,8,0,11,9,10,12,13,4,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173730
  decide +kernel

theorem step132896 : Forces 14 118 14 [1,6,8,0,11,9,10,12,13,4,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160659
  decide +kernel

theorem step132897 : Forces 14 118 14 [1,6,8,0,11,9,10,12,0,4,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step86892 : Forces 14 118 13 [1,6,8,0,11,9,10,12,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step132894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132895⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132896⟩, True.intro⟩, step132897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step132898 : Forces 14 118 14 [1,6,8,0,11,9,10,0,12,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step132899 : Forces 14 118 14 [1,6,8,13,11,9,10,0,12,4,0,2,3] [] Required := by
  refine priced 5001 [(128,p 0x1b356a1ab49b29071483094144208),(385,p 0xd9ab50d5a4a928389418420a)] ?_
  decide +kernel

theorem step184908 : Forces 14 118 18 [1,6,8,0,11,9,10,13,12,4,0,2,3] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184909 : Forces 14 118 18 [1,6,8,17,11,9,10,13,12,4,0,2,3] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step184910 : Forces 14 118 18 [1,6,8,0,11,9,10,13,12,4,17,2,3] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step180740 : Forces 14 118 17 [1,6,8,0,11,9,10,13,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step184908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184909⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173731 : Forces 14 118 16 [1,6,8,0,11,9,10,13,12,4,0,2,3] [] Required := by
  refine advance 8 10 ?_ step180740
  decide +kernel

theorem step160660 : Forces 14 118 15 [1,6,8,0,11,9,10,13,12,4,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173731
  decide +kernel

theorem step132900 : Forces 14 118 14 [1,6,8,0,11,9,10,13,12,4,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160660
  decide +kernel

theorem step132901 : Forces 14 118 14 [1,6,8,0,11,9,10,0,12,4,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step86893 : Forces 14 118 13 [1,6,8,0,11,9,10,0,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step132898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132899⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132900⟩, True.intro⟩, True.intro⟩, step132901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86894 : Forces 14 118 13 [1,6,8,0,11,9,10,0,0,4,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step48817 : Forces 14 118 12 [1,6,8,0,11,9,10,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step86890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86891⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86892⟩, step86893⟩, True.intro⟩, step86894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86895 : Forces 14 118 13 [1,6,8,0,0,9,10,11,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step86896 : Forces 14 118 13 [1,6,8,12,0,9,10,11,0,4,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e3c62902946)] ?_
  decide +kernel

theorem step86897 : Forces 14 118 13 [1,6,8,0,12,9,10,11,0,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step132902 : Forces 14 118 14 [1,6,8,0,0,9,10,11,12,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step132903 : Forces 14 118 14 [1,6,8,13,0,9,10,11,12,4,0,2,3] [] Required := by
  refine collision 1 4 7 10 27 ?_
  decide +kernel

theorem step184911 : Forces 14 118 18 [1,6,8,0,13,9,10,11,12,4,0,2,3] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184912 : Forces 14 118 18 [1,6,8,17,13,9,10,11,12,4,0,2,3] [] Required := by
  refine collision 3 5 5 8 30 ?_
  decide +kernel

theorem step184913 : Forces 14 118 18 [1,6,8,0,13,9,10,11,12,4,17,2,3] [] Required := by
  refine collision 4 6 10 13 22 ?_
  decide +kernel

theorem step180741 : Forces 14 118 17 [1,6,8,0,13,9,10,11,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step184911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184912⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173732 : Forces 14 118 16 [1,6,8,0,13,9,10,11,12,4,0,2,3] [] Required := by
  refine advance 8 10 ?_ step180741
  decide +kernel

theorem step160661 : Forces 14 118 15 [1,6,8,0,13,9,10,11,12,4,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173732
  decide +kernel

theorem step132904 : Forces 14 118 14 [1,6,8,0,13,9,10,11,12,4,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160661
  decide +kernel

theorem step132905 : Forces 14 118 14 [1,6,8,0,0,9,10,11,12,4,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step86898 : Forces 14 118 13 [1,6,8,0,0,9,10,11,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step132902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132903⟩, step132904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86899 : Forces 14 118 13 [1,6,8,0,0,9,10,11,0,4,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step48818 : Forces 14 118 12 [1,6,8,0,0,9,10,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step86895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86896⟩, step86897⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86898⟩, True.intro⟩, step86899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48819 : Forces 14 118 12 [1,6,8,0,0,9,10,0,11,4,0,2,3] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step48820 : Forces 14 118 12 [1,6,8,0,0,9,10,0,0,4,11,2,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step26434 : Forces 14 118 11 [1,6,8,0,0,9,10,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step48815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48816⟩, step48817⟩, True.intro⟩, True.intro⟩, step48818⟩, step48819⟩, True.intro⟩, step48820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48821 : Forces 14 118 12 [1,6,8,0,0,9,0,10,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step48822 : Forces 14 118 12 [1,6,8,11,0,9,0,10,0,4,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0xd9ab51529282641cc3462902946),(1666,p 0x12948739c294a)] ?_
  decide +kernel

theorem step86900 : Forces 14 118 13 [1,6,8,0,11,9,0,10,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step86901 : Forces 14 118 13 [1,6,8,12,11,9,0,10,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step132906 : Forces 14 118 14 [1,6,8,0,11,9,12,10,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132907 : Forces 14 118 14 [1,6,8,13,11,9,12,10,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step180742 : Forces 14 118 17 [1,6,8,0,11,9,12,10,13,4,0,2,3] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180743 : Forces 14 118 17 [1,6,8,16,11,9,12,10,13,4,0,2,3] [] Required := by
  refine collision 3 5 7 10 27 ?_
  decide +kernel

theorem step180744 : Forces 14 118 17 [1,6,8,0,11,9,12,10,13,4,16,2,3] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step173733 : Forces 14 118 16 [1,6,8,0,11,9,12,10,13,4,0,2,3] [] Required := by
  refine splitGap ?_ step180742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180743⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160662 : Forces 14 118 15 [1,6,8,0,11,9,12,10,13,4,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173733
  decide +kernel

theorem step132908 : Forces 14 118 14 [1,6,8,0,11,9,12,10,13,4,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160662
  decide +kernel

theorem step132909 : Forces 14 118 14 [1,6,8,0,11,9,12,10,0,4,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step86902 : Forces 14 118 13 [1,6,8,0,11,9,12,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step132906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132907⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132908⟩, True.intro⟩, step132909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86903 : Forces 14 118 13 [1,6,8,0,11,9,0,10,12,4,0,2,3] [] Required := by
  refine priced 23 [(1,p 0x1b356a1ab48d5a0a94730839478c41862083102),(1,p 0x1b356a1ab48c5a0a94730839468c41852082902)] ?_
  decide +kernel

theorem step86904 : Forces 14 118 13 [1,6,8,0,11,9,0,10,0,4,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step48823 : Forces 14 118 12 [1,6,8,0,11,9,0,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step86900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86901⟩, True.intro⟩, True.intro⟩, step86902⟩, True.intro⟩, step86903⟩, True.intro⟩, step86904⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86905 : Forces 14 118 13 [1,6,8,0,0,9,11,10,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step86906 : Forces 14 118 13 [1,6,8,12,0,9,11,10,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step86907 : Forces 14 118 13 [1,6,8,0,12,9,11,10,0,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step132910 : Forces 14 118 14 [1,6,8,0,0,9,11,10,12,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682278c41852082902),(2,p 0x1b356a1e68841842082102),(2,p 0x356b1a2108)] ?_
  decide +kernel

theorem step132911 : Forces 14 118 14 [1,6,8,13,0,9,11,10,12,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step132912 : Forces 14 118 14 [1,6,8,0,13,9,11,10,12,4,0,2,3] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step132913 : Forces 14 118 14 [1,6,8,0,0,9,11,10,12,4,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step86908 : Forces 14 118 13 [1,6,8,0,0,9,11,10,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step132910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132911⟩, step132912⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86909 : Forces 14 118 13 [1,6,8,0,0,9,11,10,0,4,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step48824 : Forces 14 118 12 [1,6,8,0,0,9,11,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step86905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86906⟩, step86907⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86908⟩, True.intro⟩, step86909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48825 : Forces 14 118 12 [1,6,8,0,0,9,0,10,11,4,0,2,3] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step48826 : Forces 14 118 12 [1,6,8,0,0,9,0,10,0,4,11,2,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step26435 : Forces 14 118 11 [1,6,8,0,0,9,0,10,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step48821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48822⟩, step48823⟩, True.intro⟩, step48824⟩, True.intro⟩, step48825⟩, True.intro⟩, step48826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26436 : Forces 14 118 11 [1,6,8,0,0,9,0,0,10,4,0,2,3] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step26437 : Forces 14 118 11 [1,6,8,0,0,9,0,0,0,4,10,2,3] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step13676 : Forces 14 118 10 [1,6,8,0,0,9,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step26431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26432⟩, step26433⟩, True.intro⟩, step26434⟩, step26435⟩, step26436⟩, True.intro⟩, step26437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26438 : Forces 14 118 11 [1,6,8,0,0,0,9,0,0,4,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c9a278c41852082902),(2,p 0xd9ab51554941c89e68841842082102),(2,p 0x1ab5934c841c79a2108)] ?_
  decide +kernel

theorem step26439 : Forces 14 118 11 [1,6,8,10,0,0,9,0,0,4,0,2,3] [] Required := by
  refine priced 8 [(1,p 0x6cd5a8caa520e44f18a40a51852882942)] ?_
  decide +kernel

theorem step48827 : Forces 14 118 12 [1,6,8,0,10,0,9,0,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step48828 : Forces 14 118 12 [1,6,8,11,10,0,9,0,0,4,0,2,3] [] Required := by
  refine priced 10002 [(9,p 0x366ad46db2d072a518a1cc40c61863083182),(32,p 0x366ad46d92d072a518a1cc40c61863083182),(21,p 0x1b356a36c96839528c50e620630c3184),(9,p 0x1b356a36c94839520c50e620630c3184),(22,p 0x1b356a36b94839520c50e620630c3184),(9,p 0x1b356a36b94839320c50e620630c3184),(459,p 0xd9ab51b5ca41c99062873103186),(22,p 0xd9ab51b54a41c99062873103186),(9,p 0xd9ab51b54a41c99062863103186),(70,p 0x6cd5a8baa520e4483143188),(168,p 0x6cd5a8aaa4a0e4473143188),(69,p 0x366ad4555250722398a),(343,p 0x366ad4555210722398a),(57,p 0x1521081e318a)] ?_
  decide +kernel

theorem step86910 : Forces 14 118 13 [1,6,8,0,10,11,9,0,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step86911 : Forces 14 118 13 [1,6,8,12,10,11,9,0,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step86912 : Forces 14 118 13 [1,6,8,0,10,11,9,12,0,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step86913 : Forces 14 118 13 [1,6,8,0,10,11,9,0,12,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x1b356a1ab495290710830841468a41852082902)] ?_
  decide +kernel

theorem step86914 : Forces 14 118 13 [1,6,8,0,10,11,9,0,0,4,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step48829 : Forces 14 118 12 [1,6,8,0,10,11,9,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step86910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86911⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86912⟩, step86913⟩, True.intro⟩, step86914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48830 : Forces 14 118 12 [1,6,8,0,10,0,9,11,0,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e44831468a41852082902)] ?_
  decide +kernel

theorem step48831 : Forces 14 118 12 [1,6,8,0,10,0,9,0,11,4,0,2,3] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step48832 : Forces 14 118 12 [1,6,8,0,10,0,9,0,0,4,11,2,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step26440 : Forces 14 118 11 [1,6,8,0,10,0,9,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step48827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48828⟩, True.intro⟩, step48829⟩, True.intro⟩, step48830⟩, step48831⟩, True.intro⟩, step48832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48833 : Forces 14 118 12 [1,6,8,0,0,10,9,0,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e25062278c41852082902),(2,p 0x6cd5a8aaa4a0e21061e68841842082102),(2,p 0x6ad64d321071a2108)] ?_
  decide +kernel

theorem step48834 : Forces 14 118 12 [1,6,8,11,0,10,9,0,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step86915 : Forces 14 118 13 [1,6,8,0,11,10,9,0,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step86916 : Forces 14 118 13 [1,6,8,12,11,10,9,0,0,4,0,2,3] [] Required := by
  refine priced 10002 [(9,p 0x1b356a36d96838a418520a),(53,p 0x1b356a36c96838a418520a),(9,p 0x1b356a36c94838a418420a),(22,p 0x1b356a36b94838a418420a),(468,p 0x1b356a36b948389418420a),(31,p 0x1b356a36a948389418420a),(70,p 0x1b356a2ea948388418420a),(237,p 0xd9ab51554941c420c),(343,p 0xd9ab51554841c420c),(57,p 0x2a4210)] ?_
  decide +kernel

theorem step86917 : Forces 14 118 13 [1,6,8,0,11,10,9,12,0,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step132914 : Forces 14 118 14 [1,6,8,0,11,10,9,0,12,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step132915 : Forces 14 118 14 [1,6,8,13,11,10,9,0,12,4,0,2,3] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step184914 : Forces 14 118 18 [1,6,8,0,11,10,9,13,12,4,0,2,3] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step184915 : Forces 14 118 18 [1,6,8,17,11,10,9,13,12,4,0,2,3] [] Required := by
  refine collision 2 4 7 9 25 ?_
  decide +kernel

theorem step184916 : Forces 14 118 18 [1,6,8,0,11,10,9,13,12,4,17,2,3] [] Required := by
  refine collision 6 8 10 13 22 ?_
  decide +kernel

theorem step180745 : Forces 14 118 17 [1,6,8,0,11,10,9,13,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step184914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184915⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173734 : Forces 14 118 16 [1,6,8,0,11,10,9,13,12,4,0,2,3] [] Required := by
  refine advance 8 10 ?_ step180745
  decide +kernel

theorem step160663 : Forces 14 118 15 [1,6,8,0,11,10,9,13,12,4,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173734
  decide +kernel

theorem step132916 : Forces 14 118 14 [1,6,8,0,11,10,9,13,12,4,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160663
  decide +kernel

theorem step132917 : Forces 14 118 14 [1,6,8,0,11,10,9,0,12,4,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step86918 : Forces 14 118 13 [1,6,8,0,11,10,9,0,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step132914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132915⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132916⟩, True.intro⟩, True.intro⟩, step132917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86919 : Forces 14 118 13 [1,6,8,0,11,10,9,0,0,4,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step48835 : Forces 14 118 12 [1,6,8,0,11,10,9,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step86915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86916⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86917⟩, step86918⟩, True.intro⟩, step86919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86920 : Forces 14 118 13 [1,6,8,0,0,10,9,11,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step86921 : Forces 14 118 13 [1,6,8,12,0,10,9,11,0,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step132918 : Forces 14 118 14 [1,6,8,0,12,10,9,11,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132919 : Forces 14 118 14 [1,6,8,13,12,10,9,11,0,4,0,2,3] [] Required := by
  refine priced 9998 [(444,p 0x6cd5a8d96940a49c4a4c),(223,p 0x6cd5a8b94940a49c4a4c),(666,p 0x366ad454a4a04a4e)] ?_
  decide +kernel

theorem step180746 : Forces 14 118 17 [1,6,8,0,12,10,9,11,13,4,0,2,3] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180747 : Forces 14 118 17 [1,6,8,16,12,10,9,11,13,4,0,2,3] [] Required := by
  refine collision 3 5 7 10 28 ?_
  decide +kernel

theorem step180748 : Forces 14 118 17 [1,6,8,0,12,10,9,11,13,4,16,2,3] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step173735 : Forces 14 118 16 [1,6,8,0,12,10,9,11,13,4,0,2,3] [] Required := by
  refine splitGap ?_ step180746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180747⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step160664 : Forces 14 118 15 [1,6,8,0,12,10,9,11,13,4,0,2,3] [] Required := by
  refine advance 0 3 ?_ step173735
  decide +kernel

theorem step132920 : Forces 14 118 14 [1,6,8,0,12,10,9,11,13,4,0,2,3] [] Required := by
  refine advance 1 3 ?_ step160664
  decide +kernel

theorem step132921 : Forces 14 118 14 [1,6,8,0,12,10,9,11,0,4,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step86922 : Forces 14 118 13 [1,6,8,0,12,10,9,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step132918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132919⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132920⟩, True.intro⟩, step132921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86923 : Forces 14 118 13 [1,6,8,0,0,10,9,11,12,4,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x1b356a1e58841842082102),(1666,p 0x162108)] ?_
  decide +kernel

theorem step86924 : Forces 14 118 13 [1,6,8,0,0,10,9,11,0,4,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step48836 : Forces 14 118 12 [1,6,8,0,0,10,9,11,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step86920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86921⟩, step86922⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86923⟩, True.intro⟩, step86924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48837 : Forces 14 118 12 [1,6,8,0,0,10,9,0,11,4,0,2,3] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step48838 : Forces 14 118 12 [1,6,8,0,0,10,9,0,0,4,11,2,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step26441 : Forces 14 118 11 [1,6,8,0,0,10,9,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step48833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48834⟩, step48835⟩, True.intro⟩, True.intro⟩, step48836⟩, step48837⟩, True.intro⟩, step48838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26442 : Forces 14 118 11 [1,6,8,0,0,0,9,10,0,4,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x6cd5a8a94940a49c89e58a41842082102),(1666,p 0x1a294a)] ?_
  decide +kernel

theorem step26443 : Forces 14 118 11 [1,6,8,0,0,0,9,0,10,4,0,2,3] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step26444 : Forces 14 118 11 [1,6,8,0,0,0,9,0,0,4,10,2,3] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step13677 : Forces 14 118 10 [1,6,8,0,0,0,9,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step26438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26439⟩, step26440⟩, step26441⟩, True.intro⟩, step26442⟩, step26443⟩, True.intro⟩, step26444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26445 : Forces 14 118 11 [1,6,8,0,0,0,0,9,0,4,0,2,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a278c41852082902),(2,p 0xd9ab51529282689e68841842082102),(2,p 0x1ab59325282279a2108)] ?_
  decide +kernel

theorem step26446 : Forces 14 118 11 [1,6,8,10,0,0,0,9,0,4,0,2,3] [] Required := by
  refine priced 10000 [(455,p 0x6cd5a8a94941544f18a40a51852882942),(454,p 0x6cd5a8a94941344d14a40a51852882942),(909,p 0x1b316a2a52504d13452902946)] ?_
  decide +kernel

theorem step48839 : Forces 14 118 12 [1,6,8,0,10,0,0,9,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step48840 : Forces 14 118 12 [1,6,8,11,10,0,0,9,0,4,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a9494134473143188)] ?_
  decide +kernel

theorem step86925 : Forces 14 118 13 [1,6,8,0,10,11,0,9,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step86926 : Forces 14 118 13 [1,6,8,12,10,11,0,9,0,4,0,2,3] [] Required := by
  refine priced 10002 [(208,p 0x6cd5a8d9a941528e612728839039c6),(209,p 0x366ad46cd4a0a92730839439c8),(833,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step86927 : Forces 14 118 13 [1,6,8,0,10,11,12,9,0,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step86928 : Forces 14 118 13 [1,6,8,0,10,11,0,9,12,4,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step86929 : Forces 14 118 13 [1,6,8,0,10,11,0,9,0,4,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step48841 : Forces 14 118 12 [1,6,8,0,10,11,0,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step86925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86926⟩, True.intro⟩, True.intro⟩, step86927⟩, True.intro⟩, step86928⟩, True.intro⟩, step86929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48842 : Forces 14 118 12 [1,6,8,0,10,0,11,9,0,4,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e44831468a41852082902)] ?_
  decide +kernel

theorem step48843 : Forces 14 118 12 [1,6,8,0,10,0,0,9,11,4,0,2,3] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step48844 : Forces 14 118 12 [1,6,8,0,10,0,0,9,0,4,11,2,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step26447 : Forces 14 118 11 [1,6,8,0,10,0,0,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step48839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48840⟩, True.intro⟩, step48841⟩, step48842⟩, True.intro⟩, step48843⟩, True.intro⟩, step48844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48845 : Forces 14 118 12 [1,6,8,0,0,10,0,9,0,4,0,2,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step48846 : Forces 14 118 12 [1,6,8,11,0,10,0,9,0,4,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0xd9ab51529282641cc3462902946),(1666,p 0x12948739c294a)] ?_
  decide +kernel

theorem step86930 : Forces 14 118 13 [1,6,8,0,11,10,0,9,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step86931 : Forces 14 118 13 [1,6,8,12,11,10,0,9,0,4,0,2,3] [] Required := by
  refine priced 10002 [(208,p 0x6cd5a8d9a941528e612728839039c6),(209,p 0x366ad46cd4a0a92730839439c8),(833,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step86932 : Forces 14 118 13 [1,6,8,0,11,10,12,9,0,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step86933 : Forces 14 118 13 [1,6,8,0,11,10,0,9,12,4,0,2,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step86934 : Forces 14 118 13 [1,6,8,0,11,10,0,9,0,4,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step48847 : Forces 14 118 12 [1,6,8,0,11,10,0,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step86930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86931⟩, True.intro⟩, True.intro⟩, step86932⟩, True.intro⟩, step86933⟩, True.intro⟩, step86934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86935 : Forces 14 118 13 [1,6,8,0,0,10,11,9,0,4,0,2,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step86936 : Forces 14 118 13 [1,6,8,12,0,10,11,9,0,4,0,2,3] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step132922 : Forces 14 118 14 [1,6,8,0,12,10,11,9,0,4,0,2,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step132923 : Forces 14 118 14 [1,6,8,13,12,10,11,9,0,4,0,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step132924 : Forces 14 118 14 [1,6,8,0,12,10,11,9,13,4,0,2,3] [] Required := by
  refine collision 4 6 7 9 22 ?_
  decide +kernel

theorem step132925 : Forces 14 118 14 [1,6,8,0,12,10,11,9,0,4,13,2,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step86937 : Forces 14 118 13 [1,6,8,0,12,10,11,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step132922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step132923⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step132924⟩, True.intro⟩, step132925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86938 : Forces 14 118 13 [1,6,8,0,0,10,11,9,12,4,0,2,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step86939 : Forces 14 118 13 [1,6,8,0,0,10,11,9,0,4,12,2,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step48848 : Forces 14 118 12 [1,6,8,0,0,10,11,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step86935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step86936⟩, step86937⟩, True.intro⟩, True.intro⟩, True.intro⟩, step86938⟩, True.intro⟩, step86939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48849 : Forces 14 118 12 [1,6,8,0,0,10,0,9,11,4,0,2,3] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step48850 : Forces 14 118 12 [1,6,8,0,0,10,0,9,0,4,11,2,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step26448 : Forces 14 118 11 [1,6,8,0,0,10,0,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step48845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48846⟩, step48847⟩, True.intro⟩, step48848⟩, True.intro⟩, step48849⟩, True.intro⟩, step48850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26449 : Forces 14 118 11 [1,6,8,0,0,0,10,9,0,4,0,2,3] [] Required := by
  refine priced 10002 [(1667,p 0x6cd5a8a94940a49c89e58a41842082102),(1666,p 0x1a294a)] ?_
  decide +kernel

theorem step26450 : Forces 14 118 11 [1,6,8,0,0,0,0,9,10,4,0,2,3] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step26451 : Forces 14 118 11 [1,6,8,0,0,0,0,9,0,4,10,2,3] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step13678 : Forces 14 118 10 [1,6,8,0,0,0,0,9,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step26445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26446⟩, step26447⟩, step26448⟩, step26449⟩, True.intro⟩, step26450⟩, True.intro⟩, step26451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13679 : Forces 14 118 10 [1,6,8,0,0,0,0,0,9,4,0,2,3] [] Required := by
  refine priced 9998 [(690,p 0xd9ab50d5a4baa9a278c41852082902),(344,p 0xd9ab50d5a4aaa99e68a41842082102),(173,p 0x2679a294a)] ?_
  decide +kernel

theorem step13680 : Forces 14 118 10 [1,6,8,0,0,0,0,0,0,4,9,2,3] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step6484 : Forces 14 118 9 [1,6,8,0,0,0,0,0,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step13673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13674⟩, step13675⟩, step13676⟩, step13677⟩, step13678⟩, step13679⟩, True.intro⟩, step13680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6485 : Forces 14 118 9 [1,6,0,8,0,0,0,0,0,4,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x1b356a36baa9a2394834518828c2),(1,p 0x1b356a2aaa689e314824418820c2)] ?_
  decide +kernel

end Pure14L118
