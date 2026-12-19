import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32918 : Forces 14 118 11 [1,3,0,0,0,8,0,0,6,9,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4baa49cc44f34518828c2),(2,p 0x6cd5a8aa641cc3cd24418820c2),(2,p 0xd5ac9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step32919 : Forces 14 118 11 [1,3,10,0,0,8,0,0,6,9,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x16b5911ce7162108)] ?_
  decide +kernel

theorem step62628 : Forces 14 118 12 [1,3,0,10,0,8,0,0,6,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e622394834518828c2),(2,p 0x366ad455320e61e314824418820c2),(2,p 0x1ab593447398314a1c318818c2)] ?_
  decide +kernel

theorem step62629 : Forces 14 118 12 [1,3,11,10,0,8,0,0,6,9,0,5,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step62630 : Forces 14 118 12 [1,3,0,10,11,8,0,0,6,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step108651 : Forces 14 118 13 [1,3,0,10,0,8,11,0,6,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step108652 : Forces 14 118 13 [1,3,12,10,0,8,11,0,6,9,0,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step147851 : Forces 14 118 14 [1,3,0,10,12,8,11,0,6,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step147852 : Forces 14 118 14 [1,3,13,10,12,8,11,0,6,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step147853 : Forces 14 118 14 [1,3,0,10,12,8,11,13,6,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step147854 : Forces 14 118 14 [1,3,0,10,12,8,11,0,6,9,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step108653 : Forces 14 118 13 [1,3,0,10,12,8,11,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step147851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147852⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147853⟩, True.intro⟩, True.intro⟩, step147854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147855 : Forces 14 118 14 [1,3,0,10,0,8,11,12,6,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step147856 : Forces 14 118 14 [1,3,13,10,0,8,11,12,6,9,0,5,2] [] Required := by
  refine collision 0 4 7 10 27 ?_
  decide +kernel

theorem step147857 : Forces 14 118 14 [1,3,0,10,13,8,11,12,6,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step147858 : Forces 14 118 14 [1,3,0,10,0,8,11,12,6,9,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step108654 : Forces 14 118 13 [1,3,0,10,0,8,11,12,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step147855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147856⟩, True.intro⟩, step147857⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108655 : Forces 14 118 13 [1,3,0,10,0,8,11,0,6,9,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step62631 : Forces 14 118 12 [1,3,0,10,0,8,11,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step108651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108652⟩, True.intro⟩, step108653⟩, True.intro⟩, True.intro⟩, step108654⟩, True.intro⟩, True.intro⟩, step108655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108656 : Forces 14 118 13 [1,3,0,10,0,8,0,11,6,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step108657 : Forces 14 118 13 [1,3,12,10,0,8,0,11,6,9,0,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step108658 : Forces 14 118 13 [1,3,0,10,12,8,0,11,6,9,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step147859 : Forces 14 118 14 [1,3,0,10,0,8,12,11,6,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step147860 : Forces 14 118 14 [1,3,13,10,0,8,12,11,6,9,0,5,2] [] Required := by
  refine collision 1 4 7 10 26 ?_
  decide +kernel

theorem step147861 : Forces 14 118 14 [1,3,0,10,13,8,12,11,6,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step147862 : Forces 14 118 14 [1,3,0,10,0,8,12,11,6,9,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step108659 : Forces 14 118 13 [1,3,0,10,0,8,12,11,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step147859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147860⟩, True.intro⟩, step147861⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108660 : Forces 14 118 13 [1,3,0,10,0,8,0,11,6,9,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step62632 : Forces 14 118 12 [1,3,0,10,0,8,0,11,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step108656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108657⟩, True.intro⟩, step108658⟩, True.intro⟩, step108659⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62633 : Forces 14 118 12 [1,3,0,10,0,8,0,0,6,9,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step32920 : Forces 14 118 11 [1,3,0,10,0,8,0,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step62628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62629⟩, True.intro⟩, step62630⟩, True.intro⟩, step62631⟩, step62632⟩, True.intro⟩, True.intro⟩, step62633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62634 : Forces 14 118 12 [1,3,0,0,10,8,0,0,6,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step62635 : Forces 14 118 12 [1,3,11,0,10,8,0,0,6,9,0,5,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step62636 : Forces 14 118 12 [1,3,0,11,10,8,0,0,6,9,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step108661 : Forces 14 118 13 [1,3,0,0,10,8,11,0,6,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step108662 : Forces 14 118 13 [1,3,12,0,10,8,11,0,6,9,0,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step147863 : Forces 14 118 14 [1,3,0,12,10,8,11,0,6,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step147864 : Forces 14 118 14 [1,3,13,12,10,8,11,0,6,9,0,5,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step147865 : Forces 14 118 14 [1,3,0,12,10,8,11,13,6,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step147866 : Forces 14 118 14 [1,3,0,12,10,8,11,0,6,9,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step108663 : Forces 14 118 13 [1,3,0,12,10,8,11,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step147863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147864⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147865⟩, True.intro⟩, True.intro⟩, step147866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108664 : Forces 14 118 13 [1,3,0,0,10,8,11,12,6,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step108665 : Forces 14 118 13 [1,3,0,0,10,8,11,0,6,9,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step62637 : Forces 14 118 12 [1,3,0,0,10,8,11,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step108661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108662⟩, step108663⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108664⟩, True.intro⟩, True.intro⟩, step108665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62638 : Forces 14 118 12 [1,3,0,0,10,8,0,11,6,9,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41528e612728f34618830c2),(370,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step62639 : Forces 14 118 12 [1,3,0,0,10,8,0,0,6,9,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step32921 : Forces 14 118 11 [1,3,0,0,10,8,0,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step62634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62635⟩, step62636⟩, True.intro⟩, True.intro⟩, step62637⟩, step62638⟩, True.intro⟩, True.intro⟩, step62639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62640 : Forces 14 118 12 [1,3,0,0,0,8,10,0,6,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step62641 : Forces 14 118 12 [1,3,11,0,0,8,10,0,6,9,0,5,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step108666 : Forces 14 118 13 [1,3,0,11,0,8,10,0,6,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250622394834518828c2),(2,p 0x1b356a2a4a0e21061e314824418820c2),(2,p 0x6ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step108667 : Forces 14 118 13 [1,3,12,11,0,8,10,0,6,9,0,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step147867 : Forces 14 118 14 [1,3,0,11,12,8,10,0,6,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step147868 : Forces 14 118 14 [1,3,13,11,12,8,10,0,6,9,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a)] ?_
  decide +kernel

theorem step147869 : Forces 14 118 14 [1,3,0,11,12,8,10,13,6,9,0,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step147870 : Forces 14 118 14 [1,3,0,11,12,8,10,0,6,9,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step108668 : Forces 14 118 13 [1,3,0,11,12,8,10,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step147867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147868⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147869⟩, True.intro⟩, True.intro⟩, step147870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108669 : Forces 14 118 13 [1,3,0,11,0,8,10,12,6,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step108670 : Forces 14 118 13 [1,3,0,11,0,8,10,0,6,9,12,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step62642 : Forces 14 118 12 [1,3,0,11,0,8,10,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step108666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108667⟩, True.intro⟩, step108668⟩, True.intro⟩, True.intro⟩, step108669⟩, True.intro⟩, True.intro⟩, step108670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108671 : Forces 14 118 13 [1,3,0,0,11,8,10,0,6,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step108672 : Forces 14 118 13 [1,3,12,0,11,8,10,0,6,9,0,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step147871 : Forces 14 118 14 [1,3,0,12,11,8,10,0,6,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a34518828c2),(2,p 0x366ad454941c420c24418820c2),(2,p 0x356b26420e1c318818c2)] ?_
  decide +kernel

theorem step147872 : Forces 14 118 14 [1,3,13,12,11,8,10,0,6,9,0,5,2] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step147873 : Forces 14 118 14 [1,3,0,12,11,8,10,13,6,9,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step147874 : Forces 14 118 14 [1,3,0,12,11,8,10,0,6,9,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step108673 : Forces 14 118 13 [1,3,0,12,11,8,10,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step147871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147873⟩, True.intro⟩, True.intro⟩, step147874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108674 : Forces 14 118 13 [1,3,0,0,11,8,10,12,6,9,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step108675 : Forces 14 118 13 [1,3,0,0,11,8,10,0,6,9,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step62643 : Forces 14 118 12 [1,3,0,0,11,8,10,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step108671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108672⟩, step108673⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108674⟩, True.intro⟩, True.intro⟩, step108675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108676 : Forces 14 118 13 [1,3,0,0,0,8,10,11,6,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step108677 : Forces 14 118 13 [1,3,12,0,0,8,10,11,6,9,0,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step147875 : Forces 14 118 14 [1,3,0,12,0,8,10,11,6,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step147876 : Forces 14 118 14 [1,3,13,12,0,8,10,11,6,9,0,5,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step147877 : Forces 14 118 14 [1,3,0,12,13,8,10,11,6,9,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step147878 : Forces 14 118 14 [1,3,0,12,0,8,10,11,6,9,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step108678 : Forces 14 118 13 [1,3,0,12,0,8,10,11,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step147875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147876⟩, True.intro⟩, step147877⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108679 : Forces 14 118 13 [1,3,0,0,12,8,10,11,6,9,0,5,2] [] Required := by
  refine priced 9999 [(952,p 0x366ad4356916b40f2c518828c2),(477,p 0x16b5891c318818c2)] ?_
  decide +kernel

theorem step108680 : Forces 14 118 13 [1,3,0,0,0,8,10,11,6,9,12,5,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step62644 : Forces 14 118 12 [1,3,0,0,0,8,10,11,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step108676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108677⟩, step108678⟩, step108679⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62645 : Forces 14 118 12 [1,3,0,0,0,8,10,0,6,9,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step32922 : Forces 14 118 11 [1,3,0,0,0,8,10,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step62640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62641⟩, step62642⟩, step62643⟩, True.intro⟩, True.intro⟩, step62644⟩, True.intro⟩, True.intro⟩, step62645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62646 : Forces 14 118 12 [1,3,0,0,0,8,0,10,6,9,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d682a49cc44f34518828c2),(2,p 0x1b356a2641cc3cd24418820c2),(2,p 0x356b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step62647 : Forces 14 118 12 [1,3,11,0,0,8,0,10,6,9,0,5,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step108681 : Forces 14 118 13 [1,3,0,11,0,8,0,10,6,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step108682 : Forces 14 118 13 [1,3,12,11,0,8,0,10,6,9,0,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step108683 : Forces 14 118 13 [1,3,0,11,12,8,0,10,6,9,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step147879 : Forces 14 118 14 [1,3,0,11,0,8,12,10,6,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step147880 : Forces 14 118 14 [1,3,13,11,0,8,12,10,6,9,0,5,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step147881 : Forces 14 118 14 [1,3,0,11,13,8,12,10,6,9,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step147882 : Forces 14 118 14 [1,3,0,11,0,8,12,10,6,9,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step108684 : Forces 14 118 13 [1,3,0,11,0,8,12,10,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step147879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147880⟩, True.intro⟩, step147881⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108685 : Forces 14 118 13 [1,3,0,11,0,8,0,10,6,9,12,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step62648 : Forces 14 118 12 [1,3,0,11,0,8,0,10,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step108681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108682⟩, True.intro⟩, step108683⟩, True.intro⟩, step108684⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62649 : Forces 14 118 12 [1,3,0,0,11,8,0,10,6,9,0,5,2] [] Required := by
  refine priced 49 [(3,p 0x366ad435691ab41528e612728f34618830c2),(1,p 0x366ad435691ab41528e612728d2c518828c2),(1,p 0x2d6b1073891c318818c2)] ?_
  decide +kernel

theorem step108686 : Forces 14 118 13 [1,3,0,0,0,8,11,10,6,9,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad044f34518828c2),(2,p 0x366ad43cd24418820c2),(2,p 0x6ad63491c318818c2)] ?_
  decide +kernel

theorem step108687 : Forces 14 118 13 [1,3,12,0,0,8,11,10,6,9,0,5,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step147883 : Forces 14 118 14 [1,3,0,12,0,8,11,10,6,9,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step147884 : Forces 14 118 14 [1,3,13,12,0,8,11,10,6,9,0,5,2] [] Required := by
  refine collision 2 4 7 10 25 ?_
  decide +kernel

theorem step147885 : Forces 14 118 14 [1,3,0,12,13,8,11,10,6,9,0,5,2] [] Required := by
  refine collision 3 5 7 10 25 ?_
  decide +kernel

theorem step147886 : Forces 14 118 14 [1,3,0,12,0,8,11,10,6,9,13,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step108688 : Forces 14 118 13 [1,3,0,12,0,8,11,10,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step147883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147884⟩, True.intro⟩, step147885⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108689 : Forces 14 118 13 [1,3,0,0,12,8,11,10,6,9,0,5,2] [] Required := by
  refine priced 9999 [(175,p 0x6cd5a86ad2356816b39134618830c2),(702,p 0x366ad4356918b40f2c518828c2),(527,p 0x91c318818c2)] ?_
  decide +kernel

theorem step108690 : Forces 14 118 13 [1,3,0,0,0,8,11,10,6,9,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step62650 : Forces 14 118 12 [1,3,0,0,0,8,11,10,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step108686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108687⟩, step108688⟩, step108689⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62651 : Forces 14 118 12 [1,3,0,0,0,8,0,10,6,9,11,5,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step32923 : Forces 14 118 11 [1,3,0,0,0,8,0,10,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step62646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62647⟩, step62648⟩, step62649⟩, True.intro⟩, step62650⟩, True.intro⟩, True.intro⟩, True.intro⟩, step62651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32924 : Forces 14 118 11 [1,3,0,0,0,8,0,0,6,9,10,5,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step17558 : Forces 14 118 10 [1,3,0,0,0,8,0,0,6,9,0,5,2] [] Required := by
  refine splitGap ?_ step32918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32919⟩, step32920⟩, step32921⟩, True.intro⟩, step32922⟩, step32923⟩, True.intro⟩, True.intro⟩, step32924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32925 : Forces 14 118 11 [1,3,0,0,0,8,0,0,6,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step32926 : Forces 14 118 11 [1,3,10,0,0,8,0,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step62652 : Forces 14 118 12 [1,3,0,10,0,8,0,0,6,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step62653 : Forces 14 118 12 [1,3,11,10,0,8,0,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step108691 : Forces 14 118 13 [1,3,0,10,11,8,0,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step108692 : Forces 14 118 13 [1,3,12,10,11,8,0,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step147887 : Forces 14 118 14 [1,3,0,10,11,8,12,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step147888 : Forces 14 118 14 [1,3,13,10,11,8,12,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step147889 : Forces 14 118 14 [1,3,0,10,11,8,12,13,6,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step147890 : Forces 14 118 14 [1,3,0,10,11,8,12,0,6,13,9,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step108693 : Forces 14 118 13 [1,3,0,10,11,8,12,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step147887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147888⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147889⟩, True.intro⟩, step147890⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147891 : Forces 14 118 14 [1,3,0,10,11,8,0,12,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step147892 : Forces 14 118 14 [1,3,13,10,11,8,0,12,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step147893 : Forces 14 118 14 [1,3,0,10,11,8,13,12,6,0,9,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step147894 : Forces 14 118 14 [1,3,0,10,11,8,0,12,6,13,9,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step108694 : Forces 14 118 13 [1,3,0,10,11,8,0,12,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step147891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147892⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147893⟩, True.intro⟩, True.intro⟩, step147894⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108695 : Forces 14 118 13 [1,3,0,10,11,8,0,0,6,12,9,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step62654 : Forces 14 118 12 [1,3,0,10,11,8,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step108691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108692⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108693⟩, step108694⟩, True.intro⟩, step108695⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108696 : Forces 14 118 13 [1,3,0,10,0,8,11,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step108697 : Forces 14 118 13 [1,3,12,10,0,8,11,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step147895 : Forces 14 118 14 [1,3,0,10,12,8,11,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step147896 : Forces 14 118 14 [1,3,13,10,12,8,11,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step147897 : Forces 14 118 14 [1,3,0,10,12,8,11,13,6,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step147898 : Forces 14 118 14 [1,3,0,10,12,8,11,0,6,13,9,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step108698 : Forces 14 118 13 [1,3,0,10,12,8,11,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step147895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147896⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147897⟩, True.intro⟩, step147898⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147899 : Forces 14 118 14 [1,3,0,10,0,8,11,12,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step147900 : Forces 14 118 14 [1,3,13,10,0,8,11,12,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step147901 : Forces 14 118 14 [1,3,0,10,13,8,11,12,6,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step147902 : Forces 14 118 14 [1,3,0,10,0,8,11,12,6,13,9,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step108699 : Forces 14 118 13 [1,3,0,10,0,8,11,12,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step147899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147900⟩, True.intro⟩, step147901⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147902⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108700 : Forces 14 118 13 [1,3,0,10,0,8,11,0,6,12,9,5,2] [] Required := by
  refine priced 13 [(1,p 0x2a4a0e25061e39482c418820c2),(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step62655 : Forces 14 118 12 [1,3,0,10,0,8,11,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step108696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108697⟩, True.intro⟩, step108698⟩, True.intro⟩, True.intro⟩, step108699⟩, True.intro⟩, step108700⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108701 : Forces 14 118 13 [1,3,0,10,0,8,0,11,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step108702 : Forces 14 118 13 [1,3,12,10,0,8,0,11,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step147903 : Forces 14 118 14 [1,3,0,10,12,8,0,11,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step147904 : Forces 14 118 14 [1,3,13,10,12,8,0,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step147905 : Forces 14 118 14 [1,3,0,10,12,8,13,11,6,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step147906 : Forces 14 118 14 [1,3,0,10,12,8,0,11,6,13,9,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step108703 : Forces 14 118 13 [1,3,0,10,12,8,0,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step147903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147904⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147905⟩, True.intro⟩, True.intro⟩, step147906⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147907 : Forces 14 118 14 [1,3,0,10,0,8,12,11,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step147908 : Forces 14 118 14 [1,3,13,10,0,8,12,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step147909 : Forces 14 118 14 [1,3,0,10,13,8,12,11,6,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step147910 : Forces 14 118 14 [1,3,0,10,0,8,12,11,6,13,9,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step108704 : Forces 14 118 13 [1,3,0,10,0,8,12,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step147907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147908⟩, True.intro⟩, step147909⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147910⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108705 : Forces 14 118 13 [1,3,0,10,0,8,0,11,6,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step62656 : Forces 14 118 12 [1,3,0,10,0,8,0,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step108701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108702⟩, True.intro⟩, step108703⟩, True.intro⟩, step108704⟩, True.intro⟩, True.intro⟩, step108705⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62657 : Forces 14 118 12 [1,3,0,10,0,8,0,0,6,11,9,5,2] [] Required := by
  refine priced 10002 [(31,p 0x5d528e622394834518828c2),(550,p 0x5d524e622394834518828c2),(31,p 0x55524e62231482c418820c2),(137,p 0x55320e61e31482c418820c2),(352,p 0x55320e61e314824418820c2),(107,p 0x55120e61e294824318818c2),(31,p 0x113c7398294a1c318818c2),(351,p 0x88e738529418c6),(31,p 0x842018c6)] ?_
  decide +kernel

theorem step32927 : Forces 14 118 11 [1,3,0,10,0,8,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step62652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62653⟩, True.intro⟩, step62654⟩, True.intro⟩, step62655⟩, step62656⟩, True.intro⟩, step62657⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62658 : Forces 14 118 12 [1,3,0,0,10,8,0,0,6,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step62659 : Forces 14 118 12 [1,3,11,0,10,8,0,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step108706 : Forces 14 118 13 [1,3,0,11,10,8,0,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step108707 : Forces 14 118 13 [1,3,12,11,10,8,0,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step147911 : Forces 14 118 14 [1,3,0,11,10,8,12,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step147912 : Forces 14 118 14 [1,3,13,11,10,8,12,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step177023 : Forces 14 118 16 [1,3,0,11,10,8,12,13,6,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step177024 : Forces 14 118 16 [1,3,15,11,10,8,12,13,6,0,9,5,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step177025 : Forces 14 118 16 [1,3,0,11,10,8,12,13,6,15,9,5,2] [] Required := by
  refine collision 6 9 9 13 31 ?_
  decide +kernel

theorem step167039 : Forces 14 118 15 [1,3,0,11,10,8,12,13,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step177023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177024⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177025⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147913 : Forces 14 118 14 [1,3,0,11,10,8,12,13,6,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step167039
  decide +kernel

theorem step147914 : Forces 14 118 14 [1,3,0,11,10,8,12,0,6,13,9,5,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step108708 : Forces 14 118 13 [1,3,0,11,10,8,12,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step147911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147912⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147913⟩, True.intro⟩, step147914⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108709 : Forces 14 118 13 [1,3,0,11,10,8,0,12,6,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step108710 : Forces 14 118 13 [1,3,0,11,10,8,0,0,6,12,9,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step62660 : Forces 14 118 12 [1,3,0,11,10,8,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step108706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108707⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108708⟩, step108709⟩, True.intro⟩, step108710⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108711 : Forces 14 118 13 [1,3,0,0,10,8,11,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step108712 : Forces 14 118 13 [1,3,12,0,10,8,11,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step147915 : Forces 14 118 14 [1,3,0,12,10,8,11,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step147916 : Forces 14 118 14 [1,3,13,12,10,8,11,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step147917 : Forces 14 118 14 [1,3,0,12,10,8,11,13,6,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step147918 : Forces 14 118 14 [1,3,0,12,10,8,11,0,6,13,9,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step108713 : Forces 14 118 13 [1,3,0,12,10,8,11,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step147915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147916⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147917⟩, True.intro⟩, step147918⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108714 : Forces 14 118 13 [1,3,0,0,10,8,11,12,6,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step108715 : Forces 14 118 13 [1,3,0,0,10,8,11,0,6,12,9,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step62661 : Forces 14 118 12 [1,3,0,0,10,8,11,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step108711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108712⟩, step108713⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108714⟩, True.intro⟩, step108715⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108716 : Forces 14 118 13 [1,3,0,0,10,8,0,11,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step108717 : Forces 14 118 13 [1,3,12,0,10,8,0,11,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step147919 : Forces 14 118 14 [1,3,0,12,10,8,0,11,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step147920 : Forces 14 118 14 [1,3,13,12,10,8,0,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step147921 : Forces 14 118 14 [1,3,0,12,10,8,13,11,6,0,9,5,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step147922 : Forces 14 118 14 [1,3,0,12,10,8,0,11,6,13,9,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step108718 : Forces 14 118 13 [1,3,0,12,10,8,0,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step147919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147920⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147921⟩, True.intro⟩, True.intro⟩, step147922⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147923 : Forces 14 118 14 [1,3,0,0,10,8,12,11,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step147924 : Forces 14 118 14 [1,3,13,0,10,8,12,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step147925 : Forces 14 118 14 [1,3,0,13,10,8,12,11,6,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step147926 : Forces 14 118 14 [1,3,0,0,10,8,12,11,6,13,9,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step108719 : Forces 14 118 13 [1,3,0,0,10,8,12,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step147923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147924⟩, step147925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147926⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108720 : Forces 14 118 13 [1,3,0,0,10,8,0,11,6,12,9,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step62662 : Forces 14 118 12 [1,3,0,0,10,8,0,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step108716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108717⟩, step108718⟩, True.intro⟩, True.intro⟩, step108719⟩, True.intro⟩, True.intro⟩, step108720⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62663 : Forces 14 118 12 [1,3,0,0,10,8,0,0,6,11,9,5,2] [] Required := by
  refine priced 9999 [(593,p 0x5d324e610728f2c518828c2),(85,p 0x5d324e60e728d2c418820c2),(169,p 0x55324e60e728d24418820c2),(170,p 0x4d320e60e728d24418820c2),(169,p 0x2688e730b24318818c2),(424,p 0x2688e730b1c318818c2),(85,p 0x131ce71218c6)] ?_
  decide +kernel

theorem step32928 : Forces 14 118 11 [1,3,0,0,10,8,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step62658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62659⟩, step62660⟩, True.intro⟩, True.intro⟩, step62661⟩, step62662⟩, True.intro⟩, step62663⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62664 : Forces 14 118 12 [1,3,0,0,0,8,10,0,6,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step62665 : Forces 14 118 12 [1,3,11,0,0,8,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step108721 : Forces 14 118 13 [1,3,0,11,0,8,10,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step108722 : Forces 14 118 13 [1,3,12,11,0,8,10,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step147927 : Forces 14 118 14 [1,3,0,11,12,8,10,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step147928 : Forces 14 118 14 [1,3,13,11,12,8,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step147929 : Forces 14 118 14 [1,3,0,11,12,8,10,13,6,0,9,5,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step147930 : Forces 14 118 14 [1,3,0,11,12,8,10,0,6,13,9,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x4c941c420c24418820c2),(1666,p 0x4210)] ?_
  decide +kernel

theorem step108723 : Forces 14 118 13 [1,3,0,11,12,8,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step147927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147928⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147929⟩, True.intro⟩, step147930⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108724 : Forces 14 118 13 [1,3,0,11,0,8,10,12,6,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step108725 : Forces 14 118 13 [1,3,0,11,0,8,10,0,6,12,9,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step62666 : Forces 14 118 12 [1,3,0,11,0,8,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step108721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108722⟩, True.intro⟩, step108723⟩, True.intro⟩, True.intro⟩, step108724⟩, True.intro⟩, step108725⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108726 : Forces 14 118 13 [1,3,0,0,11,8,10,0,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step108727 : Forces 14 118 13 [1,3,12,0,11,8,10,0,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step147931 : Forces 14 118 14 [1,3,0,12,11,8,10,0,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step147932 : Forces 14 118 14 [1,3,13,12,11,8,10,0,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step147933 : Forces 14 118 14 [1,3,0,12,11,8,10,13,6,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step147934 : Forces 14 118 14 [1,3,0,12,11,8,10,0,6,13,9,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step108728 : Forces 14 118 13 [1,3,0,12,11,8,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step147931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147932⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147933⟩, True.intro⟩, step147934⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108729 : Forces 14 118 13 [1,3,0,0,11,8,10,12,6,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step108730 : Forces 14 118 13 [1,3,0,0,11,8,10,0,6,12,9,5,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step62667 : Forces 14 118 12 [1,3,0,0,11,8,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step108726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108727⟩, step108728⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108729⟩, True.intro⟩, step108730⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108731 : Forces 14 118 13 [1,3,0,0,0,8,10,11,6,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e44f34518828c2),(2,p 0x6ca52452903cd24418820c2),(2,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step108732 : Forces 14 118 13 [1,3,12,0,0,8,10,11,6,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step147935 : Forces 14 118 14 [1,3,0,12,0,8,10,11,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step147936 : Forces 14 118 14 [1,3,13,12,0,8,10,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step147937 : Forces 14 118 14 [1,3,0,12,13,8,10,11,6,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step147938 : Forces 14 118 14 [1,3,0,12,0,8,10,11,6,13,9,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step108733 : Forces 14 118 13 [1,3,0,12,0,8,10,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step147935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147936⟩, True.intro⟩, step147937⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147938⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147939 : Forces 14 118 14 [1,3,0,0,12,8,10,11,6,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step147940 : Forces 14 118 14 [1,3,13,0,12,8,10,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step177026 : Forces 14 118 16 [1,3,0,13,12,8,10,11,6,0,9,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step177027 : Forces 14 118 16 [1,3,15,13,12,8,10,11,6,0,9,5,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step177028 : Forces 14 118 16 [1,3,0,13,12,8,10,11,6,15,9,5,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step167040 : Forces 14 118 15 [1,3,0,13,12,8,10,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step177026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177027⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177028⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147941 : Forces 14 118 14 [1,3,0,13,12,8,10,11,6,0,9,5,2] [] Required := by
  refine advance 10 12 ?_ step167040
  decide +kernel

theorem step147942 : Forces 14 118 14 [1,3,0,0,12,8,10,11,6,13,9,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step108734 : Forces 14 118 13 [1,3,0,0,12,8,10,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step147939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147940⟩, step147941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step147942⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108735 : Forces 14 118 13 [1,3,0,0,0,8,10,11,6,12,9,5,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step62668 : Forces 14 118 12 [1,3,0,0,0,8,10,11,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step108731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108732⟩, step108733⟩, step108734⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108735⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62669 : Forces 14 118 12 [1,3,0,0,0,8,10,0,6,11,9,5,2] [] Required := by
  refine priced 10002 [(517,p 0x5ca41c4a0c44f34518828c2),(62,p 0x54941c420c44f2c518828c2),(27,p 0x54941c420c3cd2c518828c2),(418,p 0x54941c420c3cd24418820c2),(27,p 0x264a0e3cd24418820c2),(10,p 0x26420e34d1c318818c2),(99,p 0x26420e34b1c318818c2),(285,p 0x26420e3491c318818c2),(79,p 0x1321071a48e18c4),(10,p 0x1121071648e18c4),(179,p 0x2108162108)] ?_
  decide +kernel

theorem step32929 : Forces 14 118 11 [1,3,0,0,0,8,10,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step62664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62665⟩, step62666⟩, step62667⟩, True.intro⟩, True.intro⟩, step62668⟩, True.intro⟩, step62669⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32930 : Forces 14 118 11 [1,3,0,0,0,8,0,10,6,0,9,5,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step32931 : Forces 14 118 11 [1,3,0,0,0,8,0,0,6,10,9,5,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step17559 : Forces 14 118 10 [1,3,0,0,0,8,0,0,6,0,9,5,2] [] Required := by
  refine splitGap ?_ step32925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32926⟩, step32927⟩, step32928⟩, True.intro⟩, step32929⟩, step32930⟩, True.intro⟩, step32931⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17560 : Forces 14 118 10 [1,3,0,0,0,0,8,0,6,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524b94839344f34518828c2),(2,p 0x1b6ca524a9283913cd24418820c2),(2,p 0x6ca528990838f3491c318818c2)] ?_
  decide +kernel

end Pure14L118
