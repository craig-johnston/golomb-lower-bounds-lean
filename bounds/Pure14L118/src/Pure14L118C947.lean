import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40877 : Forces 14 118 11 [1,6,0,0,0,9,8,0,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c4a0c44f34518828c2),(2,p 0xd9ab51554941c420c3cd24418820c2),(2,p 0xd5ac9a6420e3491c318818c2)] ?_
  decide +kernel

theorem step40878 : Forces 14 118 11 [1,6,10,0,0,9,8,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step78660 : Forces 14 118 12 [1,6,0,10,0,9,8,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step78661 : Forces 14 118 12 [1,6,11,10,0,9,8,0,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step126857 : Forces 14 118 13 [1,6,0,10,11,9,8,0,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step126858 : Forces 14 118 13 [1,6,12,10,11,9,8,0,0,4,0,3,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step126859 : Forces 14 118 13 [1,6,0,10,11,9,8,12,0,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step126860 : Forces 14 118 13 [1,6,0,10,11,9,8,0,12,4,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step126861 : Forces 14 118 13 [1,6,0,10,11,9,8,0,0,4,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step78662 : Forces 14 118 12 [1,6,0,10,11,9,8,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126858⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126859⟩, step126860⟩, True.intro⟩, step126861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126862 : Forces 14 118 13 [1,6,0,10,0,9,8,11,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step126863 : Forces 14 118 13 [1,6,12,10,0,9,8,11,0,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step157807 : Forces 14 118 14 [1,6,0,10,12,9,8,11,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step157808 : Forces 14 118 14 [1,6,13,10,12,9,8,11,0,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step157809 : Forces 14 118 14 [1,6,0,10,12,9,8,11,13,4,0,3,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step157810 : Forces 14 118 14 [1,6,0,10,12,9,8,11,0,4,13,3,2] [] Required := by
  refine collision 3 5 9 13 22 ?_
  decide +kernel

theorem step126864 : Forces 14 118 13 [1,6,0,10,12,9,8,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157808⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157809⟩, True.intro⟩, step157810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126865 : Forces 14 118 13 [1,6,0,10,0,9,8,11,12,4,0,3,2] [] Required := by
  refine priced 28 [(2,p 0x6cd5a86ad22d6822394834518828c2),(1,p 0x366ad431691e31482c418820c2)] ?_
  decide +kernel

theorem step126866 : Forces 14 118 13 [1,6,0,10,0,9,8,11,0,4,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step78663 : Forces 14 118 12 [1,6,0,10,0,9,8,11,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126863⟩, True.intro⟩, step126864⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126865⟩, True.intro⟩, step126866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78664 : Forces 14 118 12 [1,6,0,10,0,9,8,0,11,4,0,3,2] [] Required := by
  refine priced 10000 [(556,p 0x366ad435692a520e290622394834518828c2),(138,p 0x366ad435692a520e25061e394834518828c2),(417,p 0x366ad435692a520e25061e31482c418820c2)] ?_
  decide +kernel

theorem step78665 : Forces 14 118 12 [1,6,0,10,0,9,8,0,0,4,11,3,2] [] Required := by
  refine priced 16 [(2,p 0xdaa420e21061e314824418820c2),(1,p 0x55121071a314824318818c2)] ?_
  decide +kernel

theorem step40879 : Forces 14 118 11 [1,6,0,10,0,9,8,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78661⟩, True.intro⟩, step78662⟩, True.intro⟩, True.intro⟩, step78663⟩, step78664⟩, True.intro⟩, step78665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78666 : Forces 14 118 12 [1,6,0,0,10,9,8,0,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step78667 : Forces 14 118 12 [1,6,11,0,10,9,8,0,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step126867 : Forces 14 118 13 [1,6,0,11,10,9,8,0,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step126868 : Forces 14 118 13 [1,6,12,11,10,9,8,0,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step157811 : Forces 14 118 14 [1,6,0,11,10,9,8,12,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step157812 : Forces 14 118 14 [1,6,13,11,10,9,8,12,0,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step157813 : Forces 14 118 14 [1,6,0,11,10,9,8,12,13,4,0,3,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step157814 : Forces 14 118 14 [1,6,0,11,10,9,8,12,0,4,13,3,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step126869 : Forces 14 118 13 [1,6,0,11,10,9,8,12,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157812⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157813⟩, True.intro⟩, step157814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126870 : Forces 14 118 13 [1,6,0,11,10,9,8,0,12,4,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step126871 : Forces 14 118 13 [1,6,0,11,10,9,8,0,0,4,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step78668 : Forces 14 118 12 [1,6,0,11,10,9,8,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126868⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126869⟩, step126870⟩, True.intro⟩, step126871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78669 : Forces 14 118 12 [1,6,0,0,10,9,8,11,0,4,0,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step126872 : Forces 14 118 13 [1,6,0,0,10,9,8,0,11,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step126873 : Forces 14 118 13 [1,6,12,0,10,9,8,0,11,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step126874 : Forces 14 118 13 [1,6,0,12,10,9,8,0,11,4,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step126875 : Forces 14 118 13 [1,6,0,0,10,9,8,12,11,4,0,3,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step126876 : Forces 14 118 13 [1,6,0,0,10,9,8,0,11,4,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step78670 : Forces 14 118 12 [1,6,0,0,10,9,8,0,11,4,0,3,2] [] Required := by
  refine splitGap ?_ step126872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126873⟩, step126874⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126875⟩, True.intro⟩, True.intro⟩, step126876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78671 : Forces 14 118 12 [1,6,0,0,10,9,8,0,0,4,11,3,2] [] Required := by
  refine priced 3 [(1,p 0x2a890838b1c318818c2)] ?_
  decide +kernel

theorem step40880 : Forces 14 118 11 [1,6,0,0,10,9,8,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78667⟩, step78668⟩, True.intro⟩, True.intro⟩, True.intro⟩, step78669⟩, step78670⟩, True.intro⟩, step78671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78672 : Forces 14 118 12 [1,6,0,0,0,9,8,10,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step78673 : Forces 14 118 12 [1,6,11,0,0,9,8,10,0,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step126877 : Forces 14 118 13 [1,6,0,11,0,9,8,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step126878 : Forces 14 118 13 [1,6,12,11,0,9,8,10,0,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step157815 : Forces 14 118 14 [1,6,0,11,12,9,8,10,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step172338 : Forces 14 118 15 [1,6,13,11,12,9,8,10,0,4,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step172339 : Forces 14 118 15 [1,6,13,11,12,9,8,10,14,4,0,3,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step172340 : Forces 14 118 15 [1,6,13,11,12,9,8,10,0,4,14,3,2] [] Required := by
  refine collision 1 3 10 13 19 ?_
  decide +kernel

theorem step157816 : Forces 14 118 14 [1,6,13,11,12,9,8,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step172338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172339⟩, True.intro⟩, step172340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157817 : Forces 14 118 14 [1,6,0,11,12,9,8,10,13,4,0,3,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step157818 : Forces 14 118 14 [1,6,0,11,12,9,8,10,0,4,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step126879 : Forces 14 118 13 [1,6,0,11,12,9,8,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157817⟩, True.intro⟩, step157818⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126880 : Forces 14 118 13 [1,6,0,11,0,9,8,10,12,4,0,3,2] [] Required := by
  refine priced 28 [(2,p 0x6cd5a86ad22d6822394834518828c2),(1,p 0x366ad431691e31482c418820c2)] ?_
  decide +kernel

theorem step126881 : Forces 14 118 13 [1,6,0,11,0,9,8,10,0,4,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step78674 : Forces 14 118 12 [1,6,0,11,0,9,8,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126878⟩, True.intro⟩, step126879⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126880⟩, True.intro⟩, step126881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126882 : Forces 14 118 13 [1,6,0,0,11,9,8,10,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step126883 : Forces 14 118 13 [1,6,12,0,11,9,8,10,0,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step157819 : Forces 14 118 14 [1,6,0,12,11,9,8,10,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step157820 : Forces 14 118 14 [1,6,13,12,11,9,8,10,0,4,0,3,2] [] Required := by
  refine collision 0 3 4 6 20 ?_
  decide +kernel

theorem step157821 : Forces 14 118 14 [1,6,0,12,11,9,8,10,13,4,0,3,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step157822 : Forces 14 118 14 [1,6,0,12,11,9,8,10,0,4,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step126884 : Forces 14 118 13 [1,6,0,12,11,9,8,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157820⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157821⟩, True.intro⟩, step157822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126885 : Forces 14 118 13 [1,6,0,0,11,9,8,10,12,4,0,3,2] [] Required := by
  refine priced 4999 [(345,p 0x366ad4356916b40f34518828c2),(172,p 0x1b356a1ab48d2c418820c2)] ?_
  decide +kernel

theorem step126886 : Forces 14 118 13 [1,6,0,0,11,9,8,10,0,4,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step78675 : Forces 14 118 12 [1,6,0,0,11,9,8,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126883⟩, step126884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126885⟩, True.intro⟩, step126886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78676 : Forces 14 118 12 [1,6,0,0,0,9,8,10,11,4,0,3,2] [] Required := by
  refine priced 61 [(1,p 0xd9ab50d5a462d044f34518828c2),(4,p 0xd9ab50d5a45ad044f34518828c2),(1,p 0xd9ab50d5a45ad044d24418820c2)] ?_
  decide +kernel

theorem step78677 : Forces 14 118 12 [1,6,0,0,0,9,8,10,0,4,11,3,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step40881 : Forces 14 118 11 [1,6,0,0,0,9,8,10,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78673⟩, step78674⟩, step78675⟩, True.intro⟩, True.intro⟩, True.intro⟩, step78676⟩, True.intro⟩, step78677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40882 : Forces 14 118 11 [1,6,0,0,0,9,8,0,10,4,0,3,2] [] Required := by
  refine priced 10002 [(556,p 0x6cd5a86ad254a41c520c44f34518828c2),(555,p 0x6cd5a86ad254a41c4a0c3cd2c418820c2),(556,p 0x529418c6)] ?_
  decide +kernel

theorem step40883 : Forces 14 118 11 [1,6,0,0,0,9,8,0,0,4,10,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step21835 : Forces 14 118 10 [1,6,0,0,0,9,8,0,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step40877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40878⟩, step40879⟩, step40880⟩, True.intro⟩, True.intro⟩, step40881⟩, step40882⟩, True.intro⟩, step40883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40884 : Forces 14 118 11 [1,6,0,0,0,0,8,9,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814939344f34518828c2),(2,p 0xd9ab51529281293913cd24418820c2),(2,p 0xd5ac992940f3491c318818c2)] ?_
  decide +kernel

theorem step40885 : Forces 14 118 11 [1,6,10,0,0,0,8,9,0,4,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step78678 : Forces 14 118 12 [1,6,0,10,0,0,8,9,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step78679 : Forces 14 118 12 [1,6,11,10,0,0,8,9,0,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step126887 : Forces 14 118 13 [1,6,0,10,11,0,8,9,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step126888 : Forces 14 118 13 [1,6,12,10,11,0,8,9,0,4,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x366ad45ca4a0524e4473143188)] ?_
  decide +kernel

theorem step157823 : Forces 14 118 14 [1,6,0,10,11,12,8,9,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step157824 : Forces 14 118 14 [1,6,13,10,11,12,8,9,0,4,0,3,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step157825 : Forces 14 118 14 [1,6,0,10,11,12,8,9,13,4,0,3,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step157826 : Forces 14 118 14 [1,6,0,10,11,12,8,9,0,4,13,3,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step126889 : Forces 14 118 13 [1,6,0,10,11,12,8,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157824⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157825⟩, True.intro⟩, step157826⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126890 : Forces 14 118 13 [1,6,0,10,11,0,8,9,12,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step126891 : Forces 14 118 13 [1,6,0,10,11,0,8,9,0,4,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step78680 : Forces 14 118 12 [1,6,0,10,11,0,8,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126888⟩, True.intro⟩, True.intro⟩, step126889⟩, True.intro⟩, True.intro⟩, step126890⟩, True.intro⟩, step126891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126892 : Forces 14 118 13 [1,6,0,10,0,11,8,9,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step126893 : Forces 14 118 13 [1,6,12,10,0,11,8,9,0,4,0,3,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step157827 : Forces 14 118 14 [1,6,0,10,12,11,8,9,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step157828 : Forces 14 118 14 [1,6,13,10,12,11,8,9,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step157829 : Forces 14 118 14 [1,6,0,10,12,11,8,9,13,4,0,3,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step157830 : Forces 14 118 14 [1,6,0,10,12,11,8,9,0,4,13,3,2] [] Required := by
  refine collision 3 5 9 13 22 ?_
  decide +kernel

theorem step126894 : Forces 14 118 13 [1,6,0,10,12,11,8,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157828⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157829⟩, True.intro⟩, step157830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126895 : Forces 14 118 13 [1,6,0,10,0,11,8,9,12,4,0,3,2] [] Required := by
  refine priced 28 [(2,p 0x6cd5a86ad22d6822394834518828c2),(1,p 0x366ad431691e31482c418820c2)] ?_
  decide +kernel

theorem step126896 : Forces 14 118 13 [1,6,0,10,0,11,8,9,0,4,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step78681 : Forces 14 118 12 [1,6,0,10,0,11,8,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126893⟩, True.intro⟩, step126894⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126895⟩, True.intro⟩, step126896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78682 : Forces 14 118 12 [1,6,0,10,0,0,8,9,11,4,0,3,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab50d5a4aa239482c518828c2),(1,p 0xd9ab50b5a489e31482c418820c2)] ?_
  decide +kernel

theorem step78683 : Forces 14 118 12 [1,6,0,10,0,0,8,9,0,4,11,3,2] [] Required := by
  refine priced 10003 [(417,p 0xd94940a49c89e314824418820c2),(1250,p 0xa94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step40886 : Forces 14 118 11 [1,6,0,10,0,0,8,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78679⟩, True.intro⟩, step78680⟩, step78681⟩, True.intro⟩, True.intro⟩, step78682⟩, True.intro⟩, step78683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78684 : Forces 14 118 12 [1,6,0,0,10,0,8,9,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step78685 : Forces 14 118 12 [1,6,11,0,10,0,8,9,0,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step126897 : Forces 14 118 13 [1,6,0,11,10,0,8,9,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step126898 : Forces 14 118 13 [1,6,12,11,10,0,8,9,0,4,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x366ad46ca4a0524e4483143988),(1,p 0x366ad45ca4a0524e4483143988)] ?_
  decide +kernel

theorem step157831 : Forces 14 118 14 [1,6,0,11,10,12,8,9,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step157832 : Forces 14 118 14 [1,6,13,11,10,12,8,9,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step157833 : Forces 14 118 14 [1,6,0,11,10,12,8,9,13,4,0,3,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step157834 : Forces 14 118 14 [1,6,0,11,10,12,8,9,0,4,13,3,2] [] Required := by
  refine collision 4 6 9 13 22 ?_
  decide +kernel

theorem step126899 : Forces 14 118 13 [1,6,0,11,10,12,8,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157832⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157833⟩, True.intro⟩, step157834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126900 : Forces 14 118 13 [1,6,0,11,10,0,8,9,12,4,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step126901 : Forces 14 118 13 [1,6,0,11,10,0,8,9,0,4,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step78686 : Forces 14 118 12 [1,6,0,11,10,0,8,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126898⟩, True.intro⟩, True.intro⟩, step126899⟩, True.intro⟩, True.intro⟩, step126900⟩, True.intro⟩, step126901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126902 : Forces 14 118 13 [1,6,0,0,10,11,8,9,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step126903 : Forces 14 118 13 [1,6,12,0,10,11,8,9,0,4,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step157835 : Forces 14 118 14 [1,6,0,12,10,11,8,9,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step157836 : Forces 14 118 14 [1,6,13,12,10,11,8,9,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step157837 : Forces 14 118 14 [1,6,0,12,10,11,8,9,13,4,0,3,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step157838 : Forces 14 118 14 [1,6,0,12,10,11,8,9,0,4,13,3,2] [] Required := by
  refine collision 3 5 9 13 22 ?_
  decide +kernel

theorem step126904 : Forces 14 118 13 [1,6,0,12,10,11,8,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157836⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157837⟩, True.intro⟩, step157838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126905 : Forces 14 118 13 [1,6,0,0,10,11,8,9,12,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step126906 : Forces 14 118 13 [1,6,0,0,10,11,8,9,0,4,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step78687 : Forces 14 118 12 [1,6,0,0,10,11,8,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126903⟩, step126904⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126905⟩, True.intro⟩, step126906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78688 : Forces 14 118 12 [1,6,0,0,10,0,8,9,11,4,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x1b356a1ab48d5a0a92628f34518828c2),(454,p 0x1b356a1ab48b5a0990628f34518828c2)] ?_
  decide +kernel

theorem step78689 : Forces 14 118 12 [1,6,0,0,10,0,8,9,0,4,11,3,2] [] Required := by
  refine priced 10003 [(417,p 0xd94940a49c88e628d2c518828c2),(1250,p 0x5494a078c628b24318818c2),(1250,p 0x14948f18c51618c6)] ?_
  decide +kernel

theorem step40887 : Forces 14 118 11 [1,6,0,0,10,0,8,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78685⟩, step78686⟩, True.intro⟩, step78687⟩, True.intro⟩, True.intro⟩, step78688⟩, True.intro⟩, step78689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78690 : Forces 14 118 12 [1,6,0,0,0,10,8,9,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step78691 : Forces 14 118 12 [1,6,11,0,0,10,8,9,0,4,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step126907 : Forces 14 118 13 [1,6,0,11,0,10,8,9,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step126908 : Forces 14 118 13 [1,6,12,11,0,10,8,9,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step157839 : Forces 14 118 14 [1,6,0,11,12,10,8,9,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step157840 : Forces 14 118 14 [1,6,13,11,12,10,8,9,0,4,0,3,2] [] Required := by
  refine collision 1 4 4 7 30 ?_
  decide +kernel

theorem step157841 : Forces 14 118 14 [1,6,0,11,12,10,8,9,13,4,0,3,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step157842 : Forces 14 118 14 [1,6,0,11,12,10,8,9,0,4,13,3,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step126909 : Forces 14 118 13 [1,6,0,11,12,10,8,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157840⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157841⟩, True.intro⟩, step157842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126910 : Forces 14 118 13 [1,6,0,11,0,10,8,9,12,4,0,3,2] [] Required := by
  refine priced 28 [(2,p 0x6cd5a86ad22d6822394834518828c2),(1,p 0x366ad431691e31482c418820c2)] ?_
  decide +kernel

theorem step126911 : Forces 14 118 13 [1,6,0,11,0,10,8,9,0,4,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step78692 : Forces 14 118 12 [1,6,0,11,0,10,8,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126908⟩, True.intro⟩, step126909⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126910⟩, True.intro⟩, step126911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126912 : Forces 14 118 13 [1,6,0,0,11,10,8,9,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step126913 : Forces 14 118 13 [1,6,12,0,11,10,8,9,0,4,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step157843 : Forces 14 118 14 [1,6,0,12,11,10,8,9,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step172341 : Forces 14 118 15 [1,6,13,12,11,10,8,9,0,4,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step172342 : Forces 14 118 15 [1,6,13,12,11,10,8,9,14,4,0,3,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step172343 : Forces 14 118 15 [1,6,13,12,11,10,8,9,0,4,14,3,2] [] Required := by
  refine collision 1 3 10 13 19 ?_
  decide +kernel

theorem step157844 : Forces 14 118 14 [1,6,13,12,11,10,8,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step172341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172342⟩, True.intro⟩, step172343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157845 : Forces 14 118 14 [1,6,0,12,11,10,8,9,13,4,0,3,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step157846 : Forces 14 118 14 [1,6,0,12,11,10,8,9,0,4,13,3,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step126914 : Forces 14 118 13 [1,6,0,12,11,10,8,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157844⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157845⟩, True.intro⟩, step157846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126915 : Forces 14 118 13 [1,6,0,0,11,10,8,9,12,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step126916 : Forces 14 118 13 [1,6,0,0,11,10,8,9,0,4,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step78693 : Forces 14 118 12 [1,6,0,0,11,10,8,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step126913⟩, step126914⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126915⟩, True.intro⟩, step126916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78694 : Forces 14 118 12 [1,6,0,0,0,10,8,9,11,4,0,3,2] [] Required := by
  refine priced 61 [(1,p 0xd9ab50d5a462d044f34518828c2),(4,p 0xd9ab50d5a45ad044f34518828c2),(1,p 0xd9ab50d5a45ad044d24418820c2)] ?_
  decide +kernel

theorem step78695 : Forces 14 118 12 [1,6,0,0,0,10,8,9,0,4,11,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step40888 : Forces 14 118 11 [1,6,0,0,0,10,8,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78691⟩, step78692⟩, step78693⟩, True.intro⟩, True.intro⟩, True.intro⟩, step78694⟩, True.intro⟩, step78695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40889 : Forces 14 118 11 [1,6,0,0,0,0,8,9,10,4,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b41544f2c518828c2)] ?_
  decide +kernel

theorem step40890 : Forces 14 118 11 [1,6,0,0,0,0,8,9,0,4,10,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step21836 : Forces 14 118 10 [1,6,0,0,0,0,8,9,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step40884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40885⟩, step40886⟩, step40887⟩, step40888⟩, True.intro⟩, True.intro⟩, step40889⟩, True.intro⟩, step40890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21837 : Forces 14 118 10 [1,6,0,0,0,0,8,0,9,4,0,3,2] [] Required := by
  refine priced 9999 [(690,p 0xd9ab50d5a4b94839544f34518828c2),(344,p 0xd9ab50d5a4a9483913cd2c418820c2),(345,p 0x34529418c6)] ?_
  decide +kernel

theorem step21838 : Forces 14 118 10 [1,6,0,0,0,0,8,0,0,4,9,3,2] [] Required := by
  refine priced 10002 [(517,p 0x36b94839344f34518828c2),(62,p 0x2ea92839144f2c518828c2),(27,p 0x2ea9283913cd2c518828c2),(418,p 0x2ea9283913cd24418820c2),(27,p 0x2e992838f3cd24418820c2),(10,p 0x26990838f34d1c318818c2),(99,p 0x26990838f34b1c318818c2),(275,p 0x26990838f3491c318818c2),(10,p 0x26990838d3491c318818c2),(79,p 0x134c841c69a48e18c4),(10,p 0x1344841c69648e18c4),(179,p 0x4c84206962108)] ?_
  decide +kernel

theorem step21839 : Forces 14 118 10 [1,6,0,0,0,0,0,8,0,4,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a365a5055344f34518828c2),(2,p 0x1b356a2a52504d13cd24418820c2),(2,p 0x356b264a5044f3491c318818c2)] ?_
  decide +kernel

theorem step40891 : Forces 14 118 11 [1,6,9,0,0,0,0,8,0,4,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a278c41852082902),(2,p 0xd9ab51529282689e68841842082102),(2,p 0x1ab59325282279a2108)] ?_
  decide +kernel

theorem step40892 : Forces 14 118 11 [1,6,9,10,0,0,0,8,0,4,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94941544f18a40a51852882942),(834,p 0x1b356a2a52504d13452902946),(833,p 0x94a4318c)] ?_
  decide +kernel

theorem step78696 : Forces 14 118 12 [1,6,9,0,10,0,0,8,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step78697 : Forces 14 118 12 [1,6,9,11,10,0,0,8,0,4,0,3,2] [] Required := by
  refine priced 10003 [(31,p 0xd9ab51b2d282aa9062873103186),(550,p 0xd9ab51b2d282a99062873103186),(31,p 0x6cd5a8d9494154c83143188),(168,p 0x6cd5a8c9494134473143188),(321,p 0x6cd5a8a9494134473143188),(107,p 0x366ad454a4a08a2398a),(31,p 0x29291e398c),(351,p 0x1e318c),(31,p 0x318c)] ?_
  decide +kernel

theorem step126917 : Forces 14 118 13 [1,6,9,0,10,11,0,8,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step126918 : Forces 14 118 13 [1,6,9,12,10,11,0,8,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step157847 : Forces 14 118 14 [1,6,9,0,10,11,12,8,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157848 : Forces 14 118 14 [1,6,9,13,10,11,12,8,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step157849 : Forces 14 118 14 [1,6,9,0,10,11,12,8,13,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step157850 : Forces 14 118 14 [1,6,9,0,10,11,12,8,0,4,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step126919 : Forces 14 118 13 [1,6,9,0,10,11,12,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157848⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157849⟩, True.intro⟩, step157850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126920 : Forces 14 118 13 [1,6,9,0,10,11,0,8,12,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step126921 : Forces 14 118 13 [1,6,9,0,10,11,0,8,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step78698 : Forces 14 118 12 [1,6,9,0,10,11,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126918⟩, True.intro⟩, True.intro⟩, step126919⟩, True.intro⟩, step126920⟩, True.intro⟩, step126921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126922 : Forces 14 118 13 [1,6,9,0,10,0,11,8,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step126923 : Forces 14 118 13 [1,6,9,12,10,0,11,8,0,4,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x366ad45ca4a0524e4473143188)] ?_
  decide +kernel

theorem step157851 : Forces 14 118 14 [1,6,9,0,10,12,11,8,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157852 : Forces 14 118 14 [1,6,9,13,10,12,11,8,0,4,0,3,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step172344 : Forces 14 118 15 [1,6,9,0,10,12,11,8,13,4,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step172345 : Forces 14 118 15 [1,6,9,14,10,12,11,8,13,4,0,3,2] [] Required := by
  refine collision 3 6 6 10 36 ?_
  decide +kernel

theorem step172346 : Forces 14 118 15 [1,6,9,0,10,12,11,8,13,4,14,3,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step157853 : Forces 14 118 14 [1,6,9,0,10,12,11,8,13,4,0,3,2] [] Required := by
  refine splitGap ?_ step172344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172345⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157854 : Forces 14 118 14 [1,6,9,0,10,12,11,8,0,4,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step126924 : Forces 14 118 13 [1,6,9,0,10,12,11,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157852⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157853⟩, True.intro⟩, step157854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126925 : Forces 14 118 13 [1,6,9,0,10,0,11,8,12,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step126926 : Forces 14 118 13 [1,6,9,0,10,0,11,8,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step78699 : Forces 14 118 12 [1,6,9,0,10,0,11,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126923⟩, True.intro⟩, step126924⟩, True.intro⟩, True.intro⟩, step126925⟩, True.intro⟩, step126926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78700 : Forces 14 118 12 [1,6,9,0,10,0,0,8,11,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step78701 : Forces 14 118 12 [1,6,9,0,10,0,0,8,0,4,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step40893 : Forces 14 118 11 [1,6,9,0,10,0,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78697⟩, True.intro⟩, step78698⟩, step78699⟩, True.intro⟩, step78700⟩, True.intro⟩, step78701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78702 : Forces 14 118 12 [1,6,9,0,0,10,0,8,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step126927 : Forces 14 118 13 [1,6,9,11,0,10,0,8,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a9273111ca40c51852882942),(2,p 0x6cd5a8a94941320e61e3148),(2,p 0x356b264a50447398314a)] ?_
  decide +kernel

theorem step126928 : Forces 14 118 13 [1,6,9,11,12,10,0,8,0,4,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x366ad46cb4a0a92730839439c8),(1,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step126929 : Forces 14 118 13 [1,6,9,11,0,10,12,8,0,4,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step126930 : Forces 14 118 13 [1,6,9,11,0,10,0,8,12,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step126931 : Forces 14 118 13 [1,6,9,11,0,10,0,8,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step78703 : Forces 14 118 12 [1,6,9,11,0,10,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126928⟩, True.intro⟩, step126929⟩, True.intro⟩, step126930⟩, True.intro⟩, step126931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126932 : Forces 14 118 13 [1,6,9,0,11,10,0,8,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step126933 : Forces 14 118 13 [1,6,9,12,11,10,0,8,0,4,0,3,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step157855 : Forces 14 118 14 [1,6,9,0,11,10,12,8,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157856 : Forces 14 118 14 [1,6,9,13,11,10,12,8,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step157857 : Forces 14 118 14 [1,6,9,0,11,10,12,8,13,4,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step157858 : Forces 14 118 14 [1,6,9,0,11,10,12,8,0,4,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step126934 : Forces 14 118 13 [1,6,9,0,11,10,12,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157856⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157857⟩, True.intro⟩, step157858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126935 : Forces 14 118 13 [1,6,9,0,11,10,0,8,12,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step126936 : Forces 14 118 13 [1,6,9,0,11,10,0,8,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step78704 : Forces 14 118 12 [1,6,9,0,11,10,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126933⟩, True.intro⟩, True.intro⟩, step126934⟩, True.intro⟩, step126935⟩, True.intro⟩, step126936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126937 : Forces 14 118 13 [1,6,9,0,0,10,11,8,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step126938 : Forces 14 118 13 [1,6,9,12,0,10,11,8,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step157859 : Forces 14 118 14 [1,6,9,0,12,10,11,8,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157860 : Forces 14 118 14 [1,6,9,13,12,10,11,8,0,4,0,3,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step157861 : Forces 14 118 14 [1,6,9,0,12,10,11,8,13,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step157862 : Forces 14 118 14 [1,6,9,0,12,10,11,8,0,4,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step126939 : Forces 14 118 13 [1,6,9,0,12,10,11,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157860⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157861⟩, True.intro⟩, step157862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126940 : Forces 14 118 13 [1,6,9,0,0,10,11,8,12,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step126941 : Forces 14 118 13 [1,6,9,0,0,10,11,8,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step78705 : Forces 14 118 12 [1,6,9,0,0,10,11,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126938⟩, step126939⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126940⟩, True.intro⟩, step126941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78706 : Forces 14 118 12 [1,6,9,0,0,10,0,8,11,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step78707 : Forces 14 118 12 [1,6,9,0,0,10,0,8,0,4,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step40894 : Forces 14 118 11 [1,6,9,0,0,10,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78703⟩, step78704⟩, True.intro⟩, step78705⟩, True.intro⟩, step78706⟩, True.intro⟩, step78707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78708 : Forces 14 118 12 [1,6,9,0,0,0,10,8,0,4,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a278c41852082902),(2,p 0x6cd5a8a94940949c89e68841842082102),(2,p 0x6ad64c94a079a2108)] ?_
  decide +kernel

theorem step78709 : Forces 14 118 12 [1,6,9,11,0,0,10,8,0,4,0,3,2] [] Required := by
  refine priced 10002 [(1111,p 0x1b356a2a525029272278c520528c2944),(556,p 0xd9ab51529281293913452902946)] ?_
  decide +kernel

theorem step126942 : Forces 14 118 13 [1,6,9,0,11,0,10,8,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step126943 : Forces 14 118 13 [1,6,9,12,11,0,10,8,0,4,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x366ad45ca4a0524e4473143188)] ?_
  decide +kernel

theorem step157863 : Forces 14 118 14 [1,6,9,0,11,12,10,8,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157864 : Forces 14 118 14 [1,6,9,13,11,12,10,8,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step172347 : Forces 14 118 15 [1,6,9,0,11,12,10,8,13,4,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step172348 : Forces 14 118 15 [1,6,9,14,11,12,10,8,13,4,0,3,2] [] Required := by
  refine collision 3 5 7 10 25 ?_
  decide +kernel

theorem step172349 : Forces 14 118 15 [1,6,9,0,11,12,10,8,13,4,14,3,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step157865 : Forces 14 118 14 [1,6,9,0,11,12,10,8,13,4,0,3,2] [] Required := by
  refine splitGap ?_ step172347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step172348⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157866 : Forces 14 118 14 [1,6,9,0,11,12,10,8,0,4,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step126944 : Forces 14 118 13 [1,6,9,0,11,12,10,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157864⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157865⟩, True.intro⟩, step157866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126945 : Forces 14 118 13 [1,6,9,0,11,0,10,8,12,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step126946 : Forces 14 118 13 [1,6,9,0,11,0,10,8,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step78710 : Forces 14 118 12 [1,6,9,0,11,0,10,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126943⟩, True.intro⟩, step126944⟩, True.intro⟩, True.intro⟩, step126945⟩, True.intro⟩, step126946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126947 : Forces 14 118 13 [1,6,9,0,0,11,10,8,0,4,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e25262278c41852082902),(2,p 0x1b356a2a525025271e68841842082102),(2,p 0x1ab59325281a2108)] ?_
  decide +kernel

theorem step126948 : Forces 14 118 13 [1,6,9,12,0,11,10,8,0,4,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step157867 : Forces 14 118 14 [1,6,9,0,12,11,10,8,0,4,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step157868 : Forces 14 118 14 [1,6,9,13,12,11,10,8,0,4,0,3,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step157869 : Forces 14 118 14 [1,6,9,0,12,11,10,8,13,4,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step157870 : Forces 14 118 14 [1,6,9,0,12,11,10,8,0,4,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step126949 : Forces 14 118 13 [1,6,9,0,12,11,10,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step157867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step157868⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step157869⟩, True.intro⟩, step157870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step126950 : Forces 14 118 13 [1,6,9,0,0,11,10,8,12,4,0,3,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step126951 : Forces 14 118 13 [1,6,9,0,0,11,10,8,0,4,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step78711 : Forces 14 118 12 [1,6,9,0,0,11,10,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step126947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step126948⟩, step126949⟩, True.intro⟩, True.intro⟩, True.intro⟩, step126950⟩, True.intro⟩, step126951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78712 : Forces 14 118 12 [1,6,9,0,0,0,10,8,11,4,0,3,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step78713 : Forces 14 118 12 [1,6,9,0,0,0,10,8,0,4,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step40895 : Forces 14 118 11 [1,6,9,0,0,0,10,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step78708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78709⟩, step78710⟩, step78711⟩, True.intro⟩, True.intro⟩, step78712⟩, True.intro⟩, step78713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40896 : Forces 14 118 11 [1,6,9,0,0,0,0,8,10,4,0,3,2] [] Required := by
  refine priced 9998 [(769,p 0x6cd5a86ad235682a9a268c41852082902),(769,p 0x2d6b226962108),(1539,p 0x1e6962108)] ?_
  decide +kernel

theorem step40897 : Forces 14 118 11 [1,6,9,0,0,0,0,8,0,4,10,3,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step21840 : Forces 14 118 10 [1,6,9,0,0,0,0,8,0,4,0,3,2] [] Required := by
  refine splitGap ?_ step40891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40892⟩, step40893⟩, step40894⟩, step40895⟩, True.intro⟩, step40896⟩, True.intro⟩, step40897⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
