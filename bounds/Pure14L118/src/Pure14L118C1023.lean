import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42807 : Forces 14 118 11 [3,1,0,0,0,9,0,6,0,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step42808 : Forces 14 118 11 [3,1,10,0,0,9,0,6,0,0,8,5,2] [] Required := by
  refine priced 40 [(1,p 0x36d9a941324e62268c41862083102),(4,p 0x1b5494a088e730d2c420c2104),(4,p 0x2a99294111ce61a2108),(4,p 0x2a992940f1ce61a2108)] ?_
  decide +kernel

theorem step81784 : Forces 14 118 12 [3,1,0,10,0,9,0,6,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step81785 : Forces 14 118 12 [3,1,11,10,0,9,0,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step130037 : Forces 14 118 13 [3,1,0,10,11,9,0,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step130038 : Forces 14 118 13 [3,1,12,10,11,9,0,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step130039 : Forces 14 118 13 [3,1,0,10,11,9,12,6,0,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step172925 : Forces 14 118 15 [3,1,0,10,11,9,0,6,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step172926 : Forces 14 118 15 [3,1,14,10,11,9,0,6,12,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172927 : Forces 14 118 15 [3,1,0,10,11,9,14,6,12,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step172928 : Forces 14 118 15 [3,1,0,10,11,9,0,6,12,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step159143 : Forces 14 118 14 [3,1,0,10,11,9,0,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step172925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172926⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172927⟩, True.intro⟩, True.intro⟩, step172928⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130040 : Forces 14 118 13 [3,1,0,10,11,9,0,6,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159143
  decide +kernel

theorem step130041 : Forces 14 118 13 [3,1,0,10,11,9,0,6,0,12,8,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step81786 : Forces 14 118 12 [3,1,0,10,11,9,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step130037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130038⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130039⟩, True.intro⟩, step130040⟩, step130041⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130042 : Forces 14 118 13 [3,1,0,10,0,9,11,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step130043 : Forces 14 118 13 [3,1,12,10,0,9,11,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step172929 : Forces 14 118 15 [3,1,0,10,12,9,11,6,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step172930 : Forces 14 118 15 [3,1,14,10,12,9,11,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172931 : Forces 14 118 15 [3,1,0,10,12,9,11,6,14,0,8,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step172932 : Forces 14 118 15 [3,1,0,10,12,9,11,6,0,14,8,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step159144 : Forces 14 118 14 [3,1,0,10,12,9,11,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step172929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172930⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172931⟩, step172932⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130044 : Forces 14 118 13 [3,1,0,10,12,9,11,6,0,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159144
  decide +kernel

theorem step172933 : Forces 14 118 15 [3,1,0,10,0,9,11,6,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step172934 : Forces 14 118 15 [3,1,14,10,0,9,11,6,12,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step184717 : Forces 14 118 17 [3,1,0,10,14,9,11,6,12,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184718 : Forces 14 118 17 [3,1,16,10,14,9,11,6,12,0,8,5,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step184719 : Forces 14 118 17 [3,1,0,10,14,9,11,6,12,16,8,5,2] [] Required := by
  refine collision 6 9 9 12 29 ?_
  decide +kernel

theorem step180387 : Forces 14 118 16 [3,1,0,10,14,9,11,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step184717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184718⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184719⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172935 : Forces 14 118 15 [3,1,0,10,14,9,11,6,12,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step180387
  decide +kernel

theorem step172936 : Forces 14 118 15 [3,1,0,10,0,9,11,6,12,14,8,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step159145 : Forces 14 118 14 [3,1,0,10,0,9,11,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step172933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172934⟩, True.intro⟩, step172935⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172936⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130045 : Forces 14 118 13 [3,1,0,10,0,9,11,6,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159145
  decide +kernel

theorem step130046 : Forces 14 118 13 [3,1,0,10,0,9,11,6,0,12,8,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step81787 : Forces 14 118 12 [3,1,0,10,0,9,11,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step130042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130043⟩, True.intro⟩, step130044⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130045⟩, step130046⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130047 : Forces 14 118 13 [3,1,0,10,0,9,0,6,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step130048 : Forces 14 118 13 [3,1,12,10,0,9,0,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step172937 : Forces 14 118 15 [3,1,0,10,12,9,0,6,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step172938 : Forces 14 118 15 [3,1,14,10,12,9,0,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172939 : Forces 14 118 15 [3,1,0,10,12,9,14,6,11,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step172940 : Forces 14 118 15 [3,1,0,10,12,9,0,6,11,14,8,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step159146 : Forces 14 118 14 [3,1,0,10,12,9,0,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step172937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172938⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172939⟩, True.intro⟩, True.intro⟩, step172940⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130049 : Forces 14 118 13 [3,1,0,10,12,9,0,6,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159146
  decide +kernel

theorem step172941 : Forces 14 118 15 [3,1,0,10,0,9,12,6,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step172942 : Forces 14 118 15 [3,1,14,10,0,9,12,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step184720 : Forces 14 118 17 [3,1,0,10,14,9,12,6,11,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184721 : Forces 14 118 17 [3,1,16,10,14,9,12,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step184722 : Forces 14 118 17 [3,1,0,10,14,9,12,6,11,16,8,5,2] [] Required := by
  refine collision 6 9 9 12 29 ?_
  decide +kernel

theorem step180388 : Forces 14 118 16 [3,1,0,10,14,9,12,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step184720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184721⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184722⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172943 : Forces 14 118 15 [3,1,0,10,14,9,12,6,11,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step180388
  decide +kernel

theorem step172944 : Forces 14 118 15 [3,1,0,10,0,9,12,6,11,14,8,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step159147 : Forces 14 118 14 [3,1,0,10,0,9,12,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step172941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172942⟩, True.intro⟩, step172943⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172944⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130050 : Forces 14 118 13 [3,1,0,10,0,9,12,6,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159147
  decide +kernel

theorem step130051 : Forces 14 118 13 [3,1,0,10,0,9,0,6,11,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step81788 : Forces 14 118 12 [3,1,0,10,0,9,0,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step130047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130048⟩, True.intro⟩, step130049⟩, True.intro⟩, step130050⟩, True.intro⟩, True.intro⟩, step130051⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81789 : Forces 14 118 12 [3,1,0,10,0,9,0,6,0,11,8,5,2] [] Required := by
  refine priced 10002 [(278,p 0xd9a941524e622414834618830c2),(278,p 0xb94941320e61e314824418820c2),(555,p 0xa94941320e61e314824418820c2),(278,p 0xa94941120e61a314824418820c2),(833,p 0x12948739c294a)] ?_
  decide +kernel

theorem step42809 : Forces 14 118 11 [3,1,0,10,0,9,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step81784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81785⟩, True.intro⟩, step81786⟩, True.intro⟩, step81787⟩, True.intro⟩, step81788⟩, step81789⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81790 : Forces 14 118 12 [3,1,0,0,10,9,0,6,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step81791 : Forces 14 118 12 [3,1,11,0,10,9,0,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step130052 : Forces 14 118 13 [3,1,0,11,10,9,0,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step130053 : Forces 14 118 13 [3,1,12,11,10,9,0,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step130054 : Forces 14 118 13 [3,1,0,11,10,9,12,6,0,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step172945 : Forces 14 118 15 [3,1,0,11,10,9,0,6,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step172946 : Forces 14 118 15 [3,1,14,11,10,9,0,6,12,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step184723 : Forces 14 118 17 [3,1,0,11,10,9,14,6,12,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184724 : Forces 14 118 17 [3,1,16,11,10,9,14,6,12,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step184725 : Forces 14 118 17 [3,1,0,11,10,9,14,6,12,16,8,5,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step180389 : Forces 14 118 16 [3,1,0,11,10,9,14,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step184723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184724⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184725⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172947 : Forces 14 118 15 [3,1,0,11,10,9,14,6,12,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step180389
  decide +kernel

theorem step172948 : Forces 14 118 15 [3,1,0,11,10,9,0,6,12,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step159148 : Forces 14 118 14 [3,1,0,11,10,9,0,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step172945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172946⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172947⟩, True.intro⟩, True.intro⟩, step172948⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130055 : Forces 14 118 13 [3,1,0,11,10,9,0,6,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159148
  decide +kernel

theorem step130056 : Forces 14 118 13 [3,1,0,11,10,9,0,6,0,12,8,5,2] [] Required := by
  refine priced 6 [(1,p 0x2e52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step81792 : Forces 14 118 12 [3,1,0,11,10,9,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step130052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130053⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130054⟩, True.intro⟩, step130055⟩, step130056⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81793 : Forces 14 118 12 [3,1,0,0,10,9,11,6,0,0,8,5,2] [] Required := by
  refine priced 10003 [(345,p 0x1b6cd4a05a4e252612929134618828c2),(345,p 0x6d7292812938d24418820c2),(1379,p 0x2e992940b1c318818c2)] ?_
  decide +kernel

theorem step130057 : Forces 14 118 13 [3,1,0,0,10,9,0,6,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step130058 : Forces 14 118 13 [3,1,12,0,10,9,0,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step172949 : Forces 14 118 15 [3,1,0,12,10,9,0,6,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step172950 : Forces 14 118 15 [3,1,14,12,10,9,0,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172951 : Forces 14 118 15 [3,1,0,12,10,9,14,6,11,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step172952 : Forces 14 118 15 [3,1,0,12,10,9,0,6,11,14,8,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step159149 : Forces 14 118 14 [3,1,0,12,10,9,0,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step172949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172950⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172951⟩, True.intro⟩, True.intro⟩, step172952⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130059 : Forces 14 118 13 [3,1,0,12,10,9,0,6,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159149
  decide +kernel

theorem step130060 : Forces 14 118 13 [3,1,0,0,10,9,12,6,11,0,8,5,2] [] Required := by
  refine priced 2 [(1,p 0xa52848e18c4),(1,p 0xa5282108)] ?_
  decide +kernel

theorem step130061 : Forces 14 118 13 [3,1,0,0,10,9,0,6,11,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step81794 : Forces 14 118 12 [3,1,0,0,10,9,0,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step130057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130058⟩, step130059⟩, True.intro⟩, True.intro⟩, step130060⟩, True.intro⟩, True.intro⟩, step130061⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81795 : Forces 14 118 12 [3,1,0,0,10,9,0,6,0,11,8,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step42810 : Forces 14 118 11 [3,1,0,0,10,9,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step81790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81791⟩, step81792⟩, True.intro⟩, True.intro⟩, step81793⟩, True.intro⟩, step81794⟩, step81795⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42811 : Forces 14 118 11 [3,1,0,0,0,9,10,6,0,0,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x36b94940949c4a4c44d24418820c2),(1,p 0xba64a5034b1c318818c2)] ?_
  decide +kernel

theorem step81796 : Forces 14 118 12 [3,1,0,0,0,9,0,6,10,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step81797 : Forces 14 118 12 [3,1,11,0,0,9,0,6,10,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step130062 : Forces 14 118 13 [3,1,0,11,0,9,0,6,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step130063 : Forces 14 118 13 [3,1,12,11,0,9,0,6,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step172953 : Forces 14 118 15 [3,1,0,11,12,9,0,6,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step172954 : Forces 14 118 15 [3,1,14,11,12,9,0,6,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172955 : Forces 14 118 15 [3,1,0,11,12,9,14,6,10,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step172956 : Forces 14 118 15 [3,1,0,11,12,9,0,6,10,14,8,5,2] [] Required := by
  refine collision 3 6 8 11 32 ?_
  decide +kernel

theorem step159150 : Forces 14 118 14 [3,1,0,11,12,9,0,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step172953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172954⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172955⟩, True.intro⟩, True.intro⟩, step172956⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130064 : Forces 14 118 13 [3,1,0,11,12,9,0,6,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159150
  decide +kernel

theorem step130065 : Forces 14 118 13 [3,1,0,11,0,9,12,6,10,0,8,5,2] [] Required := by
  refine priced 9999 [(1333,p 0x365a9229481e314824418820c2),(667,p 0xa528314a1c318818c2),(2000,p 0x294a)] ?_
  decide +kernel

theorem step130066 : Forces 14 118 13 [3,1,0,11,0,9,0,6,10,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step81798 : Forces 14 118 12 [3,1,0,11,0,9,0,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step130062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130063⟩, True.intro⟩, step130064⟩, True.intro⟩, step130065⟩, True.intro⟩, True.intro⟩, step130066⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130067 : Forces 14 118 13 [3,1,0,0,11,9,0,6,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step130068 : Forces 14 118 13 [3,1,12,0,11,9,0,6,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step172957 : Forces 14 118 15 [3,1,0,12,11,9,0,6,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step172958 : Forces 14 118 15 [3,1,14,12,11,9,0,6,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172959 : Forces 14 118 15 [3,1,0,12,11,9,14,6,10,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step172960 : Forces 14 118 15 [3,1,0,12,11,9,0,6,10,14,8,5,2] [] Required := by
  refine collision 3 6 8 11 32 ?_
  decide +kernel

theorem step159151 : Forces 14 118 14 [3,1,0,12,11,9,0,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step172957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172958⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172959⟩, True.intro⟩, True.intro⟩, step172960⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130069 : Forces 14 118 13 [3,1,0,12,11,9,0,6,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step159151
  decide +kernel

theorem step130070 : Forces 14 118 13 [3,1,0,0,11,9,12,6,10,0,8,5,2] [] Required := by
  refine priced 2 [(1,p 0xa52848e18c4),(1,p 0xa5282108)] ?_
  decide +kernel

theorem step130071 : Forces 14 118 13 [3,1,0,0,11,9,0,6,10,12,8,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step81799 : Forces 14 118 12 [3,1,0,0,11,9,0,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step130067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130068⟩, step130069⟩, True.intro⟩, True.intro⟩, step130070⟩, True.intro⟩, True.intro⟩, step130071⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81800 : Forces 14 118 12 [3,1,0,0,0,9,11,6,10,0,8,5,2] [] Required := by
  refine priced 8 [(1,p 0x6cb524529044d24418820c2),(1,p 0x294a1a48e18c4)] ?_
  decide +kernel

theorem step81801 : Forces 14 118 12 [3,1,0,0,0,9,0,6,10,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step42812 : Forces 14 118 11 [3,1,0,0,0,9,0,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step81796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81797⟩, step81798⟩, step81799⟩, True.intro⟩, step81800⟩, True.intro⟩, True.intro⟩, step81801⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42813 : Forces 14 118 11 [3,1,0,0,0,9,0,6,0,10,8,5,2] [] Required := by
  refine priced 10002 [(213,p 0x1b35282a49cc44f2c518828c2),(213,p 0x1729282641cc3cd24418820c2),(851,p 0x1529282641cc3cd24418820c2),(212,p 0x1529282241cc34d24418818c2),(213,p 0x1529282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step22603 : Forces 14 118 10 [3,1,0,0,0,9,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step42807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42808⟩, step42809⟩, step42810⟩, True.intro⟩, step42811⟩, True.intro⟩, step42812⟩, step42813⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22604 : Forces 14 118 10 [3,1,0,0,0,0,9,6,0,0,8,5,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step22605 : Forces 14 118 10 [3,1,0,0,0,0,0,6,9,0,8,5,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step22606 : Forces 14 118 10 [3,1,0,0,0,0,0,6,0,9,8,5,2] [] Required := by
  refine priced 10000 [(43,p 0x366a5065544f2c518828c2),(256,p 0x366a5055144d2c518828c2),(43,p 0x2e52504d13cd24418820c2),(1154,p 0x2a52504d13cd24418820c2),(42,p 0x2a52504d134b1c318818c2)] ?_
  decide +kernel

theorem step12158 : Forces 14 118 9 [3,1,0,0,0,0,0,0,6,0,0,5,2] [8] Required := by
  refine priced 58 [(4,p 0x36d9aa49755344f34518828c2),(2,p 0x36d94a4954d13cd24418820c2),(2,p 0xd94a51344f3491c318818c2)] ?_
  decide +kernel

theorem step12159 : Forces 14 118 9 [3,1,8,0,0,0,0,0,6,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x1b6cd524aa699e68a41852082102),(1,p 0x5ca52889e6962108),(1,p 0x89e6962108),(1,p 0x2279a294a)] ?_
  decide +kernel

end Pure14L118
