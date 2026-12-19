import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42310 : Forces 14 118 11 [3,1,0,0,0,6,0,8,0,0,9,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step42311 : Forces 14 118 11 [3,1,10,0,0,6,0,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step80836 : Forces 14 118 12 [3,1,0,10,0,6,0,8,0,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step80837 : Forces 14 118 12 [3,1,11,10,0,6,0,8,0,0,9,5,2] [] Required := by
  refine priced 10001 [(1667,p 0x36a9294111ce61a3148),(1666,p 0xaa64a50447398314a)] ?_
  decide +kernel

theorem step128922 : Forces 14 118 13 [3,1,0,10,11,6,0,8,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step128923 : Forces 14 118 13 [3,1,12,10,11,6,0,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step158641 : Forces 14 118 14 [3,1,0,10,11,6,12,8,0,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step158642 : Forces 14 118 14 [3,1,13,10,11,6,12,8,0,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step158643 : Forces 14 118 14 [3,1,0,10,11,6,12,8,13,0,9,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step158644 : Forces 14 118 14 [3,1,0,10,11,6,12,8,0,13,9,5,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step128924 : Forces 14 118 13 [3,1,0,10,11,6,12,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step158641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158643⟩, step158644⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128925 : Forces 14 118 13 [3,1,0,10,11,6,0,8,12,0,9,5,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step128926 : Forces 14 118 13 [3,1,0,10,11,6,0,8,0,12,9,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step80838 : Forces 14 118 12 [3,1,0,10,11,6,0,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step128922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128923⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128924⟩, True.intro⟩, step128925⟩, step128926⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128927 : Forces 14 118 13 [3,1,0,10,0,6,11,8,0,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step128928 : Forces 14 118 13 [3,1,12,10,0,6,11,8,0,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step128929 : Forces 14 118 13 [3,1,0,10,12,6,11,8,0,0,9,5,2] [] Required := by
  refine priced 10002 [(833,p 0x36b94940949c4a4c24418820c2),(834,p 0x1b5494a04a4e24418820c2)] ?_
  decide +kernel

theorem step158645 : Forces 14 118 14 [3,1,0,10,0,6,11,8,12,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158646 : Forces 14 118 14 [3,1,13,10,0,6,11,8,12,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step158647 : Forces 14 118 14 [3,1,0,10,13,6,11,8,12,0,9,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step158648 : Forces 14 118 14 [3,1,0,10,0,6,11,8,12,13,9,5,2] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step128930 : Forces 14 118 13 [3,1,0,10,0,6,11,8,12,0,9,5,2] [] Required := by
  refine splitGap ?_ step158645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158646⟩, True.intro⟩, step158647⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158648⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128931 : Forces 14 118 13 [3,1,0,10,0,6,11,8,0,12,9,5,2] [] Required := by
  refine priced 10002 [(196,p 0x6cd4a05a4e29262641482c518828c2),(1373,p 0x2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step80839 : Forces 14 118 12 [3,1,0,10,0,6,11,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step128927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128928⟩, True.intro⟩, step128929⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128930⟩, step128931⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128932 : Forces 14 118 13 [3,1,0,10,0,6,0,8,11,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step128933 : Forces 14 118 13 [3,1,12,10,0,6,0,8,11,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step158649 : Forces 14 118 14 [3,1,0,10,12,6,0,8,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step158650 : Forces 14 118 14 [3,1,13,10,12,6,0,8,11,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step158651 : Forces 14 118 14 [3,1,0,10,12,6,13,8,11,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step158652 : Forces 14 118 14 [3,1,0,10,12,6,0,8,11,13,9,5,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step128934 : Forces 14 118 13 [3,1,0,10,12,6,0,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step158649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158650⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158651⟩, True.intro⟩, True.intro⟩, step158652⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158653 : Forces 14 118 14 [3,1,0,10,0,6,12,8,11,0,9,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158654 : Forces 14 118 14 [3,1,13,10,0,6,12,8,11,0,9,5,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step158655 : Forces 14 118 14 [3,1,0,10,13,6,12,8,11,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step158656 : Forces 14 118 14 [3,1,0,10,0,6,12,8,11,13,9,5,2] [] Required := by
  refine priced 20 [(1,p 0x2239482c418820c2),(1,p 0x1e39482c418820c2),(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step128935 : Forces 14 118 13 [3,1,0,10,0,6,12,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step158653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158654⟩, True.intro⟩, step158655⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158656⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128936 : Forces 14 118 13 [3,1,0,10,0,6,0,8,11,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step80840 : Forces 14 118 12 [3,1,0,10,0,6,0,8,11,0,9,5,2] [] Required := by
  refine splitGap ?_ step128932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128933⟩, True.intro⟩, step128934⟩, True.intro⟩, step128935⟩, True.intro⟩, True.intro⟩, step128936⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80841 : Forces 14 118 12 [3,1,0,10,0,6,0,8,0,11,9,5,2] [] Required := by
  refine priced 10003 [(278,p 0xd9a941728e626414834618830c2),(278,p 0xb94941320e61e314824418820c2),(555,p 0xa94941320e61e314824418820c2),(278,p 0xa94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step42312 : Forces 14 118 11 [3,1,0,10,0,6,0,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step80836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80837⟩, True.intro⟩, step80838⟩, True.intro⟩, step80839⟩, True.intro⟩, step80840⟩, step80841⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42313 : Forces 14 118 11 [3,1,0,0,10,6,0,8,0,0,9,5,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step42314 : Forces 14 118 11 [3,1,0,0,0,6,10,8,0,0,9,5,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step80842 : Forces 14 118 12 [3,1,0,0,0,6,0,8,10,0,9,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step80843 : Forces 14 118 12 [3,1,11,0,0,6,0,8,10,0,9,5,2] [] Required := by
  refine priced 10000 [(588,p 0x1b2d4914a41320e61a58841842082102),(2353,p 0x14a5111ce61a2108),(3530,p 0x294a162108)] ?_
  decide +kernel

theorem step128937 : Forces 14 118 13 [3,1,0,11,0,6,0,8,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step128938 : Forces 14 118 13 [3,1,12,11,0,6,0,8,10,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step128939 : Forces 14 118 13 [3,1,0,11,12,6,0,8,10,0,9,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step128940 : Forces 14 118 13 [3,1,0,11,0,6,12,8,10,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step128941 : Forces 14 118 13 [3,1,0,11,0,6,0,8,10,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step80844 : Forces 14 118 12 [3,1,0,11,0,6,0,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step128937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128938⟩, True.intro⟩, step128939⟩, True.intro⟩, step128940⟩, True.intro⟩, True.intro⟩, step128941⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128942 : Forces 14 118 13 [3,1,0,0,11,6,0,8,10,0,9,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step128943 : Forces 14 118 13 [3,1,12,0,11,6,0,8,10,0,9,5,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step128944 : Forces 14 118 13 [3,1,0,12,11,6,0,8,10,0,9,5,2] [] Required := by
  refine priced 10003 [(741,p 0xd9aa48d520a92730939441c834618830c2),(370,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step128945 : Forces 14 118 13 [3,1,0,0,11,6,12,8,10,0,9,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step128946 : Forces 14 118 13 [3,1,0,0,11,6,0,8,10,12,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step80845 : Forces 14 118 12 [3,1,0,0,11,6,0,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step128942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128943⟩, step128944⟩, True.intro⟩, True.intro⟩, step128945⟩, True.intro⟩, True.intro⟩, step128946⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80846 : Forces 14 118 12 [3,1,0,0,0,6,11,8,10,0,9,5,2] [] Required := by
  refine priced 8 [(1,p 0x6cb524529044d24418820c2),(1,p 0x294a1a48e18c4)] ?_
  decide +kernel

theorem step80847 : Forces 14 118 12 [3,1,0,0,0,6,0,8,10,11,9,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step42315 : Forces 14 118 11 [3,1,0,0,0,6,0,8,10,0,9,5,2] [] Required := by
  refine splitGap ?_ step80842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80843⟩, step80844⟩, step80845⟩, True.intro⟩, step80846⟩, True.intro⟩, True.intro⟩, step80847⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42316 : Forces 14 118 11 [3,1,0,0,0,6,0,8,0,10,9,5,2] [] Required := by
  refine priced 10000 [(909,p 0x1729282641cc3cd24418820c2),(455,p 0x1729282641cc3cd24418818c2),(454,p 0x1529282241cc34d24418818c2)] ?_
  decide +kernel

theorem step22470 : Forces 14 118 10 [3,1,0,0,0,6,0,8,0,0,9,5,2] [] Required := by
  refine splitGap ?_ step42310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42311⟩, step42312⟩, step42313⟩, True.intro⟩, step42314⟩, True.intro⟩, step42315⟩, step42316⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22471 : Forces 14 118 10 [3,1,0,0,0,6,0,0,8,0,0,5,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa49cc44f34518828c2),(2,p 0x1b6ca524aa641cc3cd24418820c2),(2,p 0x6ca5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step22472 : Forces 14 118 10 [3,1,9,0,0,6,0,0,8,0,0,5,2] [] Required := by
  refine priced 10001 [(1667,p 0xdae52924d11ce61a58841842082102),(1666,p 0xcaa52924cf1ce61a2108),(1667,p 0x529444739c294a)] ?_
  decide +kernel

theorem step42317 : Forces 14 118 11 [3,1,0,9,0,6,0,0,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e622394834518828c2),(2,p 0xdb6529255320e61e314824418820c2),(2,p 0xd94a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step42318 : Forces 14 118 11 [3,1,10,9,0,6,0,0,8,0,0,5,2] [] Required := by
  refine priced 4 [(1,p 0xdae52924d11ce61a3148),(1,p 0xa5284210)] ?_
  decide +kernel

theorem step42319 : Forces 14 118 11 [3,1,0,9,10,6,0,0,8,0,0,5,2] [] Required := by
  refine priced 9995 [(312,p 0x6db35492ea92730939439c834618830c2),(313,p 0x6db35492ea92730839439c834518828c2),(312,p 0x6db35492e992730839439c834518828c2),(625,p 0xb5ac4210)] ?_
  decide +kernel

theorem step80848 : Forces 14 118 12 [3,1,0,9,0,6,10,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step80849 : Forces 14 118 12 [3,1,11,9,0,6,10,0,8,0,0,5,2] [] Required := by
  refine priced 4 [(1,p 0x36b94a49321071a2948),(1,p 0x14a508420294a)] ?_
  decide +kernel

theorem step80850 : Forces 14 118 12 [3,1,0,9,11,6,10,0,8,0,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x36d9aa4952907128309414420834618830c2),(1,p 0x1b6cd524a948389418420a2c518820c2)] ?_
  decide +kernel

theorem step128947 : Forces 14 118 13 [3,1,0,9,0,6,10,11,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step128948 : Forces 14 118 13 [3,1,12,9,0,6,10,11,8,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step128949 : Forces 14 118 13 [3,1,0,9,12,6,10,11,8,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step128950 : Forces 14 118 13 [3,1,0,9,0,6,10,11,8,12,0,5,2] [] Required := by
  refine priced 9997 [(333,p 0x6cd5a86ad22d6826414834618830c2),(667,p 0x366ad42d691e314824418820c2),(333,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step128951 : Forces 14 118 13 [3,1,0,9,0,6,10,11,8,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step80851 : Forces 14 118 12 [3,1,0,9,0,6,10,11,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step128947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128948⟩, True.intro⟩, step128949⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128950⟩, step128951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80852 : Forces 14 118 12 [3,1,0,9,0,6,10,0,8,11,0,5,2] [] Required := by
  refine priced 17 [(1,p 0x366ad435692e520e290622394834618828c2),(1,p 0x366ad42d692a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step80853 : Forces 14 118 12 [3,1,0,9,0,6,10,0,8,0,11,5,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step42320 : Forces 14 118 11 [3,1,0,9,0,6,10,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step80848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80849⟩, True.intro⟩, step80850⟩, True.intro⟩, True.intro⟩, step80851⟩, True.intro⟩, step80852⟩, step80853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80854 : Forces 14 118 12 [3,1,0,9,0,6,0,10,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step80855 : Forces 14 118 12 [3,1,11,9,0,6,0,10,8,0,0,5,2] [] Required := by
  refine priced 40 [(1,p 0x36d9aa48b520a9473131ca40c51862883142),(2,p 0x6d7294914a41320e61a3148),(4,p 0x36b94a4911ce61a2948),(2,p 0x36a94a4911ce61a2948)] ?_
  decide +kernel

theorem step80856 : Forces 14 118 12 [3,1,0,9,11,6,0,10,8,0,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0x36d9aa48b520a92730939441c834618830c2),(454,p 0x36d9aa48b520a92730839439c834518828c2)] ?_
  decide +kernel

theorem step128952 : Forces 14 118 13 [3,1,0,9,0,6,11,10,8,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step128953 : Forces 14 118 13 [3,1,12,9,0,6,11,10,8,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step128954 : Forces 14 118 13 [3,1,0,9,12,6,11,10,8,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step128955 : Forces 14 118 13 [3,1,0,9,0,6,11,10,8,12,0,5,2] [] Required := by
  refine priced 9997 [(333,p 0x6cd5a86ad22d6826414834618830c2),(667,p 0x366ad42d691e314824418820c2),(333,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step128956 : Forces 14 118 13 [3,1,0,9,0,6,11,10,8,0,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step80857 : Forces 14 118 12 [3,1,0,9,0,6,11,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step128952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128953⟩, True.intro⟩, step128954⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128955⟩, step128956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80858 : Forces 14 118 12 [3,1,0,9,0,6,0,10,8,11,0,5,2] [] Required := by
  refine priced 10003 [(185,p 0x366ad435691ab41528e626414834618830c2),(371,p 0x366ad435691ab41528e622394834618830c2),(370,p 0x1b356a16b49324e61e314824418820c2),(185,p 0xd96b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step80859 : Forces 14 118 12 [3,1,0,9,0,6,0,10,8,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step42321 : Forces 14 118 11 [3,1,0,9,0,6,0,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step80854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80855⟩, True.intro⟩, step80856⟩, True.intro⟩, step80857⟩, True.intro⟩, True.intro⟩, step80858⟩, step80859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42322 : Forces 14 118 11 [3,1,0,9,0,6,0,0,8,10,0,5,2] [] Required := by
  refine priced 10003 [(556,p 0x6cd5a86ad25d528e622394834618830c2),(555,p 0x6cd5a862d255324e61e314824418820c2)] ?_
  decide +kernel

theorem step80860 : Forces 14 118 12 [3,1,0,9,0,6,0,0,8,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step80861 : Forces 14 118 12 [3,1,11,9,0,6,0,0,8,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step80862 : Forces 14 118 12 [3,1,0,9,11,6,0,0,8,0,10,5,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step80863 : Forces 14 118 12 [3,1,0,9,0,6,11,0,8,0,10,5,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step128957 : Forces 14 118 13 [3,1,0,9,0,6,0,11,8,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step128958 : Forces 14 118 13 [3,1,12,9,0,6,0,11,8,0,10,5,2] [] Required := by
  refine priced 10002 [(667,p 0x1b294914a41320e61e3148),(1333,p 0xc94a4911ce61a3148),(667,p 0x5294447398314a)] ?_
  decide +kernel

theorem step128959 : Forces 14 118 13 [3,1,0,9,12,6,0,11,8,0,10,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9aa48c520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step158657 : Forces 14 118 14 [3,1,0,9,0,6,12,11,8,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step158658 : Forces 14 118 14 [3,1,13,9,0,6,12,11,8,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step158659 : Forces 14 118 14 [3,1,0,9,13,6,12,11,8,0,10,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step158660 : Forces 14 118 14 [3,1,0,9,0,6,12,11,8,13,10,5,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step128960 : Forces 14 118 13 [3,1,0,9,0,6,12,11,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step158657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158658⟩, True.intro⟩, step158659⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158660⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128961 : Forces 14 118 13 [3,1,0,9,0,6,0,11,8,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step80864 : Forces 14 118 12 [3,1,0,9,0,6,0,11,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step128957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128958⟩, True.intro⟩, step128959⟩, True.intro⟩, step128960⟩, True.intro⟩, True.intro⟩, step128961⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80865 : Forces 14 118 12 [3,1,0,9,0,6,0,0,8,11,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step42323 : Forces 14 118 11 [3,1,0,9,0,6,0,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step80860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80861⟩, True.intro⟩, step80862⟩, True.intro⟩, step80863⟩, step80864⟩, True.intro⟩, step80865⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22473 : Forces 14 118 10 [3,1,0,9,0,6,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step42317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42318⟩, True.intro⟩, step42319⟩, True.intro⟩, step42320⟩, step42321⟩, True.intro⟩, step42322⟩, step42323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42324 : Forces 14 118 11 [3,1,0,0,9,6,0,0,8,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e610728f34518828c2),(2,p 0xdb6529255320e60e728d24418820c2),(2,p 0x1b294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step42325 : Forces 14 118 11 [3,1,10,0,9,6,0,0,8,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x6db35492ea92730939478c41862082902),(1,p 0x36a94a4933c73982108)] ?_
  decide +kernel

theorem step42326 : Forces 14 118 11 [3,1,0,10,9,6,0,0,8,0,0,5,2] [] Required := by
  refine priced 9995 [(312,p 0x6db35492ea92730939439c834618830c2),(313,p 0x6db35492ea92730839439c834518828c2),(312,p 0x6db35492e992730839439c834518828c2),(625,p 0xb5ac4210)] ?_
  decide +kernel

theorem step80866 : Forces 14 118 12 [3,1,0,0,9,6,10,0,8,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step80867 : Forces 14 118 12 [3,1,11,0,9,6,10,0,8,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step80868 : Forces 14 118 12 [3,1,0,11,9,6,10,0,8,0,0,5,2] [] Required := by
  refine priced 20 [(1,p 0x36d9aa4952907128309414420834618830c2),(1,p 0x1b6cd524a948389418420a2c518820c2)] ?_
  decide +kernel

theorem step80869 : Forces 14 118 12 [3,1,0,0,9,6,10,11,8,0,0,5,2] [] Required := by
  refine priced 10006 [(556,p 0x1b6cd5246a90294714a31134618830c2),(1111,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step128962 : Forces 14 118 13 [3,1,0,0,9,6,10,0,8,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step128963 : Forces 14 118 13 [3,1,12,0,9,6,10,0,8,11,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step128964 : Forces 14 118 13 [3,1,0,12,9,6,10,0,8,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step128965 : Forces 14 118 13 [3,1,0,0,9,6,10,12,8,11,0,5,2] [] Required := by
  refine priced 10003 [(755,p 0x366ad435691ab40f34618830c2),(188,p 0xd96b5091c318818c2),(189,p 0x2d6b0e18c4)] ?_
  decide +kernel

theorem step128966 : Forces 14 118 13 [3,1,0,0,9,6,10,0,8,11,12,5,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step80870 : Forces 14 118 12 [3,1,0,0,9,6,10,0,8,11,0,5,2] [] Required := by
  refine splitGap ?_ step128962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128963⟩, step128964⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128965⟩, True.intro⟩, True.intro⟩, step128966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80871 : Forces 14 118 12 [3,1,0,0,9,6,10,0,8,0,11,5,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step42327 : Forces 14 118 11 [3,1,0,0,9,6,10,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step80866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80867⟩, step80868⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80869⟩, True.intro⟩, step80870⟩, step80871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42328 : Forces 14 118 11 [3,1,0,0,9,6,0,10,8,0,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x6db35491aa41528e612729134618830c2),(1,p 0x6db35491aa41524e612728f34618830c2),(3,p 0x1b54a52488e730b1c318818c2)] ?_
  decide +kernel

theorem step80872 : Forces 14 118 12 [3,1,0,0,9,6,0,0,8,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step80873 : Forces 14 118 12 [3,1,11,0,9,6,0,0,8,10,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step80874 : Forces 14 118 12 [3,1,0,11,9,6,0,0,8,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step128967 : Forces 14 118 13 [3,1,0,0,9,6,11,0,8,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step128968 : Forces 14 118 13 [3,1,12,0,9,6,11,0,8,10,0,5,2] [] Required := by
  refine priced 10002 [(811,p 0x1b356a1ab497290712830941478c41862082902),(270,p 0xd96b5084202108),(811,p 0xb5ac4210)] ?_
  decide +kernel

theorem step128969 : Forces 14 118 13 [3,1,0,12,9,6,11,0,8,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step128970 : Forces 14 118 13 [3,1,0,0,9,6,11,12,8,10,0,5,2] [] Required := by
  refine priced 10003 [(755,p 0x366ad435691ab40f34618830c2),(188,p 0xd96b5091c318818c2),(189,p 0x2d6b0e18c4)] ?_
  decide +kernel

theorem step128971 : Forces 14 118 13 [3,1,0,0,9,6,11,0,8,10,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step80875 : Forces 14 118 12 [3,1,0,0,9,6,11,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step128967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128968⟩, step128969⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128970⟩, True.intro⟩, True.intro⟩, step128971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80876 : Forces 14 118 12 [3,1,0,0,9,6,0,11,8,10,0,5,2] [] Required := by
  refine priced 80 [(2,p 0x366ad435691ab41528e612728f34618830c2),(3,p 0x366ad4356918b41528e612728f34618830c2),(1,p 0x366ad4356918b41524e612728f34618828c2),(3,p 0x6cb5a888e73091c318818c2)] ?_
  decide +kernel

theorem step80877 : Forces 14 118 12 [3,1,0,0,9,6,0,0,8,10,11,5,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step42329 : Forces 14 118 11 [3,1,0,0,9,6,0,0,8,10,0,5,2] [] Required := by
  refine splitGap ?_ step80872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80873⟩, step80874⟩, True.intro⟩, True.intro⟩, step80875⟩, step80876⟩, True.intro⟩, True.intro⟩, step80877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42330 : Forces 14 118 11 [3,1,0,0,9,6,0,0,8,0,10,5,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step22474 : Forces 14 118 10 [3,1,0,0,9,6,0,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step42324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42325⟩, step42326⟩, True.intro⟩, True.intro⟩, step42327⟩, step42328⟩, True.intro⟩, step42329⟩, step42330⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
