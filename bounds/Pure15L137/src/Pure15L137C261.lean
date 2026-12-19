import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6994 : Forces 15 137 11 [1,6,9,0,0,4,0,8,0,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3aebac96941524e62278c41852082902),(2,p 0x3aeaeb94941320e61e68841842082102),(2,p 0x3abaaa9294111ce61a2108)] ?_
  decide +kernel

theorem step6995 : Forces 15 137 11 [1,6,9,10,0,4,0,8,0,0,0,0,3,2] [] Required := by
  refine priced 4 [(1,p 0x3acaea94941120e61a3148)] ?_
  decide +kernel

theorem step6996 : Forces 15 137 11 [1,6,9,0,10,4,0,8,0,0,0,0,3,2] [] Required := by
  refine priced 9997 [(526,p 0x1d75d64b4a0a92730939478c41862083102),(263,p 0x1d75d5cb4a0992730839468c41852082902),(264,p 0xeaebaa4a504473982108),(263,p 0xeaeaa64a503c73982108),(789,p 0x6575494a439ce)] ?_
  decide +kernel

theorem step6997 : Forces 15 137 11 [1,6,9,0,0,4,10,8,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(556,p 0x1d75d5cb4a0524e29262278c41852082902),(555,p 0xebabae525025271e68841842082102),(556,p 0x7575d325281a2108)] ?_
  decide +kernel

theorem step15821 : Forces 15 137 12 [1,6,9,0,0,4,0,8,10,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a41524e62278c41852082902),(2,p 0x1d7572d4914a41320e61e68841842082102),(2,p 0xeaea94a4911ce61a2108)] ?_
  decide +kernel

theorem step15822 : Forces 15 137 12 [1,6,9,11,0,4,0,8,10,0,0,0,3,2] [] Required := by
  refine priced 10003 [(278,p 0xebae9ca48b520a9273111ca40c51862883142),(833,p 0x1d7572d4914a41320e61e3148),(556,p 0x1d5d7294914a41120e61a3148)] ?_
  decide +kernel

theorem step15823 : Forces 15 137 12 [1,6,9,0,11,4,0,8,10,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step15824 : Forces 15 137 12 [1,6,9,0,0,4,11,8,10,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step27647 : Forces 15 137 13 [1,6,9,0,0,4,0,8,10,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e62278c41852082902),(2,p 0x75d2d6a16b49320e61e68841842082102),(2,p 0xe96b5911ce61a2108)] ?_
  decide +kernel

theorem step27648 : Forces 15 137 13 [1,6,9,12,0,4,0,8,10,11,0,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step27649 : Forces 15 137 13 [1,6,9,0,12,4,0,8,10,11,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step27650 : Forces 15 137 13 [1,6,9,0,0,4,12,8,10,11,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step27651 : Forces 15 137 13 [1,6,9,0,0,4,0,8,10,11,12,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x74e62c7314398918c41728e62678c41862083102),(1,p 0x1d398b18c51324e61e68a41842082102)] ?_
  decide +kernel

theorem step27652 : Forces 15 137 13 [1,6,9,0,0,4,0,8,10,11,0,12,3,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step15825 : Forces 15 137 12 [1,6,9,0,0,4,0,8,10,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step27647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27648⟩, step27649⟩, True.intro⟩, step27650⟩, True.intro⟩, True.intro⟩, True.intro⟩, step27651⟩, step27652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27653 : Forces 15 137 13 [1,6,9,0,0,4,0,8,10,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e62278c41852082902),(2,p 0xe9cc5972d4914a41320e61e68841842082102),(2,p 0xe630a94a4911ce61a2108)] ?_
  decide +kernel

theorem step27654 : Forces 15 137 13 [1,6,9,12,0,4,0,8,10,0,11,0,3,2] [] Required := by
  refine priced 10002 [(357,p 0x74e62ce98a48b520a9273111ca40c51862883142),(1072,p 0xe9cc5972d4914a41320e61e3148)] ?_
  decide +kernel

theorem step27655 : Forces 15 137 13 [1,6,9,0,12,4,0,8,10,0,11,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step27656 : Forces 15 137 13 [1,6,9,0,0,4,12,8,10,0,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step27657 : Forces 15 137 13 [1,6,9,0,0,4,0,8,10,12,11,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x74e62c7314398918c41728e62678c41862083102),(1,p 0x1d398b18c51324e61e68a41842082102)] ?_
  decide +kernel

theorem step27658 : Forces 15 137 13 [1,6,9,0,0,4,0,8,10,0,11,12,3,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step15826 : Forces 15 137 12 [1,6,9,0,0,4,0,8,10,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step27653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27654⟩, step27655⟩, True.intro⟩, step27656⟩, True.intro⟩, True.intro⟩, step27657⟩, True.intro⟩, step27658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15827 : Forces 15 137 12 [1,6,9,0,0,4,0,8,10,0,0,11,3,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step6998 : Forces 15 137 11 [1,6,9,0,0,4,0,8,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step15821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15822⟩, step15823⟩, True.intro⟩, step15824⟩, True.intro⟩, True.intro⟩, step15825⟩, step15826⟩, step15827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15828 : Forces 15 137 12 [1,6,9,0,0,4,0,8,0,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e62278c41852082902),(2,p 0x1d74b5a8b94941320e61e68841842082102),(2,p 0x74b5aca9294111ce61a2108)] ?_
  decide +kernel

theorem step15829 : Forces 15 137 12 [1,6,9,11,0,4,0,8,0,10,0,0,3,2] [] Required := by
  refine priced 4 [(1,p 0x1d64b5a8a94941120e61a3148)] ?_
  decide +kernel

theorem step15830 : Forces 15 137 12 [1,6,9,0,11,4,0,8,0,10,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step15831 : Forces 15 137 12 [1,6,9,0,0,4,11,8,0,10,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step27659 : Forces 15 137 13 [1,6,9,0,0,4,0,8,11,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e62278c41852082902),(2,p 0x75d2d6a16b49320e61e68841842082102),(2,p 0xe96b5911ce61a2108)] ?_
  decide +kernel

theorem step27660 : Forces 15 137 13 [1,6,9,12,0,4,0,8,11,10,0,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step27661 : Forces 15 137 13 [1,6,9,0,12,4,0,8,11,10,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step27662 : Forces 15 137 13 [1,6,9,0,0,4,12,8,11,10,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step27663 : Forces 15 137 13 [1,6,9,0,0,4,0,8,11,10,12,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x3a7316398a1cc49728e62678c41862083102),(1,p 0x1d398b1ac51324e61e68a41842082102)] ?_
  decide +kernel

theorem step27664 : Forces 15 137 13 [1,6,9,0,0,4,0,8,11,10,0,12,3,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step15832 : Forces 15 137 12 [1,6,9,0,0,4,0,8,11,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step27659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27660⟩, step27661⟩, True.intro⟩, step27662⟩, True.intro⟩, True.intro⟩, True.intro⟩, step27663⟩, step27664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27665 : Forces 15 137 13 [1,6,9,0,0,4,0,8,0,10,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc58e628c96941524e62278c41852082902),(2,p 0x74e62cb94941320e61e68841842082102),(2,p 0xe630a9294111ce61a2108)] ?_
  decide +kernel

theorem step27666 : Forces 15 137 13 [1,6,9,12,0,4,0,8,0,10,11,0,3,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step27667 : Forces 15 137 13 [1,6,9,0,12,4,0,8,0,10,11,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step27668 : Forces 15 137 13 [1,6,9,0,0,4,12,8,0,10,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step27669 : Forces 15 137 13 [1,6,9,0,0,4,0,8,12,10,11,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x3a7316398a1cc49728e62678c41862083102),(1,p 0x1d398b1ac51324e61e68a41842082102)] ?_
  decide +kernel

theorem step27670 : Forces 15 137 13 [1,6,9,0,0,4,0,8,0,10,11,12,3,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step15833 : Forces 15 137 12 [1,6,9,0,0,4,0,8,0,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step27665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27666⟩, step27667⟩, True.intro⟩, step27668⟩, True.intro⟩, step27669⟩, True.intro⟩, True.intro⟩, step27670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15834 : Forces 15 137 12 [1,6,9,0,0,4,0,8,0,10,0,11,3,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step6999 : Forces 15 137 11 [1,6,9,0,0,4,0,8,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step15828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15829⟩, step15830⟩, True.intro⟩, step15831⟩, True.intro⟩, step15832⟩, True.intro⟩, step15833⟩, step15834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15835 : Forces 15 137 12 [1,6,9,0,0,4,0,8,0,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96941524e62278c41852082902),(2,p 0x1d398b2eb94941320e61e68841842082102),(2,p 0x398c2aa9294111ce61a2108)] ?_
  decide +kernel

theorem step15836 : Forces 15 137 12 [1,6,9,11,0,4,0,8,0,0,10,0,3,2] [] Required := by
  refine priced 10002 [(357,p 0xe9cc59d64b4a0a9273111ca40c51862883142),(1072,p 0x1d398b2eb94941320e61e3148)] ?_
  decide +kernel

theorem step15837 : Forces 15 137 12 [1,6,9,0,11,4,0,8,0,0,10,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step15838 : Forces 15 137 12 [1,6,9,0,0,4,11,8,0,0,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step27671 : Forces 15 137 13 [1,6,9,0,0,4,0,8,11,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e62278c41852082902),(2,p 0xe9cc5972d4914a41320e61e68841842082102),(2,p 0xe630a94a4911ce61a2108)] ?_
  decide +kernel

theorem step27672 : Forces 15 137 13 [1,6,9,12,0,4,0,8,11,0,10,0,3,2] [] Required := by
  refine priced 10002 [(357,p 0x74e62ce98a48b520a9273111ca40c51862883142),(1072,p 0xe9cc5972d4914a41320e61e3148)] ?_
  decide +kernel

theorem step27673 : Forces 15 137 13 [1,6,9,0,12,4,0,8,11,0,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step27674 : Forces 15 137 13 [1,6,9,0,0,4,12,8,11,0,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step27675 : Forces 15 137 13 [1,6,9,0,0,4,0,8,11,12,10,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x3a7316398a1cc49728e62678c41862083102),(1,p 0x1d398b1ac51324e61e68a41842082102)] ?_
  decide +kernel

theorem step27676 : Forces 15 137 13 [1,6,9,0,0,4,0,8,11,0,10,12,3,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step15839 : Forces 15 137 12 [1,6,9,0,0,4,0,8,11,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step27671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27672⟩, step27673⟩, True.intro⟩, step27674⟩, True.intro⟩, True.intro⟩, step27675⟩, True.intro⟩, step27676⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27677 : Forces 15 137 13 [1,6,9,0,0,4,0,8,0,11,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc58e628c96941524e62278c41852082902),(2,p 0x74e62cb94941320e61e68841842082102),(2,p 0xe630a9294111ce61a2108)] ?_
  decide +kernel

theorem step27678 : Forces 15 137 13 [1,6,9,12,0,4,0,8,0,11,10,0,3,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step27679 : Forces 15 137 13 [1,6,9,0,12,4,0,8,0,11,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step27680 : Forces 15 137 13 [1,6,9,0,0,4,12,8,0,11,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step27681 : Forces 15 137 13 [1,6,9,0,0,4,0,8,12,11,10,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x3a7316398a1cc49728e62678c41862083102),(1,p 0x1d398b1ac51324e61e68a41842082102)] ?_
  decide +kernel

theorem step27682 : Forces 15 137 13 [1,6,9,0,0,4,0,8,0,11,10,12,3,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step15840 : Forces 15 137 12 [1,6,9,0,0,4,0,8,0,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step27677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27678⟩, step27679⟩, True.intro⟩, step27680⟩, True.intro⟩, step27681⟩, True.intro⟩, True.intro⟩, step27682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15841 : Forces 15 137 12 [1,6,9,0,0,4,0,8,0,0,10,11,3,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step7000 : Forces 15 137 11 [1,6,9,0,0,4,0,8,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step15835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15836⟩, step15837⟩, True.intro⟩, step15838⟩, True.intro⟩, step15839⟩, step15840⟩, True.intro⟩, step15841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7001 : Forces 15 137 11 [1,6,9,0,0,4,0,8,0,0,0,10,3,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step2888 : Forces 15 137 10 [1,6,9,0,0,4,0,8,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step6994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step6995⟩, step6996⟩, True.intro⟩, step6997⟩, True.intro⟩, step6998⟩, step6999⟩, step7000⟩, step7001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2889 : Forces 15 137 10 [1,6,0,9,0,4,0,8,0,0,0,0,3,2] [] Required := by
  refine priced 42 [(1,p 0x3aebae96941528e622414834618830c2),(1,p 0x3aebad96941528e622414834618830c2),(1,p 0x3aeb2b94941324e61e314824418820c2),(1,p 0x3aeaea94941320e61e314824418820c2),(1,p 0x3aeaea94941320e61a314824418820c2)] ?_
  decide +kernel

theorem step2890 : Forces 15 137 10 [1,6,0,0,9,4,0,8,0,0,0,0,3,2] [] Required := by
  refine priced 10000 [(257,p 0x3aebae96941528e612728f34618830c2),(314,p 0x3aebac96941528e612728f34618830c2),(58,p 0x3aebab96941324e610728d34518828c2),(171,p 0x3aebab94941324e610728d2c418820c2),(57,p 0x3aeaea92941120e60e728d24318818c2),(114,p 0x3aeaea92941120e60e728b24318818c2),(229,p 0x1d5d54c94a078e73091c318818c2)] ?_
  decide +kernel

theorem step2891 : Forces 15 137 10 [1,6,0,0,0,4,9,8,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(476,p 0x3aebab96940a49c524c44f2c518828c2),(238,p 0x3aebab96940a49c4a4c44f2c518828c2),(238,p 0x3aeaea94940949c4a4c44d24418820c2),(238,p 0x1d75754a4a04a4e3cb24418820c2),(239,p 0xeaeba64a503491c318818c2)] ?_
  decide +kernel

theorem step7002 : Forces 15 137 11 [1,6,0,0,0,4,0,8,9,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62922d482a49cc44f34518828c2),(2,p 0x3aeae5a9229482641cc3cd24418820c2),(2,p 0x1d5d529492239cc3491c318818c2)] ?_
  decide +kernel

theorem step7003 : Forces 15 137 11 [1,6,10,0,0,4,0,8,9,0,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step7004 : Forces 15 137 11 [1,6,0,10,0,4,0,8,9,0,0,0,3,2] [] Required := by
  refine priced 10003 [(208,p 0x1d75d39491aa41528e626414834618830c2),(209,p 0x1d75d394916a41528e626414834618830c2),(416,p 0x1d7572d4914a41320e61e314824418820c2),(417,p 0x1d6d7294914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step7005 : Forces 15 137 11 [1,6,0,0,10,4,0,8,9,0,0,0,3,2] [] Required := by
  refine priced 33 [(1,p 0x1d75d394918a41528e612728f34618830c2),(1,p 0x1d75d354916a41524e612728f34618830c2),(1,p 0x1d7572d4914a41324e610728d24418820c2),(1,p 0x1d5ca52878e73091c318818c2)] ?_
  decide +kernel

theorem step7006 : Forces 15 137 11 [1,6,0,0,0,4,10,8,9,0,0,0,3,2] [] Required := by
  refine priced 10003 [(14,p 0x1d75d394918a40b51c5a8c4d13c718838c2),(94,p 0x1d75d394918a40a51c528c4d13c718838c2),(89,p 0x1d75d394918a40a51c528c4d134618830c2),(71,p 0x1d75d394918a40a51c528c4cf34618830c2),(108,p 0x1d75d394916a40a51c528c4cf34618830c2),(56,p 0x1d75d354916a40a51c528c3cd34618830c2),(606,p 0x75d5cb52452903cd24418820c2),(56,p 0x3adae5a923491c318818c2),(230,p 0x3abaa52923491c318818c2)] ?_
  decide +kernel

theorem step7007 : Forces 15 137 11 [1,6,0,0,0,4,0,8,9,10,0,0,3,2] [] Required := by
  refine priced 40 [(1,p 0x1d74e5a872d231682a51cc4cf34618830c2),(1,p 0x1d74e5a872d22d682a51cc4cf34618830c2),(2,p 0xeba5ad42d692649cc3cd24418820c2),(1,p 0x1d2d6b1e39cc34924318818c2)] ?_
  decide +kernel

theorem step7008 : Forces 15 137 11 [1,6,0,0,0,4,0,8,9,0,10,0,3,2] [] Required := by
  refine priced 10003 [(156,p 0x1d398b3a729231482a51cc4cf34618830c2),(313,p 0x1d398b3a72922d482a51cc4cf34618830c2),(312,p 0x1d398b2e5a9229482649cc3cd24418820c2),(313,p 0x1d398b2e5a9229482641cc3cd24418820c2),(156,p 0x7318294a1e39cc3491c318818c2)] ?_
  decide +kernel

theorem step7009 : Forces 15 137 11 [1,6,0,0,0,4,0,8,9,0,0,10,3,2] [] Required := by
  refine priced 10005 [(407,p 0xeba729231482a51cc4d134618830c2),(325,p 0xeb25a9229482649cc3cd24418820c2),(162,p 0xeae529229482641cc3cd24418820c2),(163,p 0xeae529229482641cc34d24418820c2),(244,p 0x5d529491e39cc3491c318818c2),(162,p 0x5ca52839ce3491c318818c2)] ?_
  decide +kernel

theorem step2892 : Forces 15 137 10 [1,6,0,0,0,4,0,8,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step7002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7003⟩, step7004⟩, step7005⟩, True.intro⟩, step7006⟩, True.intro⟩, True.intro⟩, step7007⟩, step7008⟩, step7009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7010 : Forces 15 137 11 [1,6,0,0,0,4,0,8,0,9,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5192d282a49cc44f34518828c2),(2,p 0x3ae96b51729282641cc3cd24418820c2),(2,p 0xe96b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step15842 : Forces 15 137 12 [1,6,10,0,0,4,0,8,0,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e62278c41852082902),(2,p 0x1d74b5a8b94941320e61e68841842082102),(2,p 0x74b5aca9294111ce61a2108)] ?_
  decide +kernel

theorem step15843 : Forces 15 137 12 [1,6,10,11,0,4,0,8,0,9,0,0,3,2] [] Required := by
  refine priced 10002 [(435,p 0xeba72d45cb4a0a9473111ca40c51862883142),(435,p 0x1d74b5a8b94941120e61a3148),(869,p 0x1d64b5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step27683 : Forces 15 137 13 [1,6,10,0,11,4,0,8,0,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0a92730839478c41852082902),(2,p 0xeba5ad45ca4a0990730739468841842082102),(2,p 0x1d2d6b2a4a504473982108)] ?_
  decide +kernel

theorem step27684 : Forces 15 137 13 [1,6,10,12,11,4,0,8,0,9,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xeba72d464b4a0a92730839439c8),(2,p 0x75d2d6a2e52504c839839ca),(2,p 0xe96b59525282239cc)] ?_
  decide +kernel

theorem step27685 : Forces 15 137 13 [1,6,10,0,11,4,12,8,0,9,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step27686 : Forces 15 137 13 [1,6,10,0,11,4,0,8,12,9,0,0,3,2] [] Required := by
  refine priced 10000 [(364,p 0x75d396a1cb48c5a0a94730939478c41862083102),(363,p 0x75d396a18b48b5a0a94730939478c41862083102),(364,p 0xeae5ad44473982108),(182,p 0xe96b58739c2108)] ?_
  decide +kernel

theorem step27687 : Forces 15 137 13 [1,6,10,0,11,4,0,8,0,9,12,0,3,2] [] Required := by
  refine priced 9999 [(952,p 0x74e62c73145cb4a0a92730839468c41852082902),(477,p 0x398c2a4a504473982108)] ?_
  decide +kernel

theorem step27688 : Forces 15 137 13 [1,6,10,0,11,4,0,8,0,9,0,12,3,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step15844 : Forces 15 137 12 [1,6,10,0,11,4,0,8,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step27683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27684⟩, True.intro⟩, True.intro⟩, step27685⟩, True.intro⟩, step27686⟩, True.intro⟩, step27687⟩, step27688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15845 : Forces 15 137 12 [1,6,10,0,0,4,11,8,0,9,0,0,3,2] [] Required := by
  refine priced 33 [(2,p 0xeba72d45cb4a0524e29262278c41852082902),(1,p 0xeba72d45ca4a04a4e25262268a41842082102),(2,p 0xeae5ad45494a06922106)] ?_
  decide +kernel

theorem step27689 : Forces 15 137 13 [1,6,10,0,0,4,0,8,11,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e62278c41852082902),(2,p 0x75d2d6a16b49320e61e68841842082102),(2,p 0xe96b5911ce61a2108)] ?_
  decide +kernel

theorem step27690 : Forces 15 137 13 [1,6,10,12,0,4,0,8,11,9,0,0,3,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step27691 : Forces 15 137 13 [1,6,10,0,12,4,0,8,11,9,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step27692 : Forces 15 137 13 [1,6,10,0,0,4,12,8,11,9,0,0,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step27693 : Forces 15 137 13 [1,6,10,0,0,4,0,8,11,9,12,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x3a7316398a1cc49728e62678c41862083102),(1,p 0x1d398b1ac51324e61e68a41842082102)] ?_
  decide +kernel

theorem step27694 : Forces 15 137 13 [1,6,10,0,0,4,0,8,11,9,0,12,3,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step15846 : Forces 15 137 12 [1,6,10,0,0,4,0,8,11,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step27689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27690⟩, step27691⟩, True.intro⟩, step27692⟩, True.intro⟩, True.intro⟩, True.intro⟩, step27693⟩, step27694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15847 : Forces 15 137 12 [1,6,10,0,0,4,0,8,0,9,11,0,3,2] [] Required := by
  refine priced 28 [(1,p 0xe9cc58e628c96941528e62278c41862083102),(1,p 0xe9cc58e628b96941524e62268c41842082102),(1,p 0xe9cc58e628b96941324e62268a41842082102)] ?_
  decide +kernel

theorem step15848 : Forces 15 137 12 [1,6,10,0,0,4,0,8,0,9,0,11,3,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step7011 : Forces 15 137 11 [1,6,10,0,0,4,0,8,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step15842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15843⟩, step15844⟩, True.intro⟩, step15845⟩, True.intro⟩, step15846⟩, True.intro⟩, step15847⟩, step15848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15849 : Forces 15 137 12 [1,6,0,10,0,4,0,8,0,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8c96941524e622394834518828c2),(2,p 0x1d74b5a8b94941320e61e314824418820c2),(2,p 0x1d2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step15850 : Forces 15 137 12 [1,6,11,10,0,4,0,8,0,9,0,0,3,2] [] Required := by
  refine priced 10002 [(435,p 0xeba72d45cb4a0a9473111ca40c51862883142),(435,p 0x1d74b5a8b94941120e61a3148),(869,p 0x1d64b5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step15851 : Forces 15 137 12 [1,6,0,10,11,4,0,8,0,9,0,0,3,2] [] Required := by
  refine priced 33 [(1,p 0xeba72d464b4a0a94730939441c834618830c2),(2,p 0xeba72d464b4a0a92730839439c834518828c2),(1,p 0xc6304a52)] ?_
  decide +kernel

theorem step15852 : Forces 15 137 12 [1,6,0,10,0,4,11,8,0,9,0,0,3,2] [] Required := by
  refine priced 9999 [(538,p 0xeba72d45cb4a0524e292622394834518828c2),(107,p 0xeba72d45cb4a0524e29262239482c418820c2),(323,p 0xeba62d454a4a04a4e25261e314824418820c2),(322,p 0x75d2d6a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step27695 : Forces 15 137 13 [1,6,0,10,0,4,0,8,11,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d4316916b41524e622394834518828c2),(2,p 0x75d2d6a16b49320e61e314824418820c2),(2,p 0x3a5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step27696 : Forces 15 137 13 [1,6,12,10,0,4,0,8,11,9,0,0,3,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step27697 : Forces 15 137 13 [1,6,0,10,12,4,0,8,11,9,0,0,3,2] [] Required := by
  refine priced 10000 [(455,p 0x75d396a18b48b5a0a94730839439c834618830c2),(454,p 0x75d396a18b48b5a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step27698 : Forces 15 137 13 [1,6,0,10,0,4,12,8,11,9,0,0,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step27699 : Forces 15 137 13 [1,6,0,10,0,4,0,8,11,9,12,0,3,2] [] Required := by
  refine priced 61 [(4,p 0x3a7316398a1cc49728e622394834618830c2),(1,p 0x1d398b1cc51524e61e31482c418820c2),(1,p 0xe98c59320e61a294824418820c2)] ?_
  decide +kernel

theorem step27700 : Forces 15 137 13 [1,6,0,10,0,4,0,8,11,9,0,12,3,2] [] Required := by
  refine priced 10004 [(455,p 0x3a72d4396918b41528e626414834618830c2),(151,p 0xe96b51324e61e314824418820c2),(455,p 0xe96b51320e61a314824418820c2),(151,p 0xd96b51320e61a314824418820c2)] ?_
  decide +kernel

theorem step15853 : Forces 15 137 12 [1,6,0,10,0,4,0,8,11,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step27695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27696⟩, True.intro⟩, step27697⟩, True.intro⟩, step27698⟩, True.intro⟩, True.intro⟩, True.intro⟩, step27699⟩, step27700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15854 : Forces 15 137 12 [1,6,0,10,0,4,0,8,0,9,11,0,3,2] [] Required := by
  refine priced 10002 [(278,p 0xe9cc58e628b96941528e622394834618830c2),(278,p 0xe9cc58e628b96941528e622394834518828c2),(555,p 0xe9cc58e628b96941324e61e31482c418820c2)] ?_
  decide +kernel

theorem step27701 : Forces 15 137 13 [1,6,0,10,0,4,0,8,0,9,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step27702 : Forces 15 137 13 [1,6,12,10,0,4,0,8,0,9,0,11,3,2] [] Required := by
  refine priced 11 [(2,p 0x74b5a8a94941120e61a3148),(1,p 0x2d6b2a4a50447398314a)] ?_
  decide +kernel

theorem step27703 : Forces 15 137 13 [1,6,0,10,12,4,0,8,0,9,0,11,3,2] [] Required := by
  refine collision 4 6 11 14 16 ?_
  decide +kernel

theorem step27704 : Forces 15 137 13 [1,6,0,10,0,4,12,8,0,9,0,11,3,2] [] Required := by
  refine collision 5 7 11 14 16 ?_
  decide +kernel

theorem step34863 : Forces 15 137 14 [1,6,0,10,0,4,0,8,12,9,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step34864 : Forces 15 137 14 [1,6,13,10,0,4,0,8,12,9,0,11,3,2] [] Required := by
  refine collision 1 4 7 10 29 ?_
  decide +kernel

theorem step34865 : Forces 15 137 14 [1,6,0,10,13,4,0,8,12,9,0,11,3,2] [] Required := by
  refine priced 51 [(2,p 0x1d396a1cb48b5a0a94730939441c834618830c2),(2,p 0x1d396a1ab48b5a0a94730839439c834618830c2),(1,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step34866 : Forces 15 137 14 [1,6,0,10,0,4,13,8,12,9,0,11,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step34867 : Forces 15 137 14 [1,6,0,10,0,4,0,8,12,9,13,11,3,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step27705 : Forces 15 137 13 [1,6,0,10,0,4,0,8,12,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step34863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34864⟩, True.intro⟩, step34865⟩, True.intro⟩, step34866⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34867⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27706 : Forces 15 137 13 [1,6,0,10,0,4,0,8,0,9,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step15855 : Forces 15 137 12 [1,6,0,10,0,4,0,8,0,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step27701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27702⟩, True.intro⟩, step27703⟩, True.intro⟩, step27704⟩, True.intro⟩, step27705⟩, True.intro⟩, step27706⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7012 : Forces 15 137 11 [1,6,0,10,0,4,0,8,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step15849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15850⟩, True.intro⟩, step15851⟩, True.intro⟩, step15852⟩, True.intro⟩, step15853⟩, True.intro⟩, step15854⟩, step15855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7013 : Forces 15 137 11 [1,6,0,0,10,4,0,8,0,9,0,0,3,2] [] Required := by
  refine priced 34 [(2,p 0x1d74e5a8d96941528e612728f34618830c2),(1,p 0x1d74e5a8b94941324e610728d2c418820c2),(1,p 0xe96b5894a478e73091c318818c2)] ?_
  decide +kernel

theorem step7014 : Forces 15 137 11 [1,6,0,0,0,4,10,8,0,9,0,0,3,2] [] Required := by
  refine priced 10002 [(57,p 0x1d74e5a8e96940b49c5a4c4d144718838c2),(142,p 0x1d74e5a8b96940a49c524c44f34518828c2),(369,p 0x1d74e5a8b94940a49c524c44f34518828c2),(142,p 0x1d74e5a8b94940a49c524c44d24418820c2),(114,p 0x1d74e5a8b94940949c4a4c44d24418820c2),(142,p 0x1d74d5a8b94940949c4a4c44d24418820c2),(57,p 0xeba5ad45ca4a04a4e3cd24418820c2),(312,p 0x7572d6a2a4a5034924318818c2)] ?_
  decide +kernel

theorem step15856 : Forces 15 137 12 [1,6,0,0,0,4,0,8,10,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d22d682a49cc44f34518828c2),(2,p 0xeba5ad42d692641cc3cd24418820c2),(2,p 0x1d2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step15857 : Forces 15 137 12 [1,6,11,0,0,4,0,8,10,9,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step15858 : Forces 15 137 12 [1,6,0,11,0,4,0,8,10,9,0,0,3,2] [] Required := by
  refine priced 42 [(2,p 0xeba72d4396918b41528e626414834618830c2),(1,p 0x75d2d6a16b49324e61a314824418820c2),(2,p 0x3ad96b51320e61a314824418820c2)] ?_
  decide +kernel

theorem step15859 : Forces 15 137 12 [1,6,0,0,11,4,0,8,10,9,0,0,3,2] [] Required := by
  refine priced 137 [(2,p 0xeba72d4396918b41528e612729134618830c2),(6,p 0xeba72d4396918b41528e612728f34618830c2),(2,p 0xeba72d42d6916b41528e612728f34618830c2),(5,p 0x74b5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step15860 : Forces 15 137 12 [1,6,0,0,0,4,11,8,10,9,0,0,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step15861 : Forces 15 137 12 [1,6,0,0,0,4,0,8,10,9,11,0,3,2] [] Required := by
  refine priced 10001 [(84,p 0x74e62c731439892a51cc4d134618830c2),(436,p 0x74e62c731439892a51cc44f34618830c2),(84,p 0x74e62c731431892a51cc44f34618830c2),(150,p 0x3a7316398a2a51cc44d2c418820c2),(48,p 0x1d318b2241cc3cd24418820c2),(239,p 0x1d318b2241cc34924318818c2),(105,p 0x398c2241cc34924318818c2),(36,p 0x1cc60f1ce61218c6)] ?_
  decide +kernel

theorem step27707 : Forces 15 137 13 [1,6,0,0,0,4,0,8,10,9,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a49cc44f34518828c2),(2,p 0x3a5ad42d692641cc3cd24418820c2),(2,p 0x2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step27708 : Forces 15 137 13 [1,6,12,0,0,4,0,8,10,9,0,11,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step34868 : Forces 15 137 14 [1,6,0,12,0,4,0,8,10,9,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step34869 : Forces 15 137 14 [1,6,13,12,0,4,0,8,10,9,0,11,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step34870 : Forces 15 137 14 [1,6,0,12,13,4,0,8,10,9,0,11,3,2] [] Required := by
  refine priced 51 [(2,p 0x1d396a1cb48b5a0a94730939441c834618830c2),(2,p 0x1d396a1ab48b5a0a94730839439c834618830c2),(1,p 0x2d6b2239cc1c318818c2)] ?_
  decide +kernel

theorem step34871 : Forces 15 137 14 [1,6,0,12,0,4,13,8,10,9,0,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step34872 : Forces 15 137 14 [1,6,0,12,0,4,0,8,10,9,13,11,3,2] [] Required := by
  refine collision 7 10 10 13 27 ?_
  decide +kernel

theorem step27709 : Forces 15 137 13 [1,6,0,12,0,4,0,8,10,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step34868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34869⟩, True.intro⟩, step34870⟩, True.intro⟩, step34871⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34872⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27710 : Forces 15 137 13 [1,6,0,0,12,4,0,8,10,9,0,11,3,2] [] Required := by
  refine collision 4 6 11 14 16 ?_
  decide +kernel

theorem step27711 : Forces 15 137 13 [1,6,0,0,0,4,12,8,10,9,0,11,3,2] [] Required := by
  refine collision 5 7 11 14 16 ?_
  decide +kernel

theorem step27712 : Forces 15 137 13 [1,6,0,0,0,4,0,8,10,9,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step15862 : Forces 15 137 12 [1,6,0,0,0,4,0,8,10,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step27707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27708⟩, step27709⟩, step27710⟩, True.intro⟩, step27711⟩, True.intro⟩, True.intro⟩, True.intro⟩, step27712⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7015 : Forces 15 137 11 [1,6,0,0,0,4,0,8,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step15856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15857⟩, step15858⟩, step15859⟩, True.intro⟩, step15860⟩, True.intro⟩, True.intro⟩, True.intro⟩, step15861⟩, step15862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7016 : Forces 15 137 11 [1,6,0,0,0,4,0,8,0,9,10,0,3,2] [] Required := by
  refine priced 10003 [(263,p 0x1d398b1cc5192d282e51cc44f34618830c2),(263,p 0x1d398b1cc5192d282a49cc44f34518828c2),(527,p 0x1d398b1cc5172d282649cc44d2c418820c2)] ?_
  decide +kernel

theorem step15863 : Forces 15 137 12 [1,6,0,0,0,4,0,8,0,9,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step15864 : Forces 15 137 12 [1,6,11,0,0,4,0,8,0,9,0,10,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x74c5a8a94941120e61e68841842082102),(714,p 0xb5aca9294111ce61a2108),(714,p 0x2d6b2a4a501ce71a2108)] ?_
  decide +kernel

theorem step27713 : Forces 15 137 13 [1,6,0,11,0,4,0,8,0,9,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step27714 : Forces 15 137 13 [1,6,12,11,0,4,0,8,0,9,0,10,3,2] [] Required := by
  refine priced 11 [(2,p 0x74b5a8a94941120e61a3148),(1,p 0x2d6b2a4a50447398314a)] ?_
  decide +kernel

theorem step27715 : Forces 15 137 13 [1,6,0,11,12,4,0,8,0,9,0,10,3,2] [] Required := by
  refine priced 12 [(1,p 0x3a72d46cb4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step27716 : Forces 15 137 13 [1,6,0,11,0,4,12,8,0,9,0,10,3,2] [] Required := by
  refine priced 10000 [(230,p 0x3a72d45ca4a0524e292622414834618830c2),(345,p 0x3a72d45ca4a0524e29262239482c418820c2),(804,p 0x3a62d454a4a04a4e25261e314824418820c2)] ?_
  decide +kernel

theorem step38285 : Forces 15 137 15 [1,6,0,11,0,4,0,8,12,9,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step38286 : Forces 15 137 15 [1,6,14,11,0,4,0,8,12,9,0,10,3,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step38287 : Forces 15 137 15 [1,6,0,11,14,4,0,8,12,9,0,10,3,2] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step38288 : Forces 15 137 15 [1,6,0,11,0,4,14,8,12,9,0,10,3,2] [] Required := by
  refine priced 9996 [(333,p 0x74e5a872d2316826414834618830c2),(111,p 0x3a6ad42d691e314824418820c2),(889,p 0x1d2d6a1e314824418820c2)] ?_
  decide +kernel

theorem step38289 : Forces 15 137 15 [1,6,0,11,0,4,0,8,12,9,14,10,3,2] [] Required := by
  refine collision 7 10 10 14 29 ?_
  decide +kernel

theorem step34873 : Forces 15 137 14 [1,6,0,11,0,4,0,8,12,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step38285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38286⟩, True.intro⟩, step38287⟩, True.intro⟩, step38288⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27717 : Forces 15 137 13 [1,6,0,11,0,4,0,8,12,9,0,10,3,2] [] Required := by
  refine advance 11 13 ?_ step34873
  decide +kernel

theorem step27718 : Forces 15 137 13 [1,6,0,11,0,4,0,8,0,9,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step15865 : Forces 15 137 12 [1,6,0,11,0,4,0,8,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step27713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27714⟩, True.intro⟩, step27715⟩, True.intro⟩, step27716⟩, True.intro⟩, step27717⟩, True.intro⟩, step27718⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15866 : Forces 15 137 12 [1,6,0,0,11,4,0,8,0,9,0,10,3,2] [] Required := by
  refine collision 4 6 11 14 15 ?_
  decide +kernel

theorem step15867 : Forces 15 137 12 [1,6,0,0,0,4,11,8,0,9,0,10,3,2] [] Required := by
  refine collision 5 7 11 14 15 ?_
  decide +kernel

theorem step27719 : Forces 15 137 13 [1,6,0,0,0,4,0,8,11,9,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a49cc44f34518828c2),(2,p 0x3a5ad42d692641cc3cd24418820c2),(2,p 0x2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step27720 : Forces 15 137 13 [1,6,12,0,0,4,0,8,11,9,0,10,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step38290 : Forces 15 137 15 [1,6,0,12,0,4,0,8,11,9,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0x3a72d4316916b41524e622394834518828c2),(2,p 0x1d2d6a16b49320e61e314824418820c2),(2,p 0x5ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step38291 : Forces 15 137 15 [1,6,14,12,0,4,0,8,11,9,0,10,3,2] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step38292 : Forces 15 137 15 [1,6,0,12,14,4,0,8,11,9,0,10,3,2] [] Required := by
  refine priced 10004 [(667,p 0x1d396a1cb48c5a0a94730939441c834618830c2),(666,p 0xb5ac39ce1c318818c2),(667,p 0x39ce)] ?_
  decide +kernel

theorem step38293 : Forces 15 137 15 [1,6,0,12,0,4,14,8,11,9,0,10,3,2] [] Required := by
  refine priced 9996 [(333,p 0x74e5a872d2316826414834618830c2),(111,p 0x3a6ad42d691e314824418820c2),(889,p 0x1d2d6a1e314824418820c2)] ?_
  decide +kernel

theorem step38294 : Forces 15 137 15 [1,6,0,12,0,4,0,8,11,9,14,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step34874 : Forces 15 137 14 [1,6,0,12,0,4,0,8,11,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step38290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38291⟩, True.intro⟩, step38292⟩, True.intro⟩, step38293⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27721 : Forces 15 137 13 [1,6,0,12,0,4,0,8,11,9,0,10,3,2] [] Required := by
  refine advance 11 13 ?_ step34874
  decide +kernel

theorem step27722 : Forces 15 137 13 [1,6,0,0,12,4,0,8,11,9,0,10,3,2] [] Required := by
  refine priced 10004 [(667,p 0x3a72d4396918b41528e614729134618830c2),(666,p 0x2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step27723 : Forces 15 137 13 [1,6,0,0,0,4,12,8,11,9,0,10,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step27724 : Forces 15 137 13 [1,6,0,0,0,4,0,8,11,9,12,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step15868 : Forces 15 137 12 [1,6,0,0,0,4,0,8,11,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step27719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27720⟩, step27721⟩, step27722⟩, True.intro⟩, step27723⟩, True.intro⟩, True.intro⟩, True.intro⟩, step27724⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15869 : Forces 15 137 12 [1,6,0,0,0,4,0,8,0,9,11,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a49cc44f34518828c2),(2,p 0x1729282641cc3cd24418820c2),(2,p 0x1525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step7017 : Forces 15 137 11 [1,6,0,0,0,4,0,8,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step15863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15864⟩, step15865⟩, step15866⟩, True.intro⟩, step15867⟩, True.intro⟩, step15868⟩, True.intro⟩, step15869⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2893 : Forces 15 137 10 [1,6,0,0,0,4,0,8,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step7010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7011⟩, step7012⟩, step7013⟩, True.intro⟩, step7014⟩, True.intro⟩, step7015⟩, True.intro⟩, step7016⟩, step7017⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
