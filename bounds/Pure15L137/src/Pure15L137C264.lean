import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2905 : Forces 15 137 10 [1,6,0,0,0,4,0,0,0,0,8,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x74e62ceb2baa49cc44f34518828c2),(2,p 0x74e62cbaeaa641cc3cd24418820c2),(2,p 0xe630aaa9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step7074 : Forces 15 137 11 [1,6,9,0,0,4,0,0,0,0,8,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3a73167595d524e62278c41852082902),(2,p 0x3a73165d755320e61e68841842082102),(2,p 0x73185554d11ce61a2108)] ?_
  decide +kernel

theorem step7075 : Forces 15 137 11 [1,6,9,10,0,4,0,0,0,0,8,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b3acaea9273111ca40c51852882942),(1,p 0x3a73165d755320e61e3148)] ?_
  decide +kernel

theorem step7076 : Forces 15 137 11 [1,6,9,0,10,4,0,0,0,0,8,0,3,2] [] Required := by
  refine priced 9997 [(714,p 0x1d398b3adaea92730939478c41862083102),(238,p 0x74e62cbaa9a241cc1ce5162106),(238,p 0xc630aa689e39cc),(477,p 0x318c2a9a239ce)] ?_
  decide +kernel

theorem step15975 : Forces 15 137 12 [1,6,9,0,0,4,10,0,0,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3acae520e25062278c41852082902),(2,p 0x1d398b2ebaa4a0e21061e68841842082102),(2,p 0x1cc61555321071a2108)] ?_
  decide +kernel

theorem step15976 : Forces 15 137 12 [1,6,9,11,0,4,10,0,0,0,8,0,3,2] [] Required := by
  refine priced 10002 [(294,p 0xe9cc59d65729071283111ca40e51862883142),(1177,p 0x1d398b2ebaa4a0e21061e3148)] ?_
  decide +kernel

theorem step15977 : Forces 15 137 12 [1,6,9,0,11,4,10,0,0,0,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step27786 : Forces 15 137 13 [1,6,9,0,0,4,10,11,0,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d64b4a0524e25262278c41852082902),(2,p 0x74e62cbae525025271e68841842082102),(2,p 0x731855525281a2108)] ?_
  decide +kernel

theorem step27787 : Forces 15 137 13 [1,6,9,12,0,4,10,11,0,0,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step27788 : Forces 15 137 13 [1,6,9,0,12,4,10,11,0,0,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step27789 : Forces 15 137 13 [1,6,9,0,0,4,10,11,12,0,8,0,3,2] [] Required := by
  refine priced 10002 [(357,p 0x74e62ce98a48b5205a8e29462678c41862083102),(1072,p 0x1d398b2e5a9229481e58841842082102)] ?_
  decide +kernel

theorem step34908 : Forces 15 137 14 [1,6,9,0,0,4,10,11,0,12,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62c731464b4a0524e25262278c41852082902),(2,p 0x1d398b2e525025271e68841842082102),(2,p 0x1cc61525281a2108)] ?_
  decide +kernel

theorem step34909 : Forces 15 137 14 [1,6,9,13,0,4,10,11,0,12,8,0,3,2] [] Required := by
  refine priced 9996 [(333,p 0x3a7316398a3a5a502d2716931320a40e51872883942),(1000,p 0xe9cc59525281e2948),(1000,p 0x4a52)] ?_
  decide +kernel

theorem step34910 : Forces 15 137 14 [1,6,9,0,13,4,10,11,0,12,8,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x18c6094a42108)] ?_
  decide +kernel

theorem step34911 : Forces 15 137 14 [1,6,9,0,0,4,10,11,13,12,8,0,3,2] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step34912 : Forces 15 137 14 [1,6,9,0,0,4,10,11,0,12,8,13,3,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step27790 : Forces 15 137 13 [1,6,9,0,0,4,10,11,0,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step34908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34909⟩, step34910⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34911⟩, True.intro⟩, True.intro⟩, step34912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27791 : Forces 15 137 13 [1,6,9,0,0,4,10,11,0,0,8,12,3,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step15978 : Forces 15 137 12 [1,6,9,0,0,4,10,11,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step27786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27787⟩, step27788⟩, True.intro⟩, True.intro⟩, True.intro⟩, step27789⟩, step27790⟩, True.intro⟩, step27791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15979 : Forces 15 137 12 [1,6,9,0,0,4,10,0,11,0,8,0,3,2] [] Required := by
  refine priced 9999 [(452,p 0xe9cc59d39492e5a0e29062678e41862083102),(169,p 0xe9cc5992d492a4a0e25062268841842082102),(509,p 0xe9cc5972d49264a0e21061e58841842082102),(56,p 0x3a73165ca52499083884187922106)] ?_
  decide +kernel

theorem step27792 : Forces 15 137 13 [1,6,9,0,0,4,10,0,0,11,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc58e628cae520e25062278c41852082902),(2,p 0x74e62cbaa4a0e21061e68841842082102),(2,p 0x731855321071a2108)] ?_
  decide +kernel

theorem step27793 : Forces 15 137 13 [1,6,9,12,0,4,10,0,0,11,8,0,3,2] [] Required := by
  refine priced 10002 [(122,p 0x74e62c731475729071483111ca40e51862883142),(366,p 0x74e62c731465729071483111ca40c51862883142),(610,p 0x74e62cbaa4a0e21061e3148),(243,p 0x1d358b2a9908388418314a)] ?_
  decide +kernel

theorem step27794 : Forces 15 137 13 [1,6,9,0,12,4,10,0,0,11,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step27795 : Forces 15 137 13 [1,6,9,0,0,4,10,12,0,11,8,0,3,2] [] Required := by
  refine priced 9999 [(270,p 0x74e62c731474b4a05a4e2d262688e41862083102),(135,p 0x74e62c73145cb4a0524e25262278c41852082902),(406,p 0x74e62c73145ca4a04a4e25262268a41842082102),(270,p 0x3a7316318a2e525025271e68841842082102)] ?_
  decide +kernel

theorem step27796 : Forces 15 137 13 [1,6,9,0,0,4,10,0,12,11,8,0,3,2] [] Required := by
  refine priced 10005 [(556,p 0x74e62c731439892e5a0e29062678e41862083102),(555,p 0x1d398b26420e21061e48841842082102),(556,p 0x4210)] ?_
  decide +kernel

theorem step27797 : Forces 15 137 13 [1,6,9,0,0,4,10,0,0,11,8,12,3,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step15980 : Forces 15 137 12 [1,6,9,0,0,4,10,0,0,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step27792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27793⟩, step27794⟩, True.intro⟩, True.intro⟩, step27795⟩, step27796⟩, True.intro⟩, True.intro⟩, step27797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15981 : Forces 15 137 12 [1,6,9,0,0,4,10,0,0,0,8,11,3,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step7077 : Forces 15 137 11 [1,6,9,0,0,4,10,0,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step15975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15976⟩, step15977⟩, True.intro⟩, True.intro⟩, step15978⟩, step15979⟩, step15980⟩, True.intro⟩, step15981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15982 : Forces 15 137 12 [1,6,9,0,0,4,0,10,0,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96941524e62278c41852082902),(2,p 0x1d398b2eb94941320e61e68841842082102),(2,p 0x398c2aa9294111ce61a2108)] ?_
  decide +kernel

theorem step15983 : Forces 15 137 12 [1,6,9,11,0,4,0,10,0,0,8,0,3,2] [] Required := by
  refine priced 10002 [(357,p 0xe9cc59d64b4a0a9273111ca40c51862883142),(1072,p 0x1d398b2eb94941320e61e3148)] ?_
  decide +kernel

theorem step15984 : Forces 15 137 12 [1,6,9,0,11,4,0,10,0,0,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step15985 : Forces 15 137 12 [1,6,9,0,0,4,11,10,0,0,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step27798 : Forces 15 137 13 [1,6,9,0,0,4,0,10,11,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e62278c41852082902),(2,p 0xe9cc5972d4914a41320e61e68841842082102),(2,p 0xe630a94a4911ce61a2108)] ?_
  decide +kernel

theorem step27799 : Forces 15 137 13 [1,6,9,12,0,4,0,10,11,0,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step27800 : Forces 15 137 13 [1,6,9,0,12,4,0,10,11,0,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step27801 : Forces 15 137 13 [1,6,9,0,0,4,12,10,11,0,8,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step27802 : Forces 15 137 13 [1,6,9,0,0,4,0,10,11,12,8,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x3a7316398a1cc49728e62678c41862083102),(1,p 0x1d398b1ac51324e61e68a41842082102)] ?_
  decide +kernel

theorem step27803 : Forces 15 137 13 [1,6,9,0,0,4,0,10,11,0,8,12,3,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step15986 : Forces 15 137 12 [1,6,9,0,0,4,0,10,11,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step27798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27799⟩, step27800⟩, True.intro⟩, step27801⟩, True.intro⟩, True.intro⟩, step27802⟩, True.intro⟩, step27803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15987 : Forces 15 137 12 [1,6,9,0,0,4,0,10,0,11,8,0,3,2] [] Required := by
  refine priced 28 [(1,p 0xe9cc58e628c96941528e62278c41862083102),(1,p 0xe9cc58e628b96941524e62268c41842082102),(1,p 0xe9cc58e628b96941324e62268a41842082102)] ?_
  decide +kernel

theorem step15988 : Forces 15 137 12 [1,6,9,0,0,4,0,10,0,0,8,11,3,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step7078 : Forces 15 137 11 [1,6,9,0,0,4,0,10,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step15982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15983⟩, step15984⟩, True.intro⟩, step15985⟩, True.intro⟩, step15986⟩, step15987⟩, True.intro⟩, step15988⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15989 : Forces 15 137 12 [1,6,9,0,0,4,0,0,10,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925d524e62278c41852082902),(2,p 0x1d398b2e5a9255320e61e68841842082102),(2,p 0x398c2a52924d11ce61a2108)] ?_
  decide +kernel

theorem step15990 : Forces 15 137 12 [1,6,9,11,0,4,0,0,10,0,8,0,3,2] [] Required := by
  refine priced 10000 [(435,p 0xe9cc59d35492ea9473111ca40c51862883142),(869,p 0x1d398b2e5a9255320e61e3148)] ?_
  decide +kernel

theorem step15991 : Forces 15 137 12 [1,6,9,0,11,4,0,0,10,0,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step15992 : Forces 15 137 12 [1,6,9,0,0,4,11,0,10,0,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step27804 : Forces 15 137 13 [1,6,9,0,0,4,0,11,10,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e62278c41852082902),(2,p 0xe9cc5972d4914a41320e61e68841842082102),(2,p 0xe630a94a4911ce61a2108)] ?_
  decide +kernel

theorem step27805 : Forces 15 137 13 [1,6,9,12,0,4,0,11,10,0,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step27806 : Forces 15 137 13 [1,6,9,0,12,4,0,11,10,0,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step27807 : Forces 15 137 13 [1,6,9,0,0,4,12,11,10,0,8,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step27808 : Forces 15 137 13 [1,6,9,0,0,4,0,11,10,12,8,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x3a7316398a1cc49728e62678c41862083102),(1,p 0x1d398b1ac51324e61e68a41842082102)] ?_
  decide +kernel

theorem step27809 : Forces 15 137 13 [1,6,9,0,0,4,0,11,10,0,8,12,3,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step15993 : Forces 15 137 12 [1,6,9,0,0,4,0,11,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step27804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27805⟩, step27806⟩, True.intro⟩, step27807⟩, True.intro⟩, True.intro⟩, step27808⟩, True.intro⟩, step27809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15994 : Forces 15 137 12 [1,6,9,0,0,4,0,0,10,11,8,0,3,2] [] Required := by
  refine priced 9999 [(208,p 0xe9cc58e62873126572ce62678e41862083102),(209,p 0xe9cc58e62873125d728e62678c41862083102),(166,p 0xe9cc58e62873125d524e62278c41862083102),(125,p 0x74e62c631455320e61e68841842082102),(167,p 0x74e62c631455320e61e58841842082102),(125,p 0x3a731655320e61e58841842082102)] ?_
  decide +kernel

theorem step15995 : Forces 15 137 12 [1,6,9,0,0,4,0,0,10,0,8,11,3,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step7079 : Forces 15 137 11 [1,6,9,0,0,4,0,0,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step15989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15990⟩, step15991⟩, True.intro⟩, step15992⟩, step15993⟩, True.intro⟩, step15994⟩, True.intro⟩, step15995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7080 : Forces 15 137 11 [1,6,9,0,0,4,0,0,0,10,8,0,3,2] [] Required := by
  refine priced 9999 [(333,p 0x1d398b1cc51d5d728e62278e41862083102),(167,p 0x1d398b1cc5175d524e62278c41852082902),(333,p 0x1d398b1cc5175d324e62268a41842082102),(167,p 0x1d398b1cc51755324e62268a41842082102)] ?_
  decide +kernel

theorem step7081 : Forces 15 137 11 [1,6,9,0,0,4,0,0,0,0,8,10,3,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step2906 : Forces 15 137 10 [1,6,9,0,0,4,0,0,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step7074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7075⟩, step7076⟩, True.intro⟩, step7077⟩, step7078⟩, step7079⟩, step7080⟩, True.intro⟩, step7081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2907 : Forces 15 137 10 [1,6,0,9,0,4,0,0,0,0,8,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x3a73167595d524e622394834518828c2),(1,p 0x3a73165d755320e61e314824418820c2)] ?_
  decide +kernel

theorem step2908 : Forces 15 137 10 [1,6,0,0,9,4,0,0,0,0,8,0,3,2] [] Required := by
  refine priced 10003 [(180,p 0x3a731675d5d728e612728f34618830c2),(270,p 0x3a731675b5d524e612728f34618830c2),(271,p 0x3a73167595d524e612728f34618830c2),(180,p 0x3a73165d54d120e60e728b1c318818c2),(270,p 0x1d318b2e9a688e73091c318818c2)] ?_
  decide +kernel

theorem step2909 : Forces 15 137 10 [1,6,0,0,0,4,9,0,0,0,8,0,3,2] [] Required := by
  refine priced 10001 [(118,p 0x3a731675d5cb41c5a0c4d13c718838c2),(235,p 0x3a731675d5cb41c5a0c4d13c618830c2),(235,p 0x3a731675754941c4a0c44d24418820c2),(236,p 0x3a73166574c941c420c3cd24418820c2),(235,p 0x3a73165d74c941c420c3cd24418820c2),(117,p 0x3a6b165d54c841c420c3c924318818c2)] ?_
  decide +kernel

theorem step7082 : Forces 15 137 11 [1,6,0,0,0,4,0,9,0,0,8,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3a73167592d282a49cc44f34518828c2),(2,p 0x3a73165d729282641cc3cd24418820c2),(2,p 0x731855525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step15996 : Forces 15 137 12 [1,6,10,0,0,4,0,9,0,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96941524e62278c41852082902),(2,p 0x1d398b2eb94941320e61e68841842082102),(2,p 0x398c2aa9294111ce61a2108)] ?_
  decide +kernel

theorem step15997 : Forces 15 137 12 [1,6,10,11,0,4,0,9,0,0,8,0,3,2] [] Required := by
  refine priced 10002 [(357,p 0xe9cc59d64b4a0a9273111ca40c51862883142),(1072,p 0x1d398b2eb94941320e61e3148)] ?_
  decide +kernel

theorem step27810 : Forces 15 137 13 [1,6,10,0,11,4,0,9,0,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d64b4a0a92730839478c41852082902),(2,p 0xe9cc5975ca4a0990730739468841842082102),(2,p 0xe630aaa4a504473982108)] ?_
  decide +kernel

theorem step27811 : Forces 15 137 13 [1,6,10,12,11,4,0,9,0,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d64b4a0a92730839439c8),(2,p 0x74e62cbae52504c839839ca),(2,p 0x731855525282239cc)] ?_
  decide +kernel

theorem step27812 : Forces 15 137 13 [1,6,10,0,11,4,12,9,0,0,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step34913 : Forces 15 137 14 [1,6,10,0,11,4,0,9,12,0,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step34914 : Forces 15 137 14 [1,6,10,13,11,4,0,9,12,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step34915 : Forces 15 137 14 [1,6,10,0,11,4,13,9,12,0,8,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step34916 : Forces 15 137 14 [1,6,10,0,11,4,0,9,12,13,8,0,3,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step34917 : Forces 15 137 14 [1,6,10,0,11,4,0,9,12,0,8,13,3,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step27813 : Forces 15 137 13 [1,6,10,0,11,4,0,9,12,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step34913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34914⟩, True.intro⟩, True.intro⟩, step34915⟩, True.intro⟩, True.intro⟩, step34916⟩, True.intro⟩, step34917⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27814 : Forces 15 137 13 [1,6,10,0,11,4,0,9,0,12,8,0,3,2] [] Required := by
  refine priced 10001 [(108,p 0x74e62c731474b4a0b94730939478c41862083102),(215,p 0x74e62c73145cb4a0a94730939478c41862083102),(179,p 0x74e62c73145cb4a0992730839468c41852082902),(573,p 0x74e62c73145cb4a0992730839468a41842082102)] ?_
  decide +kernel

theorem step27815 : Forces 15 137 13 [1,6,10,0,11,4,0,9,0,0,8,12,3,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step15998 : Forces 15 137 12 [1,6,10,0,11,4,0,9,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step27810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27811⟩, True.intro⟩, True.intro⟩, step27812⟩, True.intro⟩, step27813⟩, step27814⟩, True.intro⟩, step27815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15999 : Forces 15 137 12 [1,6,10,0,0,4,11,9,0,0,8,0,3,2] [] Required := by
  refine priced 9997 [(87,p 0xe9cc59d74b4a05a4e2d262688e41862083102),(217,p 0xe9cc59d5cb4a0524e25262278c41852082902),(348,p 0xe9cc59d5cb4a04a4e25262268a41842082102),(478,p 0xe9cc5995ca4a04a4e25262268a41842082102),(87,p 0x74e62cbae525025271e68841842082102)] ?_
  decide +kernel

theorem step27816 : Forces 15 137 13 [1,6,10,0,0,4,0,9,11,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e62278c41852082902),(2,p 0xe9cc5972d4914a41320e61e68841842082102),(2,p 0xe630a94a4911ce61a2108)] ?_
  decide +kernel

theorem step27817 : Forces 15 137 13 [1,6,10,12,0,4,0,9,11,0,8,0,3,2] [] Required := by
  refine priced 10002 [(357,p 0x74e62ce98a48b520a9273111ca40c51862883142),(1072,p 0xe9cc5972d4914a41320e61e3148)] ?_
  decide +kernel

theorem step27818 : Forces 15 137 13 [1,6,10,0,12,4,0,9,11,0,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step27819 : Forces 15 137 13 [1,6,10,0,0,4,12,9,11,0,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step27820 : Forces 15 137 13 [1,6,10,0,0,4,0,9,11,12,8,0,3,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step27821 : Forces 15 137 13 [1,6,10,0,0,4,0,9,11,0,8,12,3,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step16000 : Forces 15 137 12 [1,6,10,0,0,4,0,9,11,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step27816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27817⟩, step27818⟩, True.intro⟩, step27819⟩, True.intro⟩, True.intro⟩, step27820⟩, True.intro⟩, step27821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16001 : Forces 15 137 12 [1,6,10,0,0,4,0,9,0,11,8,0,3,2] [] Required := by
  refine priced 28 [(1,p 0xe9cc58e628c96941528e62278c41862083102),(1,p 0xe9cc58e628b96941524e62268c41842082102),(1,p 0xe9cc58e628b96941324e62268a41842082102)] ?_
  decide +kernel

theorem step16002 : Forces 15 137 12 [1,6,10,0,0,4,0,9,0,0,8,11,3,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step7083 : Forces 15 137 11 [1,6,10,0,0,4,0,9,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step15996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15997⟩, step15998⟩, True.intro⟩, step15999⟩, True.intro⟩, step16000⟩, step16001⟩, True.intro⟩, step16002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7084 : Forces 15 137 11 [1,6,0,10,0,4,0,9,0,0,8,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b3ac96941524e622394834518828c2),(1,p 0x1d398b2eb94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step7085 : Forces 15 137 11 [1,6,0,0,10,4,0,9,0,0,8,0,3,2] [] Required := by
  refine priced 10003 [(405,p 0x1d398b3ae96941528e612728f34618830c2),(136,p 0x1d398b3ac96941528e612728f34618830c2),(135,p 0x1d398b3ac96941524e612728f34618830c2),(405,p 0x1d398b2ea92941120e60e728b24318818c2)] ?_
  decide +kernel

theorem step7086 : Forces 15 137 11 [1,6,0,0,0,4,10,9,0,0,8,0,3,2] [] Required := by
  refine priced 9999 [(435,p 0x1d398b3ab96940a49c4a4c44f34518828c2),(869,p 0x1d398b32b94940949c4a4c44d24418820c2)] ?_
  decide +kernel

theorem step16003 : Forces 15 137 12 [1,6,0,0,0,4,0,9,10,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a49cc44f34518828c2),(2,p 0x1d398b2e5a9229482641cc3cd24418820c2),(2,p 0x1cc61529492239cc3491c318818c2)] ?_
  decide +kernel

theorem step27822 : Forces 15 137 13 [1,6,11,0,0,4,0,9,10,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e62278c41852082902),(2,p 0xe9cc5972d4914a41320e61e68841842082102),(2,p 0xe630a94a4911ce61a2108)] ?_
  decide +kernel

theorem step27823 : Forces 15 137 13 [1,6,11,12,0,4,0,9,10,0,8,0,3,2] [] Required := by
  refine priced 10002 [(357,p 0x74e62ce98a48b520a9273111ca40c51862883142),(1072,p 0xe9cc5972d4914a41320e61e3148)] ?_
  decide +kernel

theorem step34918 : Forces 15 137 14 [1,6,11,0,12,4,0,9,10,0,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step34919 : Forces 15 137 14 [1,6,11,13,12,4,0,9,10,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step34920 : Forces 15 137 14 [1,6,11,0,12,4,13,9,10,0,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step34921 : Forces 15 137 14 [1,6,11,0,12,4,0,9,10,13,8,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc48c620b94730939478c41862083102)] ?_
  decide +kernel

theorem step34922 : Forces 15 137 14 [1,6,11,0,12,4,0,9,10,0,8,13,3,2] [] Required := by
  refine collision 0 3 11 14 18 ?_
  decide +kernel

theorem step27824 : Forces 15 137 13 [1,6,11,0,12,4,0,9,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step34918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34919⟩, True.intro⟩, True.intro⟩, step34920⟩, True.intro⟩, True.intro⟩, step34921⟩, True.intro⟩, step34922⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27825 : Forces 15 137 13 [1,6,11,0,0,4,12,9,10,0,8,0,3,2] [] Required := by
  refine priced 10002 [(357,p 0x74e62ce98a48b5205a8e29462678c41862083102),(1072,p 0x1d398b2e5a9229481e58841842082102)] ?_
  decide +kernel

theorem step27826 : Forces 15 137 13 [1,6,11,0,0,4,0,9,10,12,8,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x3a7316398a1cc49728e62678c41862083102),(1,p 0x1d398b1ac51324e61e68a41842082102)] ?_
  decide +kernel

theorem step27827 : Forces 15 137 13 [1,6,11,0,0,4,0,9,10,0,8,12,3,2] [] Required := by
  refine collision 1 3 11 14 17 ?_
  decide +kernel

theorem step16004 : Forces 15 137 12 [1,6,11,0,0,4,0,9,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step27822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27823⟩, step27824⟩, True.intro⟩, step27825⟩, True.intro⟩, True.intro⟩, step27826⟩, True.intro⟩, step27827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16005 : Forces 15 137 12 [1,6,0,11,0,4,0,9,10,0,8,0,3,2] [] Required := by
  refine priced 16 [(1,p 0xe9cc59d314916a41524e622394834518828c2),(1,p 0xe9cc5972d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step16006 : Forces 15 137 12 [1,6,0,0,11,4,0,9,10,0,8,0,3,2] [] Required := by
  refine priced 10001 [(357,p 0xe9cc59d394916a41528e612728f34618830c2),(179,p 0xe9cc59d394916a41524e612728f34618830c2),(357,p 0xe9cc5992d4914a41324e610728d2c418820c2),(178,p 0x74e62cb94a49120e60e728b24318818c2)] ?_
  decide +kernel

theorem step16007 : Forces 15 137 12 [1,6,0,0,0,4,11,9,10,0,8,0,3,2] [] Required := by
  refine priced 10004 [(286,p 0xe9cc59d314916a40b51c528c4cf34518828c2),(285,p 0x3a731664b5245a9044d24418820c2),(858,p 0x3a73165cb52452903cd24418820c2),(285,p 0x529418c6)] ?_
  decide +kernel

theorem step16008 : Forces 15 137 12 [1,6,0,0,0,4,0,9,10,11,8,0,3,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step16009 : Forces 15 137 12 [1,6,0,0,0,4,0,9,10,0,8,11,3,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step7087 : Forces 15 137 11 [1,6,0,0,0,4,0,9,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step16003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16004⟩, step16005⟩, step16006⟩, True.intro⟩, step16007⟩, True.intro⟩, True.intro⟩, step16008⟩, True.intro⟩, step16009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7088 : Forces 15 137 11 [1,6,0,0,0,4,0,9,0,10,8,0,3,2] [] Required := by
  refine priced 10003 [(263,p 0x1d398b1cc5192d282e51cc44f34618830c2),(263,p 0x1d398b1cc5192d282a49cc44f34518828c2),(527,p 0x1d398b1cc5172d282649cc44d2c418820c2)] ?_
  decide +kernel

theorem step7089 : Forces 15 137 11 [1,6,0,0,0,4,0,9,0,0,8,10,3,2] [] Required := by
  refine priced 9998 [(25,p 0x75d39282a49cc4d134618830c2),(274,p 0x75d39282a49cc4cf34618830c2),(24,p 0x75931282a49cc4cf34618830c2),(224,p 0x65729282641cc44d24418820c2),(174,p 0x65529282641cc44d24418820c2),(224,p 0x65529282641cc3cd24418820c2),(224,p 0x5d529282241cc34d24418820c2),(348,p 0x5d325282241cc34b1c318818c2)] ?_
  decide +kernel

theorem step2910 : Forces 15 137 10 [1,6,0,0,0,4,0,9,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step7082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7083⟩, step7084⟩, step7085⟩, True.intro⟩, step7086⟩, True.intro⟩, step7087⟩, step7088⟩, True.intro⟩, step7089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2911 : Forces 15 137 10 [1,6,0,0,0,4,0,0,9,0,8,0,3,2] [] Required := by
  refine priced 10002 [(470,p 0x3a731674e524baa51cc4cf34618830c2),(201,p 0x3a73165cb524aa649cc3cd24418820c2),(403,p 0x3a73165cb524aa641cc3cd24418820c2),(67,p 0x3a73165ca5249a241cc3cb24318818c2),(67,p 0x3a6b165ca5249a239cc3491c318818c2),(67,p 0x842018c6)] ?_
  decide +kernel

theorem step2912 : Forces 15 137 10 [1,6,0,0,0,4,0,0,0,9,8,0,3,2] [] Required := by
  refine priced 10001 [(225,p 0x3a7316398a3acae59cc4d13c618830c2),(451,p 0x3a7316398a32baa49cc44f34518828c2),(270,p 0x3a7316398a2eaa641cc3cd24418820c2),(45,p 0x398c2689e39cc3491c318818c2),(180,p 0x44739c18c6)] ?_
  decide +kernel

theorem step2913 : Forces 15 137 10 [1,6,0,0,0,4,0,0,0,0,8,9,3,2] [] Required := by
  refine priced 58 [(4,p 0xeb2baa49cc44f34518828c2),(2,p 0xbaeaa641cc3cd24418820c2),(2,p 0xaaa9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step1622 : Forces 15 137 9 [1,6,0,0,0,4,0,0,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step2905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2906⟩, step2907⟩, step2908⟩, True.intro⟩, step2909⟩, step2910⟩, step2911⟩, step2912⟩, True.intro⟩, step2913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2914 : Forces 15 137 10 [1,6,0,0,0,4,0,0,0,0,0,8,3,2] [9] Required := by
  refine priced 58 [(4,p 0x3aeb2baa49cc44f34518828c2),(2,p 0x3abaeaa641cc3cd24418820c2),(2,p 0x2eaaa9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step2915 : Forces 15 137 10 [1,6,9,0,0,4,0,0,0,0,0,8,3,2] [] Required := by
  refine priced 10002 [(435,p 0x1d75755120e61e68a41842082102),(435,p 0x1d5d54d11ce61e68841842082102),(434,p 0x1d5d54d11ce61a68841842082102),(1595,p 0x175554d11ce61a2108),(144,p 0x1755525081a2108)] ?_
  decide +kernel

theorem step2916 : Forces 15 137 10 [1,6,0,9,0,4,0,0,0,0,0,8,3,2] [] Required := by
  refine priced 9998 [(326,p 0x1d75d5d528e626414834618830c2),(217,p 0x1d75755320e61e314824418820c2),(761,p 0x1d5d555120e61e314824418820c2),(218,p 0x2a9a278e730529418c6),(217,p 0x2a9a239ce),(218,p 0xaa64210)] ?_
  decide +kernel

theorem step2917 : Forces 15 137 10 [1,6,0,0,9,4,0,0,0,0,0,8,3,2] [] Required := by
  refine collision 4 6 11 14 13 ?_
  decide +kernel

theorem step2918 : Forces 15 137 10 [1,6,0,0,0,4,9,0,0,0,0,8,3,2] [] Required := by
  refine collision 5 7 11 14 13 ?_
  decide +kernel

theorem step7090 : Forces 15 137 11 [1,6,0,0,0,4,0,9,0,0,0,8,3,2] [10] Required := by
  refine priced 58 [(4,p 0x1d7592d282a49cc44f34518828c2),(2,p 0x1d5d729282641cc3cd24418820c2),(2,p 0x1755525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step7091 : Forces 15 137 11 [1,6,10,0,0,4,0,9,0,0,0,8,3,2] [] Required := by
  refine priced 10001 [(667,p 0xeb6b94941120e61e68a41842082102),(666,p 0xeaea94941120e61a68841842082102),(1334,p 0xbaaa9294111ce61a2108)] ?_
  decide +kernel

theorem step7092 : Forces 15 137 11 [1,6,0,10,0,4,0,9,0,0,0,8,3,2] [] Required := by
  refine priced 10002 [(133,p 0xebae9a941528e626414834618830c2),(67,p 0xebae98941528e626414834618830c2),(133,p 0xebae96941528e622414834618830c2),(67,p 0xebae96941528e622394834618830c2),(67,p 0xeb6a94941320e61e314824418820c2),(733,p 0xeaea94941320e61e314824418820c2),(67,p 0xeaea94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step7093 : Forces 15 137 11 [1,6,0,0,10,4,0,9,0,0,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0xbaa4a521ce71218c6)] ?_
  decide +kernel

theorem step7094 : Forces 15 137 11 [1,6,0,0,0,4,10,9,0,0,0,8,3,2] [] Required := by
  refine priced 9999 [(126,p 0xebae98940a49c524c4d134618830c2),(314,p 0xebae96940a49c524c45134618830c2),(95,p 0xebaa94940949c4a4c3cd24418820c2),(377,p 0xeb2a94940949c4a4c3cd24418820c2),(94,p 0x3acaa52503cd24418820c2),(126,p 0x32aaa4a503491c318818c2),(126,p 0xbaa52523491c318818c2),(189,p 0xbaa4a523491c318818c2)] ?_
  decide +kernel

theorem step7095 : Forces 15 137 11 [1,6,0,0,0,4,0,9,10,0,0,8,3,2] [] Required := by
  refine priced 10004 [(388,p 0xeba729235482a51cc4d134618830c2),(77,p 0xeb65a9229482649cc3cd24418820c2),(543,p 0xeae529229482641cc3cd24418820c2),(77,p 0xeae529229482641cc34d24418820c2),(78,p 0x65529491e39cc3491c318818c2),(310,p 0x5d529491e39cc3491c318818c2)] ?_
  decide +kernel

theorem step27828 : Forces 15 137 13 [1,6,0,0,0,4,0,9,0,10,0,8,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step27829 : Forces 15 137 13 [1,6,12,0,0,4,0,9,0,10,0,8,3,2] [] Required := by
  refine priced 10000 [(323,p 0x74e5a8b94941320e61e68841842082102),(967,p 0x74b5a8a94941120e61a68841842082102),(968,p 0xb5aca9294111ce61a2108),(1290,p 0xb5ac4a521ce71a2108)] ?_
  decide +kernel

theorem step27830 : Forces 15 137 13 [1,6,0,12,0,4,0,9,0,10,0,8,3,2] [] Required := by
  refine priced 25 [(1,p 0x74e5a8e96941528e626414834618830c2),(2,p 0x74c5a8a94941320e61e314824418820c2),(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step27831 : Forces 15 137 13 [1,6,0,0,12,4,0,9,0,10,0,8,3,2] [] Required := by
  refine priced 10004 [(541,p 0x74e5a8e96941528e612729134618830c2),(270,p 0x74e5a8b94941320e610728d2c418820c2),(540,p 0x16b5894a478e73091c318818c2)] ?_
  decide +kernel

theorem step27832 : Forces 15 137 13 [1,6,0,0,0,4,12,9,0,10,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x16b5894a459218c6)] ?_
  decide +kernel

theorem step27833 : Forces 15 137 13 [1,6,0,0,0,4,0,9,12,10,0,8,3,2] [] Required := by
  refine priced 25 [(1,p 0x74e5a872d231682a51cc4d134618830c2),(1,p 0x3a72d42d692649cc3cd24418820c2),(2,p 0x2d6b1e39cc3491c318818c2),(1,p 0x739c59218c6),(2,p 0x2108)] ?_
  decide +kernel

theorem step27834 : Forces 15 137 13 [1,6,0,0,0,4,0,9,0,10,12,8,3,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a49cc44f34518828c2),(2,p 0x1729282641cc3cd24418820c2),(2,p 0x1525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step16010 : Forces 15 137 12 [1,6,0,0,0,4,0,9,0,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step27828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27829⟩, step27830⟩, step27831⟩, True.intro⟩, step27832⟩, True.intro⟩, step27833⟩, True.intro⟩, step27834⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7096 : Forces 15 137 11 [1,6,0,0,0,4,0,9,0,10,0,8,3,2] [] Required := by
  refine advance 11 13 ?_ step16010
  decide +kernel

theorem step7097 : Forces 15 137 11 [1,6,0,0,0,4,0,9,0,0,10,8,3,2] [] Required := by
  refine priced 9998 [(25,p 0x75d39282a49cc4d134618830c2),(274,p 0x75d39282a49cc4cf34618830c2),(24,p 0x75931282a49cc4cf34618830c2),(224,p 0x65729282641cc44d24418820c2),(174,p 0x65529282641cc44d24418820c2),(224,p 0x65529282641cc3cd24418820c2),(224,p 0x5d529282241cc34d24418820c2),(348,p 0x5d325282241cc34b1c318818c2)] ?_
  decide +kernel

theorem step2919 : Forces 15 137 10 [1,6,0,0,0,4,0,9,0,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step7090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7091⟩, step7092⟩, step7093⟩, True.intro⟩, step7094⟩, True.intro⟩, step7095⟩, step7096⟩, step7097⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2920 : Forces 15 137 10 [1,6,0,0,0,4,0,0,9,0,0,8,3,2] [] Required := by
  refine priced 9997 [(444,p 0x1d74e524baa51cc4cf34618830c2),(223,p 0x1d64b524aa649cc3cd24418820c2),(111,p 0x1d64b524aa641cc3cd24418820c2),(333,p 0x1d5ca524aa641cc3cd24418820c2),(222,p 0x1754a52499e39cc3491c318818c2)] ?_
  decide +kernel

theorem step7098 : Forces 15 137 11 [1,6,0,0,0,4,0,0,0,9,0,8,3,2] [10] Required := by
  refine priced 58 [(4,p 0x1d396a32baa49cc44f34518828c2),(2,p 0x1d2d6a2eaa641cc3cd24418820c2),(2,p 0x2d6b2a9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step7099 : Forces 15 137 11 [1,6,10,0,0,4,0,0,0,9,0,8,3,2] [] Required := by
  refine priced 20 [(1,p 0xe9cb51755320e61e68a41842082102),(1,p 0x3a5ad45513c73986922106),(5,p 0x5ad65513c73986922106),(1,p 0x16b59544f1ce61a2108)] ?_
  decide +kernel

theorem step7100 : Forces 15 137 11 [1,6,0,10,0,4,0,0,0,9,0,8,3,2] [] Required := by
  refine priced 10000 [(526,p 0xe9cb51d5d528e622414834618830c2),(527,p 0xe98b51555320e61e314824418820c2),(526,p 0x1344739c18c6)] ?_
  decide +kernel

theorem step7101 : Forces 15 137 11 [1,6,0,0,10,4,0,0,0,9,0,8,3,2] [] Required := by
  refine priced 10000 [(523,p 0xe9cb51d5d528e61272913c618830c2),(233,p 0xe9cb51755120e60e728d24418820c2),(349,p 0xb5acaa278e73091c318818c2),(58,p 0x16b59544f1ce61218c6),(349,p 0x16b59344f1ce61218c6),(348,p 0x5ad64c842018c6)] ?_
  decide +kernel

theorem step7102 : Forces 15 137 11 [1,6,0,0,0,4,10,0,0,9,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x5ad64c842059218c6)] ?_
  decide +kernel

theorem step27835 : Forces 15 137 13 [1,6,0,0,0,4,0,10,0,9,0,8,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step27836 : Forces 15 137 13 [1,6,12,0,0,4,0,10,0,9,0,8,3,2] [] Required := by
  refine priced 10000 [(323,p 0x74e5a8b94941320e61e68841842082102),(967,p 0x74b5a8a94941120e61a68841842082102),(968,p 0xb5aca9294111ce61a2108),(1290,p 0xb5ac4a521ce71a2108)] ?_
  decide +kernel

theorem step27837 : Forces 15 137 13 [1,6,0,12,0,4,0,10,0,9,0,8,3,2] [] Required := by
  refine priced 50 [(1,p 0x74e5a8e96941528e626414834618830c2),(1,p 0x74e5a8e96941528e622394834618830c2),(4,p 0x74c5a8a94941320e61e314824418820c2),(2,p 0x25290e738529418c6),(1,p 0x4a52)] ?_
  decide +kernel

theorem step27838 : Forces 15 137 13 [1,6,0,0,12,4,0,10,0,9,0,8,3,2] [] Required := by
  refine priced 10004 [(541,p 0x74e5a8e96941528e612729134618830c2),(270,p 0x74e5a8b94941320e610728d2c418820c2),(540,p 0x16b5894a478e73091c318818c2)] ?_
  decide +kernel

theorem step27839 : Forces 15 137 13 [1,6,0,0,0,4,12,10,0,9,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x16b5894a459218c6)] ?_
  decide +kernel

theorem step27840 : Forces 15 137 13 [1,6,0,0,0,4,0,10,12,9,0,8,3,2] [] Required := by
  refine priced 25 [(1,p 0x74e5a872d231682a51cc4d134618830c2),(1,p 0x3a72d42d692649cc3cd24418820c2),(2,p 0x2d6b1e39cc3491c318818c2),(1,p 0x739c59218c6),(2,p 0x2108)] ?_
  decide +kernel

theorem step27841 : Forces 15 137 13 [1,6,0,0,0,4,0,10,0,9,12,8,3,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a49cc44f34518828c2),(2,p 0x1729282641cc3cd24418820c2),(2,p 0x1525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step16011 : Forces 15 137 12 [1,6,0,0,0,4,0,10,0,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step27835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27836⟩, step27837⟩, step27838⟩, True.intro⟩, step27839⟩, True.intro⟩, step27840⟩, True.intro⟩, step27841⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7103 : Forces 15 137 11 [1,6,0,0,0,4,0,10,0,9,0,8,3,2] [] Required := by
  refine advance 11 13 ?_ step16011
  decide +kernel

theorem step7104 : Forces 15 137 11 [1,6,0,0,0,4,0,0,10,9,0,8,3,2] [] Required := by
  refine priced 10000 [(179,p 0xe9cb50e5a4baa51cc4d134618830c2),(535,p 0xe9cb50e5a4baa51cc44f34518828c2),(715,p 0xb5ac99e39cc3491c318818c2),(357,p 0x111ce71218c6)] ?_
  decide +kernel

theorem step7105 : Forces 15 137 11 [1,6,0,0,0,4,0,0,0,9,10,8,3,2] [] Required := by
  refine priced 58 [(4,p 0x32baa49cc44f34518828c2),(2,p 0x2eaa641cc3cd24418820c2),(2,p 0x2a9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step2921 : Forces 15 137 10 [1,6,0,0,0,4,0,0,0,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step7098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7099⟩, step7100⟩, step7101⟩, True.intro⟩, step7102⟩, step7103⟩, step7104⟩, True.intro⟩, step7105⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2922 : Forces 15 137 10 [1,6,0,0,0,4,0,0,0,0,9,8,3,2] [] Required := by
  refine priced 58 [(4,p 0xeb2baa49cc44f34518828c2),(2,p 0xbaeaa641cc3cd24418820c2),(2,p 0xaaa9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step1623 : Forces 15 137 9 [1,6,0,0,0,4,0,0,0,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step2914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2915⟩, step2916⟩, step2917⟩, True.intro⟩, step2918⟩, step2919⟩, step2920⟩, step2921⟩, step2922⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
