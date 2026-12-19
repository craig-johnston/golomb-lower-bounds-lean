import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step6050 : Forces 15 137 11 [1,3,0,0,0,9,0,0,6,0,8,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3a731674c524baa49cc44f34518828c2),(2,p 0x3a73165cb524aa641cc3cd24418820c2),(2,p 0x731854a5249a239cc3491c318818c2)] ?_
  decide +kernel

theorem step13977 : Forces 15 137 12 [1,3,10,0,0,9,0,0,6,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925d524e62278c41852082902),(2,p 0x1d398b2e5a9255320e61e68841842082102),(2,p 0x398c2a52924d11ce61a2108)] ?_
  decide +kernel

theorem step13978 : Forces 15 137 12 [1,3,10,11,0,9,0,0,6,0,8,0,5,2] [] Required := by
  refine priced 33 [(1,p 0xe9cc59d31492ea92730f18a40c51862883142),(1,p 0xe9cc5992d492e992730f18a40c51852882942),(2,p 0x1d398b2e5a9255320e61e3148),(1,p 0x1d318b2e5a925511ce61a2948)] ?_
  decide +kernel

theorem step24892 : Forces 15 137 13 [1,3,10,0,11,9,0,0,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492ea92730839478c41852082902),(2,p 0xe9cc5972d492a990730739468841842082102),(2,p 0xe630a94a4934473982108)] ?_
  decide +kernel

theorem step24893 : Forces 15 137 13 [1,3,10,12,11,9,0,0,6,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492ea92730839439c8),(2,p 0x74e62cb96a4954c839839ca),(2,p 0x731854a5249a239cc)] ?_
  decide +kernel

theorem step39836 : Forces 15 137 16 [1,3,10,0,11,9,12,0,6,0,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step39837 : Forces 15 137 16 [1,3,10,15,11,9,12,0,6,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step39838 : Forces 15 137 16 [1,3,10,0,11,9,12,15,6,0,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step39839 : Forces 15 137 16 [1,3,10,0,11,9,12,0,6,15,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step39840 : Forces 15 137 16 [1,3,10,0,11,9,12,0,6,0,8,15,5,2] [] Required := by
  refine collision 4 6 11 13 20 ?_
  decide +kernel

theorem step37243 : Forces 15 137 15 [1,3,10,0,11,9,12,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step39836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39837⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39838⟩, True.intro⟩, step39839⟩, True.intro⟩, step39840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32972 : Forces 15 137 14 [1,3,10,0,11,9,12,0,6,0,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step37243
  decide +kernel

theorem step24894 : Forces 15 137 13 [1,3,10,0,11,9,12,0,6,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step32972
  decide +kernel

theorem step39841 : Forces 15 137 16 [1,3,10,0,11,9,0,12,6,0,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step39842 : Forces 15 137 16 [1,3,10,15,11,9,0,12,6,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step41438 : Forces 15 137 17 [1,3,10,0,11,9,15,12,6,0,8,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41439 : Forces 15 137 17 [1,3,10,16,11,9,15,12,6,0,8,0,5,2] [] Required := by
  refine collision 3 5 6 8 27 ?_
  decide +kernel

theorem step41440 : Forces 15 137 17 [1,3,10,0,11,9,15,12,6,16,8,0,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step41441 : Forces 15 137 17 [1,3,10,0,11,9,15,12,6,0,8,16,5,2] [] Required := by
  refine collision 5 7 10 12 24 ?_
  decide +kernel

theorem step39843 : Forces 15 137 16 [1,3,10,0,11,9,15,12,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step41438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41439⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41440⟩, True.intro⟩, step41441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39844 : Forces 15 137 16 [1,3,10,0,11,9,0,12,6,15,8,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x1d398b1cc50e624a94730939478c41862083102),(1,p 0xc63039ce)] ?_
  decide +kernel

theorem step39845 : Forces 15 137 16 [1,3,10,0,11,9,0,12,6,0,8,15,5,2] [] Required := by
  refine collision 4 6 11 13 20 ?_
  decide +kernel

theorem step37244 : Forces 15 137 15 [1,3,10,0,11,9,0,12,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step39841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39842⟩, True.intro⟩, True.intro⟩, step39843⟩, True.intro⟩, True.intro⟩, step39844⟩, True.intro⟩, step39845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32973 : Forces 15 137 14 [1,3,10,0,11,9,0,12,6,0,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step37244
  decide +kernel

theorem step24895 : Forces 15 137 13 [1,3,10,0,11,9,0,12,6,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step32973
  decide +kernel

theorem step24896 : Forces 15 137 13 [1,3,10,0,11,9,0,0,6,12,8,0,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step24897 : Forces 15 137 13 [1,3,10,0,11,9,0,0,6,0,8,12,5,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step13979 : Forces 15 137 12 [1,3,10,0,11,9,0,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step24892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24893⟩, True.intro⟩, True.intro⟩, step24894⟩, step24895⟩, True.intro⟩, step24896⟩, True.intro⟩, step24897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24898 : Forces 15 137 13 [1,3,10,0,0,9,11,0,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e25062278c41852082902),(2,p 0xe9cc5972d492a4a0e21061e68841842082102),(2,p 0xe630a94a49321071a2108)] ?_
  decide +kernel

theorem step24899 : Forces 15 137 13 [1,3,10,12,0,9,11,0,6,0,8,0,5,2] [] Required := by
  refine priced 9998 [(217,p 0x74e62ce9ca4972d071483131ca40e51872883942),(1087,p 0xe9cc5972d492a4a0e21061e3148),(218,p 0x74c62cb96a49321071e2948)] ?_
  decide +kernel

theorem step39846 : Forces 15 137 16 [1,3,10,0,12,9,11,0,6,0,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step39847 : Forces 15 137 16 [1,3,10,15,12,9,11,0,6,0,8,0,5,2] [] Required := by
  refine priced 10002 [(238,p 0x3a731674e524b94838a4184a0a),(1191,p 0x1d398b2e5a9254941c420c)] ?_
  decide +kernel

theorem step39848 : Forces 15 137 16 [1,3,10,0,12,9,11,15,6,0,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step39849 : Forces 15 137 16 [1,3,10,0,12,9,11,0,6,15,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step39850 : Forces 15 137 16 [1,3,10,0,12,9,11,0,6,0,8,15,5,2] [] Required := by
  refine collision 5 7 11 13 20 ?_
  decide +kernel

theorem step37245 : Forces 15 137 15 [1,3,10,0,12,9,11,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step39846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39847⟩, True.intro⟩, True.intro⟩, True.intro⟩, step39848⟩, True.intro⟩, step39849⟩, True.intro⟩, step39850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32974 : Forces 15 137 14 [1,3,10,0,12,9,11,0,6,0,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step37245
  decide +kernel

theorem step24900 : Forces 15 137 13 [1,3,10,0,12,9,11,0,6,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step32974
  decide +kernel

theorem step24901 : Forces 15 137 13 [1,3,10,0,0,9,11,12,6,0,8,0,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x1d398b2e5a9229481e68841842082102),(1428,p 0x6318294a162108),(1429,p 0xa528294a)] ?_
  decide +kernel

theorem step24902 : Forces 15 137 13 [1,3,10,0,0,9,11,0,6,12,8,0,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step24903 : Forces 15 137 13 [1,3,10,0,0,9,11,0,6,0,8,12,5,2] [] Required := by
  refine collision 5 7 10 12 20 ?_
  decide +kernel

theorem step13980 : Forces 15 137 12 [1,3,10,0,0,9,11,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step24898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24899⟩, step24900⟩, True.intro⟩, True.intro⟩, step24901⟩, True.intro⟩, step24902⟩, True.intro⟩, step24903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24904 : Forces 15 137 13 [1,3,10,0,0,9,0,11,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e62278c41852082902),(2,p 0xe9cc5972d4914a41320e61e68841842082102),(2,p 0xe630a94a4911ce61a2108)] ?_
  decide +kernel

theorem step24905 : Forces 15 137 13 [1,3,10,12,0,9,0,11,6,0,8,0,5,2] [] Required := by
  refine priced 10001 [(526,p 0x3a731664b5245a904c939878c520528c2944),(527,p 0x3a73165cb5245a904c939878c520528c2944),(526,p 0x1d398b2e5a922d482641cc3462902946)] ?_
  decide +kernel

theorem step39851 : Forces 15 137 16 [1,3,10,0,12,9,0,11,6,0,8,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step39852 : Forces 15 137 16 [1,3,10,15,12,9,0,11,6,0,8,0,5,2] [] Required := by
  refine priced 10002 [(182,p 0x74e62ce9ca48b520b94730939439c8),(91,p 0x74e62ce98a48b520b92730939439c8),(91,p 0x74e62ce98a48b520a92730839439c8),(363,p 0x3a731674b5245a904c939841ca),(91,p 0x3a73165cb52452904c839839ca),(364,p 0x1d398b2e5a924c839839ca)] ?_
  decide +kernel

theorem step41442 : Forces 15 137 17 [1,3,10,0,12,9,15,11,6,0,8,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41443 : Forces 15 137 17 [1,3,10,16,12,9,15,11,6,0,8,0,5,2] [] Required := by
  refine collision 2 4 6 8 26 ?_
  decide +kernel

theorem step41444 : Forces 15 137 17 [1,3,10,0,12,9,15,11,6,16,8,0,5,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step41445 : Forces 15 137 17 [1,3,10,0,12,9,15,11,6,0,8,16,5,2] [] Required := by
  refine collision 4 6 11 13 21 ?_
  decide +kernel

theorem step39853 : Forces 15 137 16 [1,3,10,0,12,9,15,11,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step41442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41443⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41444⟩, True.intro⟩, step41445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39854 : Forces 15 137 16 [1,3,10,0,12,9,0,11,6,15,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step39855 : Forces 15 137 16 [1,3,10,0,12,9,0,11,6,0,8,15,5,2] [] Required := by
  refine priced 10 [(1,p 0xb96a48a520990730739458841842082102),(1,p 0x5cb52452904c739858841842082102)] ?_
  decide +kernel

theorem step37246 : Forces 15 137 15 [1,3,10,0,12,9,0,11,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step39851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39852⟩, True.intro⟩, True.intro⟩, step39853⟩, True.intro⟩, True.intro⟩, step39854⟩, True.intro⟩, step39855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32975 : Forces 15 137 14 [1,3,10,0,12,9,0,11,6,0,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step37246
  decide +kernel

theorem step24906 : Forces 15 137 13 [1,3,10,0,12,9,0,11,6,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step32975
  decide +kernel

theorem step24907 : Forces 15 137 13 [1,3,10,0,0,9,12,11,6,0,8,0,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x1d398b2e5a9229481e68841842082102),(1428,p 0x6318294a162108),(1429,p 0xa528294a)] ?_
  decide +kernel

theorem step24908 : Forces 15 137 13 [1,3,10,0,0,9,0,11,6,12,8,0,5,2] [] Required := by
  refine priced 9999 [(678,p 0x74e62c7314398918c4172ce62678c41862083102),(169,p 0x1d398b18c5111ce61a58841842082102)] ?_
  decide +kernel

theorem step24909 : Forces 15 137 13 [1,3,10,0,0,9,0,11,6,0,8,12,5,2] [] Required := by
  refine collision 7 9 11 13 17 ?_
  decide +kernel

theorem step13981 : Forces 15 137 12 [1,3,10,0,0,9,0,11,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step24904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24905⟩, step24906⟩, True.intro⟩, step24907⟩, True.intro⟩, True.intro⟩, step24908⟩, True.intro⟩, step24909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13982 : Forces 15 137 12 [1,3,10,0,0,9,0,0,6,11,8,0,5,2] [] Required := by
  refine priced 10002 [(526,p 0xe9cc58e62873125d728e62678c41862083102),(176,p 0xe9cc58e62873125d524e61e68c41852082902),(263,p 0x3a731655320e61e58841842082102)] ?_
  decide +kernel

theorem step13983 : Forces 15 137 12 [1,3,10,0,0,9,0,0,6,0,8,11,5,2] [] Required := by
  refine priced 10000 [(1739,p 0x2e5a924d11ce61e58841842082102),(435,p 0x2e52924d11ce61a2108),(435,p 0x2a52924d11ce61a2108),(434,p 0xa94a4931ce71a2108)] ?_
  decide +kernel

theorem step6051 : Forces 15 137 11 [1,3,10,0,0,9,0,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step13977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step13978⟩, step13979⟩, True.intro⟩, step13980⟩, step13981⟩, True.intro⟩, step13982⟩, True.intro⟩, step13983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6052 : Forces 15 137 11 [1,3,0,10,0,9,0,0,6,0,8,0,5,2] [] Required := by
  refine priced 10001 [(68,p 0x1d398b3a72926572ce62641483c618830c2),(69,p 0x1d398b3a729265528e62641483c618830c2),(68,p 0x1d398b3a72925d528e626414834618830c2),(69,p 0x1d398b3a72925d528e622394834618830c2),(137,p 0x1d398b3a72925d524e622394834618830c2),(822,p 0x1d398b2e5a9255320e61e314824418820c2)] ?_
  decide +kernel

theorem step13984 : Forces 15 137 12 [1,3,0,0,10,9,0,0,6,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925d524e610728f34518828c2),(2,p 0x1d398b2e5a9255320e60e728d24418820c2),(2,p 0x1cc61529492688e73091c318818c2)] ?_
  decide +kernel

theorem step24910 : Forces 15 137 13 [1,3,11,0,10,9,0,0,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492ea92730839478c41852082902),(2,p 0xe9cc5972d492a990730739468841842082102),(2,p 0xe630a94a4934473982108)] ?_
  decide +kernel

theorem step24911 : Forces 15 137 13 [1,3,11,12,10,9,0,0,6,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492ea92730839439c8),(2,p 0x74e62cb96a4954c839839ca),(2,p 0x731854a5249a239cc)] ?_
  decide +kernel

theorem step32976 : Forces 15 137 14 [1,3,11,0,10,9,12,0,6,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step32977 : Forces 15 137 14 [1,3,11,13,10,9,12,0,6,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step32978 : Forces 15 137 14 [1,3,11,0,10,9,12,13,6,0,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step32979 : Forces 15 137 14 [1,3,11,0,10,9,12,0,6,13,8,0,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step32980 : Forces 15 137 14 [1,3,11,0,10,9,12,0,6,0,8,13,5,2] [] Required := by
  refine collision 5 7 10 12 21 ?_
  decide +kernel

theorem step24912 : Forces 15 137 13 [1,3,11,0,10,9,12,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step32976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32977⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32978⟩, True.intro⟩, step32979⟩, True.intro⟩, step32980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32981 : Forces 15 137 14 [1,3,11,0,10,9,0,12,6,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step32982 : Forces 15 137 14 [1,3,11,13,10,9,0,12,6,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step41446 : Forces 15 137 17 [1,3,11,0,10,9,13,12,6,0,8,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step41447 : Forces 15 137 17 [1,3,11,16,10,9,13,12,6,0,8,0,5,2] [] Required := by
  refine collision 0 4 6 9 31 ?_
  decide +kernel

theorem step41448 : Forces 15 137 17 [1,3,11,0,10,9,13,12,6,16,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step41449 : Forces 15 137 17 [1,3,11,0,10,9,13,12,6,0,8,16,5,2] [] Required := by
  refine collision 6 9 10 14 31 ?_
  decide +kernel

theorem step39856 : Forces 15 137 16 [1,3,11,0,10,9,13,12,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step41446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step41447⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step41448⟩, True.intro⟩, step41449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37247 : Forces 15 137 15 [1,3,11,0,10,9,13,12,6,0,8,0,5,2] [] Required := by
  refine advance 0 3 ?_ step39856
  decide +kernel

theorem step32983 : Forces 15 137 14 [1,3,11,0,10,9,13,12,6,0,8,0,5,2] [] Required := by
  refine advance 1 3 ?_ step37247
  decide +kernel

theorem step32984 : Forces 15 137 14 [1,3,11,0,10,9,0,12,6,13,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step32985 : Forces 15 137 14 [1,3,11,0,10,9,0,12,6,0,8,13,5,2] [] Required := by
  refine collision 7 9 11 13 18 ?_
  decide +kernel

theorem step24913 : Forces 15 137 13 [1,3,11,0,10,9,0,12,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step32981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32982⟩, True.intro⟩, True.intro⟩, step32983⟩, True.intro⟩, True.intro⟩, step32984⟩, True.intro⟩, step32985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24914 : Forces 15 137 13 [1,3,11,0,10,9,0,0,6,12,8,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0x74e62c731439892ea92730939478c41862083102),(370,p 0x1cc6134473982108)] ?_
  decide +kernel

theorem step24915 : Forces 15 137 13 [1,3,11,0,10,9,0,0,6,0,8,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step13985 : Forces 15 137 12 [1,3,11,0,10,9,0,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step24910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24911⟩, True.intro⟩, True.intro⟩, step24912⟩, step24913⟩, True.intro⟩, step24914⟩, True.intro⟩, step24915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13986 : Forces 15 137 12 [1,3,0,11,10,9,0,0,6,0,8,0,5,2] [] Required := by
  refine priced 10003 [(667,p 0xe9cc59d39492ea92730939441c834618830c2),(222,p 0xe9cc5992d492a992730839439c82c518828c2)] ?_
  decide +kernel

theorem step24916 : Forces 15 137 13 [1,3,0,0,10,9,11,0,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step32986 : Forces 15 137 14 [1,3,12,0,10,9,11,0,6,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step32987 : Forces 15 137 14 [1,3,12,13,10,9,11,0,6,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step32988 : Forces 15 137 14 [1,3,12,0,10,9,11,13,6,0,8,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step32989 : Forces 15 137 14 [1,3,12,0,10,9,11,0,6,13,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step32990 : Forces 15 137 14 [1,3,12,0,10,9,11,0,6,0,8,13,5,2] [] Required := by
  refine collision 5 7 11 14 20 ?_
  decide +kernel

theorem step24917 : Forces 15 137 13 [1,3,12,0,10,9,11,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step32986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32987⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32988⟩, True.intro⟩, step32989⟩, True.intro⟩, step32990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24918 : Forces 15 137 13 [1,3,0,12,10,9,11,0,6,0,8,0,5,2] [] Required := by
  refine priced 9999 [(241,p 0x74e62ce9ca4992d071483094144a0834618830c2),(281,p 0x3a731674e524b9483894184a0a34618830c2),(121,p 0x1d398b325a9254941c4a0c2c518828c2),(441,p 0x1d398b2e5a924c941c420c24418820c2)] ?_
  decide +kernel

theorem step24919 : Forces 15 137 13 [1,3,0,0,10,9,11,12,6,0,8,0,5,2] [] Required := by
  refine priced 9997 [(333,p 0x3a731674e5245a902d4714a30f34618830c2),(917,p 0xe9cc5972d4914a40d24418820c2),(83,p 0xe9cc5972d4914a40b1c318818c2)] ?_
  decide +kernel

theorem step24920 : Forces 15 137 13 [1,3,0,0,10,9,11,0,6,12,8,0,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step24921 : Forces 15 137 13 [1,3,0,0,10,9,11,0,6,0,8,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step13987 : Forces 15 137 12 [1,3,0,0,10,9,11,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step24916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24917⟩, step24918⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24919⟩, True.intro⟩, step24920⟩, True.intro⟩, step24921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24922 : Forces 15 137 13 [1,3,0,0,10,9,0,11,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step32991 : Forces 15 137 14 [1,3,12,0,10,9,0,11,6,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step32992 : Forces 15 137 14 [1,3,12,13,10,9,0,11,6,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step37248 : Forces 15 137 15 [1,3,12,0,10,9,13,11,6,0,8,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step37249 : Forces 15 137 15 [1,3,12,14,10,9,13,11,6,0,8,0,5,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step37250 : Forces 15 137 15 [1,3,12,0,10,9,13,11,6,14,8,0,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step37251 : Forces 15 137 15 [1,3,12,0,10,9,13,11,6,0,8,14,5,2] [] Required := by
  refine collision 4 6 11 13 19 ?_
  decide +kernel

theorem step32993 : Forces 15 137 14 [1,3,12,0,10,9,13,11,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step37248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37249⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37250⟩, True.intro⟩, step37251⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32994 : Forces 15 137 14 [1,3,12,0,10,9,0,11,6,13,8,0,5,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step32995 : Forces 15 137 14 [1,3,12,0,10,9,0,11,6,0,8,13,5,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step24923 : Forces 15 137 13 [1,3,12,0,10,9,0,11,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step32991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32992⟩, True.intro⟩, True.intro⟩, step32993⟩, True.intro⟩, True.intro⟩, step32994⟩, True.intro⟩, step32995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24924 : Forces 15 137 13 [1,3,0,12,10,9,0,11,6,0,8,0,5,2] [] Required := by
  refine priced 9997 [(57,p 0x74e62ce9ca48c520b94730939449c834618830c2),(288,p 0x74e62ce9ca48c520a92730939441c834618830c2),(172,p 0x74e62ce98a48b520a92730939439c834618830c2),(632,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step24925 : Forces 15 137 13 [1,3,0,0,10,9,12,11,6,0,8,0,5,2] [] Required := by
  refine priced 9997 [(333,p 0x3a731674e5245a902d4714a30f34618830c2),(917,p 0xe9cc5972d4914a40d24418820c2),(83,p 0xe9cc5972d4914a40b1c318818c2)] ?_
  decide +kernel

theorem step24926 : Forces 15 137 13 [1,3,0,0,10,9,0,11,6,12,8,0,5,2] [] Required := by
  refine priced 10001 [(190,p 0x74e62c731439891cc41728e612728f34618830c2),(381,p 0x3a7316398a1cc49728e612728f34618830c2),(191,p 0x3a7316398a1cc49528e612728f34618830c2),(95,p 0xe63088e73091c318818c2)] ?_
  decide +kernel

theorem step24927 : Forces 15 137 13 [1,3,0,0,10,9,0,11,6,0,8,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step13988 : Forces 15 137 12 [1,3,0,0,10,9,0,11,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step24922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24923⟩, step24924⟩, True.intro⟩, True.intro⟩, step24925⟩, True.intro⟩, True.intro⟩, step24926⟩, True.intro⟩, step24927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13989 : Forces 15 137 12 [1,3,0,0,10,9,0,0,6,11,8,0,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step13990 : Forces 15 137 12 [1,3,0,0,10,9,0,0,6,0,8,11,5,2] [] Required := by
  refine collision 4 6 10 12 19 ?_
  decide +kernel

theorem step6053 : Forces 15 137 11 [1,3,0,0,10,9,0,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step13984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13985⟩, step13986⟩, True.intro⟩, True.intro⟩, step13987⟩, step13988⟩, True.intro⟩, step13989⟩, True.intro⟩, step13990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13991 : Forces 15 137 12 [1,3,0,0,0,9,10,0,6,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c4a0c44f34518828c2),(2,p 0x1d398b2e5a9254941c420c3cd24418820c2),(2,p 0x1cc615294926420e3491c318818c2)] ?_
  decide +kernel

theorem step13992 : Forces 15 137 12 [1,3,11,0,0,9,10,0,6,0,8,0,5,2] [] Required := by
  refine priced 10004 [(455,p 0xe9cc59d39492e5a0e29062678c41862083102),(151,p 0xe9cc5972d492a4a0e25061e68a41842082102),(606,p 0xe9cc5972d49264a0e21061e58841842082102)] ?_
  decide +kernel

theorem step13993 : Forces 15 137 12 [1,3,0,11,0,9,10,0,6,0,8,0,5,2] [] Required := by
  refine priced 10002 [(208,p 0xe9cc59d39492e5a0e290626414834618830c2),(209,p 0xe9cc59d39492e520e250622394834618830c2),(833,p 0xe9cc5972d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step24928 : Forces 15 137 13 [1,3,0,0,11,9,10,0,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step32996 : Forces 15 137 14 [1,3,12,0,11,9,10,0,6,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step32997 : Forces 15 137 14 [1,3,12,13,11,9,10,0,6,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step32998 : Forces 15 137 14 [1,3,12,0,11,9,10,13,6,0,8,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step32999 : Forces 15 137 14 [1,3,12,0,11,9,10,0,6,13,8,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step33000 : Forces 15 137 14 [1,3,12,0,11,9,10,0,6,0,8,13,5,2] [] Required := by
  refine collision 4 6 11 14 20 ?_
  decide +kernel

theorem step24929 : Forces 15 137 13 [1,3,12,0,11,9,10,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step32996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32997⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32998⟩, True.intro⟩, step32999⟩, True.intro⟩, step33000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24930 : Forces 15 137 13 [1,3,0,12,11,9,10,0,6,0,8,0,5,2] [] Required := by
  refine priced 9999 [(241,p 0x74e62ce9ca4992d071483094144a0834618830c2),(281,p 0x3a731674e524b9483894184a0a34618830c2),(121,p 0x1d398b325a9254941c4a0c2c518828c2),(441,p 0x1d398b2e5a924c941c420c24418820c2)] ?_
  decide +kernel

theorem step24931 : Forces 15 137 13 [1,3,0,0,11,9,10,12,6,0,8,0,5,2] [] Required := by
  refine priced 9997 [(333,p 0x3a731674e5245a902d4714a30f34618830c2),(917,p 0xe9cc5972d4914a40d24418820c2),(83,p 0xe9cc5972d4914a40b1c318818c2)] ?_
  decide +kernel

theorem step24932 : Forces 15 137 13 [1,3,0,0,11,9,10,0,6,12,8,0,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step24933 : Forces 15 137 13 [1,3,0,0,11,9,10,0,6,0,8,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step13994 : Forces 15 137 12 [1,3,0,0,11,9,10,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step24928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24929⟩, step24930⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24931⟩, True.intro⟩, step24932⟩, True.intro⟩, step24933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13995 : Forces 15 137 12 [1,3,0,0,0,9,10,11,6,0,8,0,5,2] [] Required := by
  refine priced 10002 [(119,p 0xe9cc59d39491ca40c51c5a8c5d33c718838c2),(238,p 0x74e62cc96a48b520528e44d24418820c2),(1072,p 0x3a73165cb52452903cd24418820c2),(119,p 0xa528294a1c318818c2)] ?_
  decide +kernel

theorem step13996 : Forces 15 137 12 [1,3,0,0,0,9,10,0,6,11,8,0,5,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step13997 : Forces 15 137 12 [1,3,0,0,0,9,10,0,6,0,8,11,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step6054 : Forces 15 137 11 [1,3,0,0,0,9,10,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step13991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13992⟩, step13993⟩, step13994⟩, True.intro⟩, True.intro⟩, step13995⟩, True.intro⟩, step13996⟩, True.intro⟩, step13997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13998 : Forces 15 137 12 [1,3,0,0,0,9,0,10,6,0,8,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a49cc44f34518828c2),(2,p 0x1d398b2e5a9229482641cc3cd24418820c2),(2,p 0x1cc61529492239cc3491c318818c2)] ?_
  decide +kernel

theorem step24934 : Forces 15 137 13 [1,3,11,0,0,9,0,10,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e62278c41852082902),(2,p 0xe9cc5972d4914a41320e61e68841842082102),(2,p 0xe630a94a4911ce61a2108)] ?_
  decide +kernel

theorem step24935 : Forces 15 137 13 [1,3,11,12,0,9,0,10,6,0,8,0,5,2] [] Required := by
  refine priced 10001 [(526,p 0x3a731664b5245a904c939878c520528c2944),(527,p 0x3a73165cb5245a904c939878c520528c2944),(526,p 0x1d398b2e5a922d482641cc3462902946)] ?_
  decide +kernel

theorem step33001 : Forces 15 137 14 [1,3,11,0,12,9,0,10,6,0,8,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839478c41852082902),(2,p 0x74e62cb96a48a520990730739468841842082102),(2,p 0x398c2a52924473982108)] ?_
  decide +kernel

theorem step33002 : Forces 15 137 14 [1,3,11,13,12,9,0,10,6,0,8,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520a92730839439c8),(2,p 0x3a73165cb52452904c839839ca),(2,p 0x1cc61529492239cc)] ?_
  decide +kernel

theorem step33003 : Forces 15 137 14 [1,3,11,0,12,9,13,10,6,0,8,0,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x74e62cb96a48a52068841842082102),(1666,p 0x5294)] ?_
  decide +kernel

theorem step33004 : Forces 15 137 14 [1,3,11,0,12,9,0,10,6,13,8,0,5,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step33005 : Forces 15 137 14 [1,3,11,0,12,9,0,10,6,0,8,13,5,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step24936 : Forces 15 137 13 [1,3,11,0,12,9,0,10,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step33001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step33002⟩, True.intro⟩, True.intro⟩, step33003⟩, True.intro⟩, True.intro⟩, step33004⟩, True.intro⟩, step33005⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24937 : Forces 15 137 13 [1,3,11,0,0,9,12,10,6,0,8,0,5,2] [] Required := by
  refine priced 10002 [(1429,p 0x1d398b2e5a9229481e68841842082102),(1428,p 0x6318294a162108),(1429,p 0xa528294a)] ?_
  decide +kernel

theorem step24938 : Forces 15 137 13 [1,3,11,0,0,9,0,10,6,12,8,0,5,2] [] Required := by
  refine priced 9999 [(678,p 0x74e62c7314398918c4172ce62678c41862083102),(169,p 0x1d398b18c5111ce61a58841842082102)] ?_
  decide +kernel

theorem step24939 : Forces 15 137 13 [1,3,11,0,0,9,0,10,6,0,8,12,5,2] [] Required := by
  refine priced 10000 [(690,p 0x192d4914a41320e61e68841842082102),(344,p 0x172d4914a41320e61e68841842082102),(690,p 0x172d4914a41120e61a58841842082102),(345,p 0xa94a4911ce61a2108)] ?_
  decide +kernel

theorem step13999 : Forces 15 137 12 [1,3,11,0,0,9,0,10,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step24934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step24935⟩, step24936⟩, True.intro⟩, step24937⟩, True.intro⟩, True.intro⟩, step24938⟩, True.intro⟩, step24939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14000 : Forces 15 137 12 [1,3,0,11,0,9,0,10,6,0,8,0,5,2] [] Required := by
  refine priced 9999 [(233,p 0xe9cc59d394918a41728e626414834618830c2),(193,p 0xe9cc59d314916a41524e622394834618830c2),(78,p 0xe9cc5972d4916a41320e61e314824418820c2),(659,p 0xe9cc5972d4914a41320e61e314824418820c2),(77,p 0xe9cc5972d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step24940 : Forces 15 137 13 [1,3,0,0,11,9,0,10,6,0,8,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step24941 : Forces 15 137 13 [1,3,12,0,11,9,0,10,6,0,8,0,5,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step24942 : Forces 15 137 13 [1,3,0,12,11,9,0,10,6,0,8,0,5,2] [] Required := by
  refine priced 9997 [(57,p 0x74e62ce9ca48c520b94730939449c834618830c2),(288,p 0x74e62ce9ca48c520a92730939441c834618830c2),(172,p 0x74e62ce98a48b520a92730939439c834618830c2),(632,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step24943 : Forces 15 137 13 [1,3,0,0,11,9,12,10,6,0,8,0,5,2] [] Required := by
  refine priced 9997 [(333,p 0x3a731674e5245a902d4714a30f34618830c2),(917,p 0xe9cc5972d4914a40d24418820c2),(83,p 0xe9cc5972d4914a40b1c318818c2)] ?_
  decide +kernel

theorem step24944 : Forces 15 137 13 [1,3,0,0,11,9,0,10,6,12,8,0,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step24945 : Forces 15 137 13 [1,3,0,0,11,9,0,10,6,0,8,12,5,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step14001 : Forces 15 137 12 [1,3,0,0,11,9,0,10,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step24940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24941⟩, step24942⟩, True.intro⟩, True.intro⟩, step24943⟩, True.intro⟩, True.intro⟩, step24944⟩, True.intro⟩, step24945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14002 : Forces 15 137 12 [1,3,0,0,0,9,11,10,6,0,8,0,5,2] [] Required := by
  refine priced 10002 [(119,p 0xe9cc59d39491ca40c51c5a8c5d33c718838c2),(238,p 0x74e62cc96a48b520528e44d24418820c2),(1072,p 0x3a73165cb52452903cd24418820c2),(119,p 0xa528294a1c318818c2)] ?_
  decide +kernel

theorem step14003 : Forces 15 137 12 [1,3,0,0,0,9,0,10,6,11,8,0,5,2] [] Required := by
  refine priced 34 [(1,p 0xe9cc58e628731239882e59cc55134618830c2),(1,p 0xe9cc58e628731231882e51cc4cd34618830c2),(1,p 0x1d398b2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step14004 : Forces 15 137 12 [1,3,0,0,0,9,0,10,6,0,8,11,5,2] [] Required := by
  refine collision 7 9 11 13 16 ?_
  decide +kernel

theorem step6055 : Forces 15 137 11 [1,3,0,0,0,9,0,10,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step13998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13999⟩, step14000⟩, step14001⟩, True.intro⟩, step14002⟩, True.intro⟩, True.intro⟩, step14003⟩, True.intro⟩, step14004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6056 : Forces 15 137 11 [1,3,0,0,0,9,0,0,6,10,8,0,5,2] [] Required := by
  refine priced 9997 [(395,p 0x1d398b1cc50e624cae59cc4cf34618830c2),(131,p 0x1d398b1cc50e624baa49cc44f34518828c2),(132,p 0x1d398b1cc50e624baa49cc3cf34518828c2),(131,p 0x1d398b1cc50c624baa49cc3cf34518828c2),(395,p 0xc63089e39cc2c91c318818c2)] ?_
  decide +kernel

theorem step6057 : Forces 15 137 11 [1,3,0,0,0,9,0,0,6,0,8,10,5,2] [] Required := by
  refine priced 10002 [(233,p 0x74e524caa49cc4cf34618830c2),(67,p 0x74e524ba649cc44f34618830c2),(100,p 0x74c524aa649cc44f24418820c2),(767,p 0x5cb524aa641cc3cd24418820c2),(400,p 0x5ca5249a239cc34b1c318818c2),(133,p 0x739c294a)] ?_
  decide +kernel

theorem step2557 : Forces 15 137 10 [1,3,0,0,0,9,0,0,6,0,8,0,5,2] [] Required := by
  refine splitGap ?_ step6050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6051⟩, step6052⟩, step6053⟩, True.intro⟩, step6054⟩, step6055⟩, True.intro⟩, step6056⟩, True.intro⟩, step6057⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
