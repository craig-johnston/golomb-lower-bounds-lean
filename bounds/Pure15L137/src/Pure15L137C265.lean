import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step1062 : Forces 15 137 8 [1,0,6,0,0,4,0,0,0,0,0,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0xebaeb2baa49cc44f1883162882),(2,p 0xebabaeaa641cc3cd1083122082),(2,p 0x3abaaaa688e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step2923 : Forces 15 137 10 [1,7,6,0,0,4,0,0,0,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x75d7595d524e62278c41852082902),(2,p 0x75d5d755320e61e68841842082102),(2,p 0x7575554d11ce61a2108)] ?_
  decide +kernel

theorem step2924 : Forces 15 137 10 [1,7,6,9,0,4,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3aebacaea9273111ca40c51852882942),(2,p 0x75d5d755320e61e3148),(2,p 0x1d5d5553447398314a)] ?_
  decide +kernel

theorem step2925 : Forces 15 137 10 [1,7,6,0,9,4,0,0,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step2926 : Forces 15 137 10 [1,7,6,0,0,4,9,0,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step7106 : Forces 15 137 11 [1,7,6,0,0,4,0,9,0,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3aebac96941524e62278c41852082902),(2,p 0x3aeaeb94941320e61e68841842082102),(2,p 0x3abaaa9294111ce61a2108)] ?_
  decide +kernel

theorem step7107 : Forces 15 137 11 [1,7,6,10,0,4,0,9,0,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1d75d64b4a0a9273111ca40c51852882942),(2,p 0x3aeaeb94941320e61e3148),(2,p 0xeaeaaa4a50447398314a)] ?_
  decide +kernel

theorem step7108 : Forces 15 137 11 [1,7,6,0,10,4,0,9,0,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step7109 : Forces 15 137 11 [1,7,6,0,0,4,10,9,0,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step16012 : Forces 15 137 12 [1,7,6,0,0,4,0,9,10,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a41524e62278c41852082902),(2,p 0x1d7572d4914a41320e61e68841842082102),(2,p 0xeaea94a4911ce61a2108)] ?_
  decide +kernel

theorem step16013 : Forces 15 137 12 [1,7,6,11,0,4,0,9,10,0,0,0,3,2] [] Required := by
  refine priced 10003 [(278,p 0xebae9ca48b520a9273111ca40c51862883142),(833,p 0x1d7572d4914a41320e61e3148),(556,p 0x1d5d7294914a41120e61a3148)] ?_
  decide +kernel

theorem step16014 : Forces 15 137 12 [1,7,6,0,11,4,0,9,10,0,0,0,3,2] [] Required := by
  refine priced 10003 [(185,p 0xebae9aa48b520a94730939478c41862083102),(371,p 0xebae98a48b520a94730939478c41862083102),(185,p 0xebae98a48b520992730839468c41862083102),(555,p 0xeae52943c73982108),(741,p 0x195ca52839ce)] ?_
  decide +kernel

theorem step16015 : Forces 15 137 12 [1,7,6,0,0,4,11,9,10,0,0,0,3,2] [] Required := by
  refine priced 10000 [(98,p 0xebae9ca48b5205a8e29462678e41862083102),(20,p 0x75d74e5245a9029472678e41862083102),(98,p 0x75d74d5245a9029472678e41862083102),(19,p 0x75d74d5245a9029472268c41862083102),(196,p 0x75d74b5245a9029472268c41852082902),(157,p 0x75d74b524529029472268c41852082902),(373,p 0x3aeae5a9229481e58a41842082102),(215,p 0x7595ca5246922106),(275,p 0x7575ca5246922106),(39,p 0x1b5ca528294a),(118,p 0x195ca528294a)] ?_
  decide +kernel

theorem step16016 : Forces 15 137 12 [1,7,6,0,0,4,0,9,10,11,0,0,3,2] [] Required := by
  refine priced 9997 [(247,p 0xeba72d4396916b41728e62678c41862083102),(370,p 0xeba72d4396916b41528e62278c41862083102),(124,p 0x3ab96b51120e61a48841842082102),(740,p 0xeae5ad44473986922106)] ?_
  decide +kernel

theorem step27842 : Forces 15 137 13 [1,7,6,0,0,4,0,9,10,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e62278c41852082902),(2,p 0xe9cc5972d4914a41320e61e68841842082102),(2,p 0xe630a94a4911ce61a2108)] ?_
  decide +kernel

theorem step27843 : Forces 15 137 13 [1,7,6,12,0,4,0,9,10,0,11,0,3,2] [] Required := by
  refine priced 10002 [(357,p 0x74e62ce98a48b520a9273111ca40c51862883142),(1072,p 0xe9cc5972d4914a41320e61e3148)] ?_
  decide +kernel

theorem step27844 : Forces 15 137 13 [1,7,6,0,12,4,0,9,10,0,11,0,3,2] [] Required := by
  refine priced 9999 [(357,p 0x74e62ce9ca48b520a94730939478c41862083102),(357,p 0x74e62ce98a48b520a94730939478c41862083102),(715,p 0xe63052943c73982108)] ?_
  decide +kernel

theorem step27845 : Forces 15 137 13 [1,7,6,0,0,4,12,9,10,0,11,0,3,2] [] Required := by
  refine priced 10002 [(357,p 0x74e62ce98a48b5205a8e29462678c41862083102),(1072,p 0x1d398b2e5a9229481e58841842082102)] ?_
  decide +kernel

theorem step27846 : Forces 15 137 13 [1,7,6,0,0,4,0,9,10,12,11,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x3a7316398a1cc49728e62678c41862083102),(1,p 0x1d398b1ac51324e61e68a41842082102)] ?_
  decide +kernel

theorem step27847 : Forces 15 137 13 [1,7,6,0,0,4,0,9,10,0,11,12,3,2] [] Required := by
  refine priced 10000 [(1304,p 0x172d4914a41320e61e68841842082102),(435,p 0x2e52924473986922106),(435,p 0xb94a48739c6922106),(435,p 0x2a52921ce71a2108)] ?_
  decide +kernel

theorem step16017 : Forces 15 137 12 [1,7,6,0,0,4,0,9,10,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step27842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27843⟩, step27844⟩, True.intro⟩, step27845⟩, True.intro⟩, True.intro⟩, step27846⟩, True.intro⟩, step27847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16018 : Forces 15 137 12 [1,7,6,0,0,4,0,9,10,0,0,11,3,2] [] Required := by
  refine collision 0 3 11 13 14 ?_
  decide +kernel

theorem step7110 : Forces 15 137 11 [1,7,6,0,0,4,0,9,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step16012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16013⟩, step16014⟩, True.intro⟩, step16015⟩, True.intro⟩, True.intro⟩, step16016⟩, step16017⟩, step16018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7111 : Forces 15 137 11 [1,7,6,0,0,4,0,9,0,10,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x1d74e5a8b96941524e62268c41852082902),(834,p 0x7572d6a2a4a504473986922106)] ?_
  decide +kernel

theorem step16019 : Forces 15 137 12 [1,7,6,0,0,4,0,9,0,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96941524e62278c41852082902),(2,p 0x1d398b2eb94941320e61e68841842082102),(2,p 0x398c2aa9294111ce61a2108)] ?_
  decide +kernel

theorem step16020 : Forces 15 137 12 [1,7,6,11,0,4,0,9,0,0,10,0,3,2] [] Required := by
  refine priced 10002 [(357,p 0xe9cc59d64b4a0a9273111ca40c51862883142),(1072,p 0x1d398b2eb94941320e61e3148)] ?_
  decide +kernel

theorem step16021 : Forces 15 137 12 [1,7,6,0,11,4,0,9,0,0,10,0,3,2] [] Required := by
  refine priced 10003 [(541,p 0xe9cc59d64b4a0a92730939478c41862083102),(270,p 0xe9cc59d5cb4a0992730839468c41852082902),(270,p 0xe630aa64a503c73982108),(1351,p 0x63185494a439ce)] ?_
  decide +kernel

theorem step16022 : Forces 15 137 12 [1,7,6,0,0,4,11,9,0,0,10,0,3,2] [] Required := by
  refine priced 7 [(1,p 0xe9cc5995ca4a04a4e25262268a41842082102)] ?_
  decide +kernel

theorem step27848 : Forces 15 137 13 [1,7,6,0,0,4,0,9,11,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e62278c41852082902),(2,p 0xe9cc5972d4914a41320e61e68841842082102),(2,p 0xe630a94a4911ce61a2108)] ?_
  decide +kernel

theorem step27849 : Forces 15 137 13 [1,7,6,12,0,4,0,9,11,0,10,0,3,2] [] Required := by
  refine priced 10002 [(357,p 0x74e62ce98a48b520a9273111ca40c51862883142),(1072,p 0xe9cc5972d4914a41320e61e3148)] ?_
  decide +kernel

theorem step27850 : Forces 15 137 13 [1,7,6,0,12,4,0,9,11,0,10,0,3,2] [] Required := by
  refine priced 9999 [(357,p 0x74e62ce9ca48b520a94730939478c41862083102),(357,p 0x74e62ce98a48b520a94730939478c41862083102),(715,p 0xe63052943c73982108)] ?_
  decide +kernel

theorem step27851 : Forces 15 137 13 [1,7,6,0,0,4,12,9,11,0,10,0,3,2] [] Required := by
  refine priced 10002 [(357,p 0x74e62ce98a48b5205a8e29462678c41862083102),(1072,p 0x1d398b2e5a9229481e58841842082102)] ?_
  decide +kernel

theorem step27852 : Forces 15 137 13 [1,7,6,0,0,4,0,9,11,12,10,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x3a7316398a1cc49728e62678c41862083102),(1,p 0x1d398b1ac51324e61e68a41842082102)] ?_
  decide +kernel

theorem step27853 : Forces 15 137 13 [1,7,6,0,0,4,0,9,11,0,10,12,3,2] [] Required := by
  refine priced 10000 [(1304,p 0x172d4914a41320e61e68841842082102),(435,p 0x2e52924473986922106),(435,p 0xb94a48739c6922106),(435,p 0x2a52921ce71a2108)] ?_
  decide +kernel

theorem step16023 : Forces 15 137 12 [1,7,6,0,0,4,0,9,11,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step27848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27849⟩, step27850⟩, True.intro⟩, step27851⟩, True.intro⟩, True.intro⟩, step27852⟩, True.intro⟩, step27853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16024 : Forces 15 137 12 [1,7,6,0,0,4,0,9,0,11,10,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0xe9cc58e628b96941524e62268c41852082902),(834,p 0x398c2a4a504473986922106)] ?_
  decide +kernel

theorem step16025 : Forces 15 137 12 [1,7,6,0,0,4,0,9,0,0,10,11,3,2] [] Required := by
  refine collision 0 3 11 13 14 ?_
  decide +kernel

theorem step7112 : Forces 15 137 11 [1,7,6,0,0,4,0,9,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step16019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16020⟩, step16021⟩, True.intro⟩, step16022⟩, True.intro⟩, step16023⟩, step16024⟩, True.intro⟩, step16025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7113 : Forces 15 137 11 [1,7,6,0,0,4,0,9,0,0,0,10,3,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

theorem step2927 : Forces 15 137 10 [1,7,6,0,0,4,0,9,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step7106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7107⟩, step7108⟩, True.intro⟩, step7109⟩, True.intro⟩, step7110⟩, step7111⟩, step7112⟩, step7113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2928 : Forces 15 137 10 [1,7,6,0,0,4,0,0,9,0,0,0,3,2] [] Required := by
  refine priced 10005 [(455,p 0x3aeba72925d528e62678c41862083102),(454,p 0x3aeae5a9255324e61e68a41842082102),(455,p 0xeb2b94a4934473986922106)] ?_
  decide +kernel

theorem step2929 : Forces 15 137 10 [1,7,6,0,0,4,0,0,0,9,0,0,3,2] [] Required := by
  refine priced 10003 [(667,p 0x3ae9cb51b5d528e62278c41862083102),(666,p 0xeb25ad45534483986922106)] ?_
  decide +kernel

theorem step7114 : Forces 15 137 11 [1,7,6,0,0,4,0,0,0,0,9,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3a73167595d524e62278c41852082902),(2,p 0x3a73165d755320e61e68841842082102),(2,p 0x73185554d11ce61a2108)] ?_
  decide +kernel

theorem step7115 : Forces 15 137 11 [1,7,6,10,0,4,0,0,0,0,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3acaea9273111ca40c51852882942),(2,p 0x3a73165d755320e61e3148),(2,p 0x1cc615553447398314a)] ?_
  decide +kernel

theorem step7116 : Forces 15 137 11 [1,7,6,0,10,4,0,0,0,0,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step7117 : Forces 15 137 11 [1,7,6,0,0,4,10,0,0,0,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step16026 : Forces 15 137 12 [1,7,6,0,0,4,0,10,0,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96941524e62278c41852082902),(2,p 0x1d398b2eb94941320e61e68841842082102),(2,p 0x398c2aa9294111ce61a2108)] ?_
  decide +kernel

theorem step16027 : Forces 15 137 12 [1,7,6,11,0,4,0,10,0,0,9,0,3,2] [] Required := by
  refine priced 10002 [(357,p 0xe9cc59d64b4a0a9273111ca40c51862883142),(1072,p 0x1d398b2eb94941320e61e3148)] ?_
  decide +kernel

theorem step16028 : Forces 15 137 12 [1,7,6,0,11,4,0,10,0,0,9,0,3,2] [] Required := by
  refine priced 10003 [(541,p 0xe9cc59d64b4a0a92730939478c41862083102),(270,p 0xe9cc59d5cb4a0992730839468c41852082902),(270,p 0xe630aa64a503c73982108),(1351,p 0x63185494a439ce)] ?_
  decide +kernel

theorem step16029 : Forces 15 137 12 [1,7,6,0,0,4,11,10,0,0,9,0,3,2] [] Required := by
  refine priced 10003 [(435,p 0xe9cc59d5cb4a0524e29262278c41862083102),(435,p 0x74e62cbae525025271e68841842082102),(869,p 0xe98c5975494a06922106),(435,p 0x5494a4294a)] ?_
  decide +kernel

theorem step27854 : Forces 15 137 13 [1,7,6,0,0,4,0,10,11,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e62278c41852082902),(2,p 0xe9cc5972d4914a41320e61e68841842082102),(2,p 0xe630a94a4911ce61a2108)] ?_
  decide +kernel

theorem step27855 : Forces 15 137 13 [1,7,6,12,0,4,0,10,11,0,9,0,3,2] [] Required := by
  refine priced 10002 [(357,p 0x74e62ce98a48b520a9273111ca40c51862883142),(1072,p 0xe9cc5972d4914a41320e61e3148)] ?_
  decide +kernel

theorem step27856 : Forces 15 137 13 [1,7,6,0,12,4,0,10,11,0,9,0,3,2] [] Required := by
  refine priced 9999 [(357,p 0x74e62ce9ca48b520a94730939478c41862083102),(357,p 0x74e62ce98a48b520a94730939478c41862083102),(715,p 0xe63052943c73982108)] ?_
  decide +kernel

theorem step27857 : Forces 15 137 13 [1,7,6,0,0,4,12,10,11,0,9,0,3,2] [] Required := by
  refine priced 10002 [(357,p 0x74e62ce98a48b5205a8e29462678c41862083102),(1072,p 0x1d398b2e5a9229481e58841842082102)] ?_
  decide +kernel

theorem step27858 : Forces 15 137 13 [1,7,6,0,0,4,0,10,11,12,9,0,3,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step27859 : Forces 15 137 13 [1,7,6,0,0,4,0,10,11,0,9,12,3,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step16030 : Forces 15 137 12 [1,7,6,0,0,4,0,10,11,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step27854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27855⟩, step27856⟩, True.intro⟩, step27857⟩, True.intro⟩, True.intro⟩, step27858⟩, True.intro⟩, step27859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16031 : Forces 15 137 12 [1,7,6,0,0,4,0,10,0,11,9,0,3,2] [] Required := by
  refine priced 28 [(1,p 0xe9cc58e628c96941528e62278c41862083102),(1,p 0xe9cc58e628b96941524e62268c41842082102),(1,p 0xe9cc58e628b96941324e62268a41842082102)] ?_
  decide +kernel

theorem step16032 : Forces 15 137 12 [1,7,6,0,0,4,0,10,0,0,9,11,3,2] [] Required := by
  refine collision 0 3 11 13 14 ?_
  decide +kernel

theorem step7118 : Forces 15 137 11 [1,7,6,0,0,4,0,10,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step16026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16027⟩, step16028⟩, True.intro⟩, step16029⟩, True.intro⟩, step16030⟩, step16031⟩, True.intro⟩, step16032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16033 : Forces 15 137 12 [1,7,6,0,0,4,0,0,10,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925d524e62278c41852082902),(2,p 0x1d398b2e5a9255320e61e68841842082102),(2,p 0x398c2a52924d11ce61a2108)] ?_
  decide +kernel

theorem step16034 : Forces 15 137 12 [1,7,6,11,0,4,0,0,10,0,9,0,3,2] [] Required := by
  refine priced 10000 [(435,p 0xe9cc59d35492ea9473111ca40c51862883142),(869,p 0x1d398b2e5a9255320e61e3148)] ?_
  decide +kernel

theorem step16035 : Forces 15 137 12 [1,7,6,0,11,4,0,0,10,0,9,0,3,2] [] Required := by
  refine priced 9998 [(563,p 0xe9cc59d39492ea92730939478e41862083102),(141,p 0xe9cc59d39492e992730839478c41862083102),(282,p 0x398c14a5133c73982108),(704,p 0x18c60a52889e39cc)] ?_
  decide +kernel

theorem step16036 : Forces 15 137 12 [1,7,6,0,0,4,11,0,10,0,9,0,3,2] [] Required := by
  refine priced 9999 [(452,p 0xe9cc59d39492e5a0e29062678e41862083102),(169,p 0xe9cc5992d492a4a0e25062268841842082102),(509,p 0xe9cc5972d49264a0e21061e58841842082102),(56,p 0x3a73165ca52499083884187922106)] ?_
  decide +kernel

theorem step27860 : Forces 15 137 13 [1,7,6,0,0,4,0,11,10,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e62278c41852082902),(2,p 0xe9cc5972d4914a41320e61e68841842082102),(2,p 0xe630a94a4911ce61a2108)] ?_
  decide +kernel

theorem step27861 : Forces 15 137 13 [1,7,6,12,0,4,0,11,10,0,9,0,3,2] [] Required := by
  refine priced 10002 [(357,p 0x74e62ce98a48b520a9273111ca40c51862883142),(1072,p 0xe9cc5972d4914a41320e61e3148)] ?_
  decide +kernel

theorem step27862 : Forces 15 137 13 [1,7,6,0,12,4,0,11,10,0,9,0,3,2] [] Required := by
  refine priced 9999 [(357,p 0x74e62ce9ca48b520a94730939478c41862083102),(357,p 0x74e62ce98a48b520a94730939478c41862083102),(715,p 0xe63052943c73982108)] ?_
  decide +kernel

theorem step27863 : Forces 15 137 13 [1,7,6,0,0,4,12,11,10,0,9,0,3,2] [] Required := by
  refine priced 10002 [(357,p 0x74e62ce98a48b5205a8e29462678c41862083102),(1072,p 0x1d398b2e5a9229481e58841842082102)] ?_
  decide +kernel

theorem step27864 : Forces 15 137 13 [1,7,6,0,0,4,0,11,10,12,9,0,3,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step27865 : Forces 15 137 13 [1,7,6,0,0,4,0,11,10,0,9,12,3,2] [] Required := by
  refine collision 7 9 10 12 21 ?_
  decide +kernel

theorem step16037 : Forces 15 137 12 [1,7,6,0,0,4,0,11,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step27860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27861⟩, step27862⟩, True.intro⟩, step27863⟩, True.intro⟩, True.intro⟩, step27864⟩, True.intro⟩, step27865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16038 : Forces 15 137 12 [1,7,6,0,0,4,0,0,10,11,9,0,3,2] [] Required := by
  refine priced 9999 [(208,p 0xe9cc58e62873126572ce62678e41862083102),(209,p 0xe9cc58e62873125d728e62678c41862083102),(166,p 0xe9cc58e62873125d524e62278c41862083102),(125,p 0x74e62c631455320e61e68841842082102),(167,p 0x74e62c631455320e61e58841842082102),(125,p 0x3a731655320e61e58841842082102)] ?_
  decide +kernel

theorem step16039 : Forces 15 137 12 [1,7,6,0,0,4,0,0,10,0,9,11,3,2] [] Required := by
  refine collision 0 3 11 13 14 ?_
  decide +kernel

theorem step7119 : Forces 15 137 11 [1,7,6,0,0,4,0,0,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step16033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16034⟩, step16035⟩, True.intro⟩, step16036⟩, step16037⟩, True.intro⟩, step16038⟩, True.intro⟩, step16039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7120 : Forces 15 137 11 [1,7,6,0,0,4,0,0,0,10,9,0,3,2] [] Required := by
  refine priced 9999 [(333,p 0x1d398b1cc51d5d728e62278e41862083102),(111,p 0x1d398b1cc5195d528e62278c41862083102),(334,p 0x1d398b1cc5175d324e62268c41842082102),(111,p 0x1d398b1cc51755324e62268a41842082102),(222,p 0x3a63165534483986922106)] ?_
  decide +kernel

theorem step7121 : Forces 15 137 11 [1,7,6,0,0,4,0,0,0,0,9,10,3,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

theorem step2930 : Forces 15 137 10 [1,7,6,0,0,4,0,0,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step7114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7115⟩, step7116⟩, True.intro⟩, step7117⟩, step7118⟩, step7119⟩, step7120⟩, True.intro⟩, step7121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2931 : Forces 15 137 10 [1,7,6,0,0,4,0,0,0,0,0,9,3,2] [] Required := by
  refine collision 0 3 11 14 14 ?_
  decide +kernel

theorem step1624 : Forces 15 137 9 [1,7,6,0,0,4,0,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step2923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step2924⟩, step2925⟩, True.intro⟩, step2926⟩, step2927⟩, step2928⟩, step2929⟩, step2930⟩, step2931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1063 : Forces 15 137 8 [1,7,6,0,0,4,0,0,0,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step1624
  decide +kernel

theorem step1064 : Forces 15 137 8 [1,0,6,7,0,4,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 10001 [(667,p 0x75d7595d524e622394818a3162882),(333,p 0x3aeaebaa990730f18a4122082),(333,p 0x3abaeaa6890730d14a4122082)] ?_
  decide +kernel

theorem step1065 : Forces 15 137 8 [1,0,6,0,7,4,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(27,p 0x75d75d6572ce61672932483224082),(245,p 0x75d75d5d524e612728f1c831a3082),(69,p 0x75d7595d524e612728f18831a3082),(381,p 0x75d7595d524e610728f1883162882),(68,p 0x75d7575d324e610728d1883162882),(205,p 0xeaeaaa9a239cc10840e1882),(327,p 0x75755344f1ce60e1882),(190,p 0x16b59321080e1882)] ?_
  decide +kernel

theorem step1066 : Forces 15 137 8 [1,0,6,0,0,4,7,0,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(188,p 0x75d75d64b41c5a0c55120831e3882),(62,p 0x75d75d5cb41c520c4cf1c831a3082),(125,p 0x75d75954a41c4a0c44f1883162882),(31,p 0x75d5d754941c420c3cd1483122082),(94,p 0x75d5d754941c420c3cd1083122082),(31,p 0x75d5d74c941c420c3cd1083122082),(407,p 0x75d5d74c941c420c3cb1083122082),(124,p 0x7595d54c941c420c3c910830e1882),(563,p 0x3abaeaa2420e34910830e1882)] ?_
  decide +kernel

theorem step1625 : Forces 15 137 9 [1,0,6,0,0,4,0,7,0,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x75d7592d282a49cc44f1883162882),(2,p 0x75d5d729282641cc3cd1083122082),(2,p 0x1d5d55494a088e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step7122 : Forces 15 137 11 [1,8,6,0,0,4,0,7,0,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3aebac96941524e62278c41852082902),(2,p 0x3aeaeb94941320e61e68841842082102),(2,p 0x3abaaa9294111ce61a2108)] ?_
  decide +kernel

theorem step7123 : Forces 15 137 11 [1,8,6,10,0,4,0,7,0,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1d75d64b4a0a9273111ca40c51852882942),(2,p 0x3aeaeb94941320e61e3148),(2,p 0xeaeaaa4a50447398314a)] ?_
  decide +kernel

theorem step7124 : Forces 15 137 11 [1,8,6,0,10,4,0,7,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step7125 : Forces 15 137 11 [1,8,6,0,0,4,10,7,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step7126 : Forces 15 137 11 [1,8,6,0,0,4,0,7,10,0,0,0,3,2] [] Required := by
  refine priced 10005 [(429,p 0x1d75d394918a41528e62678c41862083102),(571,p 0x1d7572d4914a41324e61e68a41842082102),(143,p 0x3acae52924473986922106),(143,p 0xeaea94a4911ce61a2108)] ?_
  decide +kernel

theorem step7127 : Forces 15 137 11 [1,8,6,0,0,4,0,7,0,10,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x1d74e5a8b96941524e62268c41852082902),(834,p 0x7572d6a2a4a504473986922106)] ?_
  decide +kernel

theorem step7128 : Forces 15 137 11 [1,8,6,0,0,4,0,7,0,0,10,0,3,2] [] Required := by
  refine priced 10000 [(42,p 0x1d398b3ae9694172ce62688e41862083102),(460,p 0x1d398b3ab96941324e62268c41852082902),(544,p 0x1d398b36b96941324e62268a41842082102),(126,p 0x1d398b2eb94941324e62268841842082102),(41,p 0x1d398b2eb94941324e61e58841842082102)] ?_
  decide +kernel

theorem step7129 : Forces 15 137 11 [1,8,6,0,0,4,0,7,0,0,0,10,3,2] [] Required := by
  refine collision 0 3 11 14 15 ?_
  decide +kernel

theorem step2932 : Forces 15 137 10 [1,8,6,0,0,4,0,7,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step7122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7123⟩, step7124⟩, True.intro⟩, step7125⟩, True.intro⟩, step7126⟩, step7127⟩, step7128⟩, step7129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1626 : Forces 15 137 9 [1,8,6,0,0,4,0,7,0,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step2932
  decide +kernel

theorem step1627 : Forces 15 137 9 [1,0,6,8,0,4,0,7,0,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3aebac96941524e622394818a3162882),(2,p 0x1d7575ca4a0990730f18a4122082),(2,p 0x75755525282239cc18a50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step1628 : Forces 15 137 9 [1,0,6,0,8,4,0,7,0,0,0,0,3,2] [] Required := by
  refine priced 10001 [(345,p 0x3aebae98941528e61472911c831a3082),(115,p 0x3aebab96941324e612728d18831a3082),(402,p 0x3aebab94941324e610728d1883122082),(172,p 0x75755325282239cc10840e1882),(58,p 0x1d5d54c94a039ce10840e1882),(172,p 0x325ad625290a1082)] ?_
  decide +kernel

theorem step1629 : Forces 15 137 9 [1,0,6,0,0,4,8,7,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(737,p 0x3aebab96940a49c4a4c44d1883162882),(210,p 0x3aeb2b96940949c4a4c44d1483122082),(106,p 0x1d75754a4a04a4e34b1083122082),(210,p 0xeaeaaa4a5034910830e1882),(105,p 0x3abaaa92940d10840e1882),(106,p 0x3abaa992940d10840e1882)] ?_
  decide +kernel

theorem step1630 : Forces 15 137 9 [1,0,6,0,0,4,0,7,8,0,0,0,3,2] [] Required := by
  refine priced 10006 [(426,p 0x3aeba729231482a51cc4cf18831a3082),(141,p 0x3aeae5a9229482649cc44d1883122082),(497,p 0x3aeae5a9229482641cc3cd1083122082),(142,p 0x1d5d529492241cc34910830e1882),(71,p 0x75754a52488e730d10840e1882)] ?_
  decide +kernel

theorem step1631 : Forces 15 137 9 [1,0,6,0,0,4,0,7,0,8,0,0,3,2] [] Required := by
  refine priced 9999 [(49,p 0x3ae9cb51d31282a51cc4d118831a3082),(414,p 0x3ae9cb51b2d282a51cc44f18831a3082),(415,p 0x3ae9cb51729282a49cc44d1883122082),(24,p 0x3ac96b51529282241cc34b1083122082),(147,p 0x3ac96b51529282241cc34910830e1882),(97,p 0xe96b59525282241cc34910830e1882),(98,p 0x318c0a1082)] ?_
  decide +kernel

theorem step1632 : Forces 15 137 9 [1,0,6,0,0,4,0,7,0,0,8,0,3,2] [] Required := by
  refine priced 33 [(1,p 0x3a73167592d282a49cc4cf1883162882),(1,p 0x3a73167572d282649cc44d1883122082),(1,p 0x3a73166d72d282649cc44d1883122082),(1,p 0x3a73165d729282641cc3cd1083122082)] ?_
  decide +kernel

theorem step1633 : Forces 15 137 9 [1,0,6,0,0,4,0,7,0,0,0,8,3,2] [] Required := by
  refine priced 10001 [(116,p 0x1d75d2d282a51cc44f1c831a3082),(698,p 0x1d75729282649cc3cd1883122082),(233,p 0x1d65529282641cc3cd1883122082),(116,p 0x1755525282239cc34910830e1882),(581,p 0x5d55494a088e730d10840e1882),(116,p 0x5d55494a078e730d10840e1882)] ?_
  decide +kernel

theorem step1067 : Forces 15 137 8 [1,0,6,0,0,4,0,7,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step1625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step1626⟩, True.intro⟩, step1627⟩, step1628⟩, True.intro⟩, step1629⟩, True.intro⟩, step1630⟩, step1631⟩, step1632⟩, step1633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1068 : Forces 15 137 8 [1,0,6,0,0,4,0,0,7,0,0,0,3,2] [] Required := by
  refine priced 9999 [(108,p 0x75d74e524eaa51cc4cf1c831a3082),(215,p 0x75d74e524baa51cc4cf1c831a3082),(107,p 0x75d74e524baa51cc4cf18831a3082),(645,p 0x75d5cb524aa641cc3cd1083122082),(215,p 0x1d5d529492688e730d10840e1882)] ?_
  decide +kernel

theorem step1069 : Forces 15 137 8 [1,0,6,0,0,4,0,0,0,7,0,0,3,2] [] Required := by
  refine priced 10003 [(174,p 0x75d396a3abae51cc44f18831a3082),(261,p 0x75d396a32baa51cc44f18831a3082),(261,p 0x75d396a2ebaa49cc44d1883162882),(347,p 0x7592d6a2a9a241cc34910830e1882),(261,p 0x7572d6a2a9a239cc34910830e1882),(261,p 0x7572d6a2a89e39cc34910830e1882)] ?_
  decide +kernel

theorem step1070 : Forces 15 137 8 [1,0,6,0,0,4,0,0,0,0,7,0,3,2] [] Required := by
  refine priced 10003 [(254,p 0x74e62cebabaa51cc4cf1c831a3082),(67,p 0x74e62ceb2baa49cc44f1883162882),(85,p 0x74e62ceaeba649cc44d1883162882),(68,p 0x74e62ceaeba649cc44d1483122082),(355,p 0x74e62cdaeba649cc44d1483122082),(68,p 0x74e62cdaeaa649cc3cd1483122082),(220,p 0x74e62cbae9a641cc3cd1083122082),(34,p 0x74e62cbae9a241cc3cb10830e1882),(287,p 0xa1082)] ?_
  decide +kernel

theorem step1071 : Forces 15 137 8 [1,0,6,0,0,4,0,0,0,0,0,7,3,2] [] Required := by
  refine priced 10001 [(116,p 0x3aebabaa51cc44f1c831a3082),(698,p 0x3aeaeaa649cc3cd1883122082),(233,p 0x3acaaaa641cc3cd1883122082),(116,p 0x2eaaa9a239cc34910830e1882),(581,p 0xbaaaa688e730d10840e1882),(116,p 0xbaaaa678e730d10840e1882)] ?_
  decide +kernel

theorem step552 : Forces 15 137 7 [1,0,6,0,0,4,0,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step1062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step1063⟩, True.intro⟩, step1064⟩, step1065⟩, True.intro⟩, step1066⟩, step1067⟩, step1068⟩, step1069⟩, step1070⟩, step1071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step553 : Forces 15 137 7 [1,0,0,6,0,4,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 10001 [(51,p 0xebaebabaa51cc44829079a3082),(282,p 0xebaebabaa51cc44829069a3082),(51,p 0xebaeb2aaa51cc44829069a3082),(90,p 0xebaeaeaaa51cc4472906922082),(57,p 0xebaeaeaaa49cc3c72906922082),(531,p 0xebabaeaa641cc3c62904922082),(163,p 0xeb6baaaa241cc3462904922082),(57,p 0x731855321080a1082),(499,p 0xa1082)] ?_
  decide +kernel

theorem step554 : Forces 15 137 7 [1,0,0,0,6,4,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(254,p 0xebaeb6baa51cc28e52279a3082),(170,p 0xebaeb6baa49cc24e51e69a3082),(169,p 0xebaeb2baa49cc20e51e6962882),(170,p 0xebaeb2ba649cc20e51e6962882),(127,p 0xeb2baa9a241cc1ce51638e1882),(42,p 0x75755344739c38e1882),(424,p 0x75755344739c38a1082),(42,p 0x325ad64c842038a1082),(297,p 0x5ad64c842038a1082),(42,p 0x21080a1082)] ?_
  decide +kernel

theorem step555 : Forces 15 137 7 [1,0,0,0,0,4,6,0,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(291,p 0xebaebab94838a41899e79a3082),(53,p 0xebaeaea94838a41889e6922082),(212,p 0xebaeaea94838941889e6922082),(53,p 0xebaeaea94838941889a5922082),(53,p 0xebacaea92838941879a4922082),(331,p 0xebabaea92838841879a4922082),(53,p 0xebabae992838841879a4922082),(133,p 0xeb2baa990838841879248e1882),(13,p 0xeaebaa990838841869248e1882),(119,p 0xeaebaa890838841869248e1882),(14,p 0x75755544841c69238e1882)] ?_
  decide +kernel

end Pure15L137
