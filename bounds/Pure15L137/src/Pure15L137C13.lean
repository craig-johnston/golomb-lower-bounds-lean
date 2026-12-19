import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3436 : Forces 15 137 11 [1,3,0,0,0,5,0,7,0,0,9,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3a73167592d282a49cc44f34518828c2),(2,p 0x3a73165d729282641cc3cd24418820c2),(2,p 0x731855525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step8075 : Forces 15 137 12 [1,3,10,0,0,5,0,7,0,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3ac96941524e62278c41852082902),(2,p 0x1d398b2eb94941320e61e68841842082102),(2,p 0x398c2aa9294111ce61a2108)] ?_
  decide +kernel

theorem step8076 : Forces 15 137 12 [1,3,10,11,0,5,0,7,0,0,9,0,6,2] [] Required := by
  refine priced 10000 [(370,p 0xe9cc59d5cb4a0a9273111ca40c51862883142),(371,p 0x3a73165d729282641cc3462902946),(1111,p 0x1d318b2ea94941120e61a2948)] ?_
  decide +kernel

theorem step8077 : Forces 15 137 12 [1,3,10,0,11,5,0,7,0,0,9,0,6,2] [] Required := by
  refine priced 9998 [(769,p 0xe9cc59d5cb4a0992730839478c41862083102),(3077,p 0x63185494a439ce)] ?_
  decide +kernel

theorem step8078 : Forces 15 137 12 [1,3,10,0,0,5,11,7,0,0,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x18c6152529162108)] ?_
  decide +kernel

theorem step17095 : Forces 15 137 13 [1,3,10,0,0,5,0,7,11,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e62278c41852082902),(2,p 0xe9cc5972d4914a41320e61e68841842082102),(2,p 0xe630a94a4911ce61a2108)] ?_
  decide +kernel

theorem step17096 : Forces 15 137 13 [1,3,10,12,0,5,0,7,11,0,9,0,6,2] [] Required := by
  refine priced 10000 [(153,p 0x74e62ce98a48b520a9473111ca40c51862883142),(76,p 0x74e62ce96a48b520a9473111ca40c51862883142),(153,p 0x74e62ce96a48b520992730f18a40c51862883142),(1068,p 0xe9cc5972d4914a41320e61e3148),(611,p 0x5294)] ?_
  decide +kernel

theorem step17097 : Forces 15 137 13 [1,3,10,0,12,5,0,7,11,0,9,0,6,2] [] Required := by
  refine priced 9998 [(263,p 0x74e62ce98a48b520a92730939478c41862083102),(526,p 0x74e62ce98a48b520a92730939468c41862083102),(264,p 0x74c62c52944473982108),(1052,p 0x18c60a52839ce)] ?_
  decide +kernel

theorem step17098 : Forces 15 137 13 [1,3,10,0,0,5,12,7,11,0,9,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x1d398b2e5a9229481e68841842082102)] ?_
  decide +kernel

theorem step17099 : Forces 15 137 13 [1,3,10,0,0,5,0,7,11,12,9,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x74e62c7314398918c41728e62678c41862083102),(1,p 0x1d398b18c51324e61e68a41842082102)] ?_
  decide +kernel

theorem step17100 : Forces 15 137 13 [1,3,10,0,0,5,0,7,11,0,9,12,6,2] [] Required := by
  refine collision 7 9 11 13 18 ?_
  decide +kernel

theorem step8079 : Forces 15 137 12 [1,3,10,0,0,5,0,7,11,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step17095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17096⟩, step17097⟩, True.intro⟩, step17098⟩, True.intro⟩, True.intro⟩, step17099⟩, True.intro⟩, step17100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17101 : Forces 15 137 13 [1,3,10,0,0,5,0,7,0,11,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc58e628c96941524e62278c41852082902),(2,p 0x74e62cb94941320e61e68841842082102),(2,p 0xe630a9294111ce61a2108)] ?_
  decide +kernel

theorem step17102 : Forces 15 137 13 [1,3,10,12,0,5,0,7,0,11,9,0,6,2] [] Required := by
  refine priced 10004 [(556,p 0x74e62c731464b4a0a9473111ca40c51862883142),(277,p 0xe9cc58c628b94941120e61a3148),(834,p 0x398c2a4a50447398314a)] ?_
  decide +kernel

theorem step17103 : Forces 15 137 13 [1,3,10,0,12,5,0,7,0,11,9,0,6,2] [] Required := by
  refine priced 9999 [(952,p 0x74e62c73145cb4a0a92730839468c41852082902),(477,p 0x398c2a4a504473982108)] ?_
  decide +kernel

theorem step17104 : Forces 15 137 13 [1,3,10,0,0,5,12,7,0,11,9,0,6,2] [] Required := by
  refine priced 10000 [(408,p 0x74e62c731464b4a05a4e29262278c41862083102),(204,p 0x74e62c73145cb4a0524e29262278c41862083102),(1021,p 0x3a63165494a06922106)] ?_
  decide +kernel

theorem step17105 : Forces 15 137 13 [1,3,10,0,0,5,0,7,12,11,9,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x74e62c7314398918c41728e62678c41862083102),(1,p 0x1d398b18c51324e61e68a41842082102)] ?_
  decide +kernel

theorem step17106 : Forces 15 137 13 [1,3,10,0,0,5,0,7,0,11,9,12,6,2] [] Required := by
  refine collision 9 11 11 14 20 ?_
  decide +kernel

theorem step8080 : Forces 15 137 12 [1,3,10,0,0,5,0,7,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step17101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17102⟩, step17103⟩, True.intro⟩, step17104⟩, True.intro⟩, step17105⟩, True.intro⟩, True.intro⟩, step17106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8081 : Forces 15 137 12 [1,3,10,0,0,5,0,7,0,0,9,11,6,2] [] Required := by
  refine priced 10004 [(423,p 0x3ab96941324e62268c41862083102),(211,p 0x32b94941120e61e68841842082102),(281,p 0x32b94941120e61a58841842082102),(212,p 0x32a92941120e61a58841842082102),(1197,p 0x2e99294111ce61a2108)] ?_
  decide +kernel

theorem step3437 : Forces 15 137 11 [1,3,10,0,0,5,0,7,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step8075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step8076⟩, step8077⟩, True.intro⟩, step8078⟩, True.intro⟩, step8079⟩, step8080⟩, True.intro⟩, step8081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3438 : Forces 15 137 11 [1,3,0,10,0,5,0,7,0,0,9,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b3ac96941524e622394834518828c2),(1,p 0x1d398b2eb94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step3439 : Forces 15 137 11 [1,3,0,0,10,5,0,7,0,0,9,0,6,2] [] Required := by
  refine priced 10003 [(90,p 0x1d398b3ae98941728e612729134618830c2),(135,p 0x1d398b3ae98941528e612728f34618830c2),(406,p 0x1d398b3ac96941524e612728f34618830c2),(225,p 0x1d398b32b94941320e610728d24418820c2),(360,p 0xe98c5974c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step3440 : Forces 15 137 11 [1,3,0,0,0,5,10,7,0,0,9,0,6,2] [] Required := by
  refine priced 10001 [(571,p 0x1d398b3ab96940a49c524c44f34518828c2),(286,p 0x1d398b32b94940949c4a4c44d24418820c2),(286,p 0xe9cc5975ca4a04a4e3cd24418820c2),(286,p 0x74c62cba64a503491c318818c2)] ?_
  decide +kernel

theorem step8082 : Forces 15 137 12 [1,3,0,0,0,5,0,7,10,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a49cc44f34518828c2),(2,p 0x1d398b2e5a9229482641cc3cd24418820c2),(2,p 0x1cc61529492239cc3491c318818c2)] ?_
  decide +kernel

theorem step17107 : Forces 15 137 13 [1,3,11,0,0,5,0,7,10,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e62278c41852082902),(2,p 0xe9cc5972d4914a41320e61e68841842082102),(2,p 0xe630a94a4911ce61a2108)] ?_
  decide +kernel

theorem step17108 : Forces 15 137 13 [1,3,11,12,0,5,0,7,10,0,9,0,6,2] [] Required := by
  refine priced 10000 [(153,p 0x74e62ce98a48b520a9473111ca40c51862883142),(76,p 0x74e62ce96a48b520a9473111ca40c51862883142),(153,p 0x74e62ce96a48b520992730f18a40c51862883142),(1068,p 0xe9cc5972d4914a41320e61e3148),(611,p 0x5294)] ?_
  decide +kernel

theorem step17109 : Forces 15 137 13 [1,3,11,0,12,5,0,7,10,0,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step17110 : Forces 15 137 13 [1,3,11,0,0,5,12,7,10,0,9,0,6,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step17111 : Forces 15 137 13 [1,3,11,0,0,5,0,7,10,12,9,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x74e62c7314398918c41728e62678c41862083102),(1,p 0x1d398b18c51324e61e68a41842082102)] ?_
  decide +kernel

theorem step17112 : Forces 15 137 13 [1,3,11,0,0,5,0,7,10,0,9,12,6,2] [] Required := by
  refine priced 9999 [(345,p 0x192d4916a41320e61e68841842082102),(689,p 0x172d4914a41320e61e68841842082102),(345,p 0x172d4914a41320e61a68841842082102),(690,p 0xa94a4911ce61a2108),(1034,p 0x294a1a2108)] ?_
  decide +kernel

theorem step8083 : Forces 15 137 12 [1,3,11,0,0,5,0,7,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step17107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17108⟩, step17109⟩, True.intro⟩, step17110⟩, True.intro⟩, True.intro⟩, step17111⟩, True.intro⟩, step17112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8084 : Forces 15 137 12 [1,3,0,11,0,5,0,7,10,0,9,0,6,2] [] Required := by
  refine priced 10002 [(128,p 0xe9cc59d394918a4172ce626414834618830c2),(128,p 0xe9cc59d394918a41528e622394834618830c2),(129,p 0xe9cc59d314916a41524e622394834618830c2),(897,p 0xe9cc5972d4914a41320e61e314824418820c2)] ?_
  decide +kernel

theorem step17113 : Forces 15 137 13 [1,3,0,0,11,5,0,7,10,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step17114 : Forces 15 137 13 [1,3,12,0,11,5,0,7,10,0,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step17115 : Forces 15 137 13 [1,3,0,12,11,5,0,7,10,0,9,0,6,2] [] Required := by
  refine priced 9998 [(278,p 0x74e62ce9ca48e520a92730939441c834618830c2),(555,p 0x74e62ce96a48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step17116 : Forces 15 137 13 [1,3,0,0,11,5,12,7,10,0,9,0,6,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step17117 : Forces 15 137 13 [1,3,0,0,11,5,0,7,10,12,9,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0x3a7316398a1cc49528e612728f34618830c2),(370,p 0xe63088e73091c318818c2)] ?_
  decide +kernel

theorem step17118 : Forces 15 137 13 [1,3,0,0,11,5,0,7,10,0,9,12,6,2] [] Required := by
  refine priced 9999 [(392,p 0x1d394918a41524e612728f34618830c2),(392,p 0x192d4914a41324e610728d24418820c2),(392,p 0x172d4914a41320e60e728d24418820c2),(197,p 0x294a0e73891c318818c2)] ?_
  decide +kernel

theorem step8085 : Forces 15 137 12 [1,3,0,0,11,5,0,7,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step17113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17114⟩, step17115⟩, True.intro⟩, True.intro⟩, step17116⟩, True.intro⟩, True.intro⟩, step17117⟩, True.intro⟩, step17118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8086 : Forces 15 137 12 [1,3,0,0,0,5,11,7,10,0,9,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x3a73165cb52452903cd24418820c2)] ?_
  decide +kernel

theorem step8087 : Forces 15 137 12 [1,3,0,0,0,5,0,7,10,11,9,0,6,2] [] Required := by
  refine priced 10001 [(120,p 0xe9cc58e628731239882e59cc5513c618830c2),(299,p 0xe9cc58e628731239882e51cc4cf34618830c2),(120,p 0x74e62c731431892e51cc4cf34618830c2),(419,p 0x1d398b2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step8088 : Forces 15 137 12 [1,3,0,0,0,5,0,7,10,0,9,11,6,2] [] Required := by
  refine collision 7 9 11 13 17 ?_
  decide +kernel

theorem step3441 : Forces 15 137 11 [1,3,0,0,0,5,0,7,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step8082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8083⟩, step8084⟩, step8085⟩, True.intro⟩, step8086⟩, True.intro⟩, True.intro⟩, step8087⟩, True.intro⟩, step8088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3442 : Forces 15 137 11 [1,3,0,0,0,5,0,7,0,10,9,0,6,2] [] Required := by
  refine priced 10005 [(455,p 0x1d398b1cc5192d282a51cc44f34618830c2),(151,p 0x1d398b1cc5172d282a49cc44d2c418820c2),(303,p 0x1d398b1cc5172d282649cc44d2c418820c2),(152,p 0x1d398b1cc5172d282649cc44d24418820c2)] ?_
  decide +kernel

theorem step3443 : Forces 15 137 11 [1,3,0,0,0,5,0,7,0,0,9,10,6,2] [] Required := by
  refine priced 6 [(1,p 0x65729282641cc3cd24418820c2)] ?_
  decide +kernel

theorem step1831 : Forces 15 137 10 [1,3,0,0,0,5,0,7,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step3436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3437⟩, step3438⟩, step3439⟩, True.intro⟩, step3440⟩, True.intro⟩, step3441⟩, step3442⟩, True.intro⟩, step3443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3444 : Forces 15 137 11 [1,3,0,0,0,5,0,7,0,0,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x1d7592d282a49cc44f34518828c2),(2,p 0x1d5d729282641cc3cd24418820c2),(2,p 0x1755525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step3445 : Forces 15 137 11 [1,3,10,0,0,5,0,7,0,0,0,9,6,2] [] Required := by
  refine priced 10003 [(385,p 0xebac96941324e62268c41862083102),(384,p 0xeb2a94941120e61e68841842082102),(385,p 0xeb2a94941120e61a58841842082102),(1154,p 0xbaaa9294111ce61a2108)] ?_
  decide +kernel

theorem step3446 : Forces 15 137 11 [1,3,0,10,0,5,0,7,0,0,0,9,6,2] [] Required := by
  refine priced 9996 [(185,p 0xebae98941528e626414834618830c2),(185,p 0xebac96941528e626414834618830c2),(741,p 0xeb2a94941320e61e314824418820c2),(185,p 0xeaea94941120e61a314824418820c2),(556,p 0x2a4a52)] ?_
  decide +kernel

theorem step3447 : Forces 15 137 11 [1,3,0,0,10,5,0,7,0,0,0,9,6,2] [] Required := by
  refine collision 4 6 11 13 15 ?_
  decide +kernel

theorem step3448 : Forces 15 137 11 [1,3,0,0,0,5,10,7,0,0,0,9,6,2] [] Required := by
  refine collision 6 8 11 14 17 ?_
  decide +kernel

theorem step3449 : Forces 15 137 11 [1,3,0,0,0,5,0,7,10,0,0,9,6,2] [] Required := by
  refine collision 7 9 11 14 17 ?_
  decide +kernel

theorem step8089 : Forces 15 137 12 [1,3,0,0,0,5,0,7,0,10,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a49cc44f34518828c2),(2,p 0xe96b51729282641cc3cd24418820c2),(2,p 0x16b59525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step8090 : Forces 15 137 12 [1,3,11,0,0,5,0,7,0,10,0,9,6,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step8091 : Forces 15 137 12 [1,3,0,11,0,5,0,7,0,10,0,9,6,2] [] Required := by
  refine priced 9996 [(370,p 0x74e5a8e98941528e626414834618830c2),(556,p 0x74c5a8a94941320e61e314824418820c2),(185,p 0x74b5a8a94941320e61e314824418820c2),(185,p 0x64b5a8a94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step17119 : Forces 15 137 13 [1,3,0,0,11,5,0,7,0,10,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e610728f34518828c2),(2,p 0x74b5a8b94941320e60e728d24418820c2),(2,p 0x5ad65494a088e73091c318818c2)] ?_
  decide +kernel

theorem step17120 : Forces 15 137 13 [1,3,12,0,11,5,0,7,0,10,0,9,6,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step17121 : Forces 15 137 13 [1,3,0,12,11,5,0,7,0,10,0,9,6,2] [] Required := by
  refine priced 12 [(1,p 0x3a72d46cb4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step17122 : Forces 15 137 13 [1,3,0,0,11,5,12,7,0,10,0,9,6,2] [] Required := by
  refine collision 5 7 11 14 17 ?_
  decide +kernel

theorem step17123 : Forces 15 137 13 [1,3,0,0,11,5,0,7,12,10,0,9,6,2] [] Required := by
  refine priced 10003 [(741,p 0x3a72d4396916b41528e612728f34618830c2),(370,p 0xb5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step17124 : Forces 15 137 13 [1,3,0,0,11,5,0,7,0,10,12,9,6,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e610728f34518828c2),(2,p 0xb94941320e60e728d24418820c2),(2,p 0x5494a088e73091c318818c2)] ?_
  decide +kernel

theorem step8092 : Forces 15 137 12 [1,3,0,0,11,5,0,7,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step17119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17120⟩, step17121⟩, True.intro⟩, True.intro⟩, step17122⟩, True.intro⟩, step17123⟩, True.intro⟩, step17124⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8093 : Forces 15 137 12 [1,3,0,0,0,5,11,7,0,10,0,9,6,2] [] Required := by
  refine priced 6 [(1,p 0x74c5a8a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

theorem step17125 : Forces 15 137 13 [1,3,0,0,0,5,0,7,11,10,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d682a49cc44f34518828c2),(2,p 0x3a5ad42d692641cc3cd24418820c2),(2,p 0x2d6b2239cc3491c318818c2)] ?_
  decide +kernel

theorem step17126 : Forces 15 137 13 [1,3,12,0,0,5,0,7,11,10,0,9,6,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step17127 : Forces 15 137 13 [1,3,0,12,0,5,0,7,11,10,0,9,6,2] [] Required := by
  refine priced 9997 [(444,p 0x3a72d4396918b41528e626414834618830c2),(223,p 0x1d316a16b49324e61e314824418820c2),(444,p 0xd96b51320e61a314824418820c2),(111,p 0xd96b51120e61a314824418820c2)] ?_
  decide +kernel

theorem step17128 : Forces 15 137 13 [1,3,0,0,12,5,0,7,11,10,0,9,6,2] [] Required := by
  refine collision 4 6 11 14 17 ?_
  decide +kernel

theorem step17129 : Forces 15 137 13 [1,3,0,0,0,5,12,7,11,10,0,9,6,2] [] Required := by
  refine collision 5 7 11 14 17 ?_
  decide +kernel

theorem step17130 : Forces 15 137 13 [1,3,0,0,0,5,0,7,11,10,12,9,6,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step8094 : Forces 15 137 12 [1,3,0,0,0,5,0,7,11,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step17125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17126⟩, step17127⟩, step17128⟩, True.intro⟩, step17129⟩, True.intro⟩, True.intro⟩, True.intro⟩, step17130⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8095 : Forces 15 137 12 [1,3,0,0,0,5,0,7,0,10,11,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a49cc44f34518828c2),(2,p 0x1729282641cc3cd24418820c2),(2,p 0x1525282239cc3491c318818c2)] ?_
  decide +kernel

theorem step3450 : Forces 15 137 11 [1,3,0,0,0,5,0,7,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step8089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8090⟩, step8091⟩, step8092⟩, True.intro⟩, step8093⟩, True.intro⟩, step8094⟩, True.intro⟩, step8095⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3451 : Forces 15 137 11 [1,3,0,0,0,5,0,7,0,0,10,9,6,2] [] Required := by
  refine priced 6 [(1,p 0x65729282641cc3cd24418820c2)] ?_
  decide +kernel

theorem step1832 : Forces 15 137 10 [1,3,0,0,0,5,0,7,0,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step3444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3445⟩, step3446⟩, step3447⟩, True.intro⟩, step3448⟩, True.intro⟩, step3449⟩, step3450⟩, step3451⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step696 : Forces 15 137 8 [1,3,0,0,0,5,0,0,7,0,0,0,6,2] [] Required := by
  refine priced 9997 [(444,p 0x75d74e524baa51cc4cf34618830c2),(223,p 0x75d5cb524aa649cc3cd24418820c2),(444,p 0x75d5cb524aa641cc3cd24418820c2),(222,p 0x75754a52499e39cc3491c318818c2)] ?_
  decide +kernel

theorem step1833 : Forces 15 137 10 [1,3,0,0,0,5,0,0,0,7,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x75d396a32baa49cc44f34518828c2),(2,p 0x75d2d6a2eaa641cc3cd24418820c2),(2,p 0x1d2d6b2a9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step1834 : Forces 15 137 10 [1,3,9,0,0,5,0,0,0,7,0,0,6,2] [] Required := by
  refine priced 10005 [(83,p 0x3ae9cb51b5d528e62278c41862083102),(496,p 0x3ae9cb5195d528e62278c41862083102),(165,p 0x3ae98b51755320e61e58841842082102),(165,p 0x3ae98b51755120e61e58841842082102),(83,p 0x3ac96b5154d120e61a48841842082102),(496,p 0x3ab96b5154d11ce61a2108)] ?_
  decide +kernel

theorem step3452 : Forces 15 137 11 [1,3,0,9,0,5,0,0,0,7,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195d524e622394834518828c2),(2,p 0x3ae96b51755320e61e314824418820c2),(2,p 0x3a5ad6553447398314a1c318818c2)] ?_
  decide +kernel

theorem step3453 : Forces 15 137 11 [1,3,10,9,0,5,0,0,0,7,0,0,6,2] [] Required := by
  refine priced 9998 [(192,p 0x1d74e5a8eaea9473111ca40c51862883142),(193,p 0x1d74e5a8caea9473111ca40c51852882942),(384,p 0x1d74e5a8baea92731118a40c51852882942),(385,p 0xeae5ad4553447398314a),(384,p 0xeae5ad4551447398314a)] ?_
  decide +kernel

theorem step3454 : Forces 15 137 11 [1,3,0,9,10,5,0,0,0,7,0,0,6,2] [] Required := by
  refine priced 80 [(2,p 0x1d74e5a8eaea94730939441c834618830c2),(2,p 0x1d74e5a8eaea94730839439c834618830c2),(1,p 0x1d74e5a8caea92730839439c834518828c2),(1,p 0x1d74e5a8baaa92730839439c834518828c2),(4,p 0x7572d6a2a8a239cc1c318818c2),(1,p 0xc6304210)] ?_
  decide +kernel

theorem step3455 : Forces 15 137 11 [1,3,0,9,0,5,10,0,0,7,0,0,6,2] [] Required := by
  refine priced 10003 [(556,p 0x1d74e5a8cae520e290622394834618830c2),(277,p 0x1d74c5a8baa520e25061e314824418820c2),(278,p 0x1d74c5a8baa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step3456 : Forces 15 137 11 [1,3,0,9,0,5,0,10,0,7,0,0,6,2] [] Required := by
  refine priced 10003 [(556,p 0x1d74e5a8c96941528e622394834618830c2),(555,p 0x1d74c5a8b94941324e61e314824418820c2)] ?_
  decide +kernel

theorem step3457 : Forces 15 137 11 [1,3,0,9,0,5,0,0,10,7,0,0,6,2] [] Required := by
  refine priced 10002 [(614,p 0x1d74e5a872d25d528e622394834618830c2),(175,p 0x1d74c5a85ad255524e61e314824418820c2),(176,p 0xeb25ad455320e61e314824418820c2),(88,p 0xeb25ad455120e61a294824418820c2),(351,p 0x318c2239ce)] ?_
  decide +kernel

theorem step3458 : Forces 15 137 11 [1,3,0,9,0,5,0,0,0,7,10,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x1d398b1cc5195d524e622394834518828c2),(1,p 0xe9cc59755320e61e314824418820c2)] ?_
  decide +kernel

theorem step8096 : Forces 15 137 12 [1,3,0,9,0,5,0,0,0,7,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195d524e622394834518828c2),(2,p 0xe96b51755320e61e314824418820c2),(2,p 0x5ad6553447398314a1c318818c2)] ?_
  decide +kernel

theorem step8097 : Forces 15 137 12 [1,3,11,9,0,5,0,0,0,7,0,10,6,2] [] Required := by
  refine priced 9999 [(625,p 0x74e5a8caea9473111ca40c51862883142),(208,p 0x1d396a2eaa641cc3c62902946),(313,p 0x2e5ad4555447398294a),(312,p 0x2e5ad4551447398294a)] ?_
  decide +kernel

theorem step8098 : Forces 15 137 12 [1,3,0,9,11,5,0,0,0,7,0,10,6,2] [] Required := by
  refine collision 4 6 11 13 16 ?_
  decide +kernel

theorem step8099 : Forces 15 137 12 [1,3,0,9,0,5,11,0,0,7,0,10,6,2] [] Required := by
  refine collision 5 7 11 13 16 ?_
  decide +kernel

theorem step17131 : Forces 15 137 13 [1,3,0,9,0,5,0,11,0,7,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8c96941524e622394834518828c2),(2,p 0x74b5a8b94941320e61e314824418820c2),(2,p 0x2d6b2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step17132 : Forces 15 137 13 [1,3,12,9,0,5,0,11,0,7,0,10,6,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step17133 : Forces 15 137 13 [1,3,0,9,12,5,0,11,0,7,0,10,6,2] [] Required := by
  refine priced 12 [(1,p 0x3a72d46cb4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step28580 : Forces 15 137 14 [1,3,0,9,0,5,12,11,0,7,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step28581 : Forces 15 137 14 [1,3,13,9,0,5,12,11,0,7,0,10,6,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step28582 : Forces 15 137 14 [1,3,0,9,13,5,12,11,0,7,0,10,6,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step35179 : Forces 15 137 15 [1,3,0,9,0,5,12,11,13,7,0,10,6,2] [14] Required := by
  refine priced 58 [(4,p 0x74e5a862d22d6822394834518828c2),(2,p 0x3a5ad42d691e314824418820c2),(2,p 0xb5ac314a1c318818c2)] ?_
  decide +kernel

theorem step35180 : Forces 15 137 15 [1,3,14,9,0,5,12,11,13,7,0,10,6,2] [] Required := by
  refine collision 0 3 11 14 18 ?_
  decide +kernel

theorem step35181 : Forces 15 137 15 [1,3,0,9,14,5,12,11,13,7,0,10,6,2] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step35182 : Forces 15 137 15 [1,3,0,9,0,5,12,11,13,7,14,10,6,2] [] Required := by
  refine collision 7 9 10 12 24 ?_
  decide +kernel

theorem step28583 : Forces 15 137 14 [1,3,0,9,0,5,12,11,13,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step35179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35180⟩, True.intro⟩, step35181⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35182⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28584 : Forces 15 137 14 [1,3,0,9,0,5,12,11,0,7,13,10,6,2] [] Required := by
  refine collision 6 8 10 12 23 ?_
  decide +kernel

theorem step17134 : Forces 15 137 13 [1,3,0,9,0,5,12,11,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step28580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28581⟩, True.intro⟩, step28582⟩, True.intro⟩, True.intro⟩, True.intro⟩, step28583⟩, True.intro⟩, step28584⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17135 : Forces 15 137 13 [1,3,0,9,0,5,0,11,12,7,0,10,6,2] [] Required := by
  refine priced 42 [(3,p 0x3a72d4396916b41528e622394834618830c2),(1,p 0xc96b51120e61a294824418820c2)] ?_
  decide +kernel

theorem step17136 : Forces 15 137 13 [1,3,0,9,0,5,0,11,0,7,12,10,6,2] [] Required := by
  refine priced 58 [(4,p 0xc96941524e622394834518828c2),(2,p 0xb94941320e61e314824418820c2),(2,p 0x2a4a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step8100 : Forces 15 137 12 [1,3,0,9,0,5,0,11,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step17131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17132⟩, True.intro⟩, step17133⟩, True.intro⟩, step17134⟩, True.intro⟩, step17135⟩, True.intro⟩, step17136⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8101 : Forces 15 137 12 [1,3,0,9,0,5,0,0,11,7,0,10,6,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step8102 : Forces 15 137 12 [1,3,0,9,0,5,0,0,0,7,11,10,6,2] [] Required := by
  refine collision 9 11 11 14 18 ?_
  decide +kernel

theorem step3459 : Forces 15 137 11 [1,3,0,9,0,5,0,0,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step8096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8097⟩, True.intro⟩, step8098⟩, True.intro⟩, step8099⟩, step8100⟩, step8101⟩, True.intro⟩, step8102⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1835 : Forces 15 137 10 [1,3,0,9,0,5,0,0,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step3452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3453⟩, True.intro⟩, step3454⟩, True.intro⟩, step3455⟩, step3456⟩, step3457⟩, True.intro⟩, step3458⟩, step3459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1836 : Forces 15 137 10 [1,3,0,0,9,5,0,0,0,7,0,0,6,2] [] Required := by
  refine priced 10001 [(111,p 0x3ae9cb51d65528e614729134618830c2),(111,p 0x3ae9cb51d5d528e612728f34618830c2),(111,p 0x3ae9cb5195d528e612728f34618830c2),(111,p 0x3ae9cb5195d524e610728f34618830c2),(334,p 0x3ae9cb5195d524e610728f34518828c2),(444,p 0x1d5cb5a8aa288e73091c318818c2),(334,p 0xc6304210)] ?_
  decide +kernel

theorem step3460 : Forces 15 137 11 [1,3,0,0,0,5,9,0,0,7,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c4a0c44f34518828c2),(2,p 0x3ae96b51754941c420c3cd24418820c2),(2,p 0x74b5acaa6420e3491c318818c2)] ?_
  decide +kernel

theorem step3461 : Forces 15 137 11 [1,3,10,0,0,5,9,0,0,7,0,0,6,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step8103 : Forces 15 137 12 [1,3,0,10,0,5,9,0,0,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e250622394834518828c2),(2,p 0x1d74b5a8baa4a0e21061e314824418820c2),(2,p 0xe96b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step8104 : Forces 15 137 12 [1,3,11,10,0,5,9,0,0,7,0,0,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step8105 : Forces 15 137 12 [1,3,0,10,11,5,9,0,0,7,0,0,6,2] [] Required := by
  refine priced 10001 [(219,p 0x75d396a3ab94838a418420a34618830c2),(82,p 0x75d396a36b94838a418420a34518828c2),(382,p 0x75d396a2ea94838a418420a34518828c2),(273,p 0x3ae9cb51754a41c4a0c2c418820c2),(137,p 0x3ab96b51554841c420c24418820c2)] ?_
  decide +kernel

theorem step8106 : Forces 15 137 12 [1,3,0,10,0,5,9,11,0,7,0,0,6,2] [] Required := by
  refine priced 9998 [(833,p 0xeba72d464b4a0524e292622394834518828c2),(278,p 0x3ac96b51525281a294824418820c2)] ?_
  decide +kernel

theorem step8107 : Forces 15 137 12 [1,3,0,10,0,5,9,0,11,7,0,0,6,2] [] Required := by
  refine priced 10002 [(227,p 0xeba72d439692e520e290622394834618830c2),(379,p 0xeba72d431692e520e290622394834618830c2),(379,p 0xeba62d42d692a520e25061e314824418820c2),(76,p 0x7592d6a26420e21061a294824418820c2)] ?_
  decide +kernel

theorem step8108 : Forces 15 137 12 [1,3,0,10,0,5,9,0,0,7,11,0,6,2] [] Required := by
  refine priced 49 [(3,p 0xe9cc58e628cae520e290622394834518828c2),(1,p 0xe9cc58e628cae520e250622394834518828c2),(1,p 0xe9cc58e628baa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step17137 : Forces 15 137 13 [1,3,0,10,0,5,9,0,0,7,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250622394834518828c2),(2,p 0x74b5a8baa4a0e21061e314824418820c2),(2,p 0x16b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step17138 : Forces 15 137 13 [1,3,12,10,0,5,9,0,0,7,0,11,6,2] [] Required := by
  refine priced 25 [(1,p 0x3a72d46d529071483111ca40c51862883142),(2,p 0xc96b5154c841c314a),(2,p 0xc96b51544841c314a),(2,p 0x16b59544841c314a)] ?_
  decide +kernel

theorem step17139 : Forces 15 137 13 [1,3,0,10,12,5,9,0,0,7,0,11,6,2] [] Required := by
  refine collision 4 6 11 13 17 ?_
  decide +kernel

theorem step28585 : Forces 15 137 14 [1,3,0,10,0,5,9,12,0,7,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step28586 : Forces 15 137 14 [1,3,13,10,0,5,9,12,0,7,0,11,6,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step28587 : Forces 15 137 14 [1,3,0,10,13,5,9,12,0,7,0,11,6,2] [] Required := by
  refine priced 5001 [(326,p 0x74e5a8c96940a49c524c34518828c2),(109,p 0x74e5a8b94940a49c524c34518828c2),(217,p 0x5cb5a852521c318818c2)] ?_
  decide +kernel

theorem step28588 : Forces 15 137 14 [1,3,0,10,0,5,9,12,13,7,0,11,6,2] [] Required := by
  refine priced 10002 [(625,p 0x74e5a862d22d6822394834518828c2),(313,p 0x3a62d42d691e314824418820c2),(312,p 0x192d6a1e314824418820c2)] ?_
  decide +kernel

theorem step28589 : Forces 15 137 14 [1,3,0,10,0,5,9,12,0,7,13,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x64b4a0524e252622394834518828c2),(2,p 0x2e525025271e314824418820c2),(2,p 0x5494a0314a1c318818c2)] ?_
  decide +kernel

theorem step17140 : Forces 15 137 13 [1,3,0,10,0,5,9,12,0,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step28585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28586⟩, True.intro⟩, step28587⟩, True.intro⟩, True.intro⟩, True.intro⟩, step28588⟩, True.intro⟩, step28589⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17141 : Forces 15 137 13 [1,3,0,10,0,5,9,0,12,7,0,11,6,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step17142 : Forces 15 137 13 [1,3,0,10,0,5,9,0,0,7,12,11,6,2] [] Required := by
  refine collision 9 11 11 14 19 ?_
  decide +kernel

theorem step8109 : Forces 15 137 12 [1,3,0,10,0,5,9,0,0,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step17137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17138⟩, True.intro⟩, step17139⟩, True.intro⟩, True.intro⟩, step17140⟩, step17141⟩, True.intro⟩, step17142⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3462 : Forces 15 137 11 [1,3,0,10,0,5,9,0,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step8103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8104⟩, True.intro⟩, step8105⟩, True.intro⟩, True.intro⟩, step8106⟩, step8107⟩, True.intro⟩, step8108⟩, step8109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3463 : Forces 15 137 11 [1,3,0,0,10,5,9,0,0,7,0,0,6,2] [] Required := by
  refine priced 9998 [(236,p 0x1d74e5a8eae5a0e29061482913c718838c2),(141,p 0x1d74e5a8eae520e250612828f34618830c2),(95,p 0x1d74e5a8cae520e250610828f34518828c2),(188,p 0x1d74e5a8baa520e250610828f2c518828c2),(519,p 0xeb25ad4553210710830b1c318818c2),(189,p 0x1d64b5a8a9084091c318818c2)] ?_
  decide +kernel

theorem step3464 : Forces 15 137 11 [1,3,0,0,0,5,9,10,0,7,0,0,6,2] [] Required := by
  refine priced 10001 [(581,p 0x1d74e5a8b96940a49c524c44f34518828c2),(117,p 0x1d74e5a8b94940a49c524c44f2c418820c2),(116,p 0x1d74e5a8b94940a49c4a4c44d2c418820c2),(233,p 0xeba62d454a4a04a4e3cd24418820c2),(116,p 0x7572d6a2a4a5034924318818c2),(232,p 0x7572d6a2a4a503491c318818c2)] ?_
  decide +kernel

theorem step3465 : Forces 15 137 11 [1,3,0,0,0,5,9,0,10,7,0,0,6,2] [] Required := by
  refine priced 10003 [(234,p 0x1d74e5a872d25ca41c520c4cf34618830c2),(351,p 0x1d74e5a86ad25ca41c520c44f34618830c2),(351,p 0x1d74c5a85ad254a41c4a0c3cd24418820c2),(117,p 0x1d2d6b26420e3491c318818c2),(175,p 0x74b5ac42102c91c318818c2)] ?_
  decide +kernel

theorem step3466 : Forces 15 137 11 [1,3,0,0,0,5,9,0,0,7,10,0,6,2] [] Required := by
  refine priced 9999 [(667,p 0x1d398b1cc5195ca41c520c44f34518828c2),(133,p 0x1d398b1cc5195ca41c4a0c44f34518828c2),(133,p 0x1d398b1cc51754941c420c3cd24418820c2),(134,p 0x74c62caa2420e3491c318818c2),(266,p 0x318c2642102c91c318818c2)] ?_
  decide +kernel

theorem step8110 : Forces 15 137 12 [1,3,0,0,0,5,9,0,0,7,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5195ca41c4a0c44f34518828c2),(2,p 0xe96b51754941c420c3cd24418820c2),(2,p 0xb5acaa6420e3491c318818c2)] ?_
  decide +kernel

theorem step8111 : Forces 15 137 12 [1,3,11,0,0,5,9,0,0,7,0,10,6,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step17143 : Forces 15 137 13 [1,3,0,11,0,5,9,0,0,7,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a8cae520e250622394834518828c2),(2,p 0x74b5a8baa4a0e21061e314824418820c2),(2,p 0x16b5954c841c314a1c318818c2)] ?_
  decide +kernel

theorem step17144 : Forces 15 137 13 [1,3,12,11,0,5,9,0,0,7,0,10,6,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step17145 : Forces 15 137 13 [1,3,0,11,12,5,9,0,0,7,0,10,6,2] [] Required := by
  refine priced 10000 [(84,p 0x3a72d47572907148309414420834618830c2),(436,p 0x1d396a3ab94838a418420a34618830c2),(84,p 0x1d396a32b94838a418420a34618830c2),(150,p 0x1d396a2ea94838a418420a2c418820c2),(48,p 0xc96b51554841c420c24418820c2),(239,p 0xc96b51544841c420c24318818c2),(105,p 0x16b59544841c420c24318818c2),(36,p 0x842018c6),(379,p 0x4210)] ?_
  decide +kernel

theorem step28590 : Forces 15 137 14 [1,3,0,11,0,5,9,12,0,7,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d464b4a0524e252622394834518828c2),(2,p 0x1d2d6a2e525025271e314824418820c2),(2,p 0x5ad65494a0314a1c318818c2)] ?_
  decide +kernel

theorem step28591 : Forces 15 137 14 [1,3,13,11,0,5,9,12,0,7,0,10,6,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step28592 : Forces 15 137 14 [1,3,0,11,13,5,9,12,0,7,0,10,6,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step28593 : Forces 15 137 14 [1,3,0,11,0,5,9,12,13,7,0,10,6,2] [] Required := by
  refine priced 10000 [(769,p 0x3a72d42d692239482c418820c2),(193,p 0x3a62d42d691e314824418820c2),(576,p 0x192d6a1e314824418820c2)] ?_
  decide +kernel

theorem step28594 : Forces 15 137 14 [1,3,0,11,0,5,9,12,0,7,13,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x64b4a0524e252622394834518828c2),(2,p 0x2e525025271e314824418820c2),(2,p 0x5494a0314a1c318818c2)] ?_
  decide +kernel

theorem step17146 : Forces 15 137 13 [1,3,0,11,0,5,9,12,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step28590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28591⟩, True.intro⟩, step28592⟩, True.intro⟩, True.intro⟩, True.intro⟩, step28593⟩, True.intro⟩, step28594⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28595 : Forces 15 137 14 [1,3,0,11,0,5,9,0,12,7,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e250622394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(2,p 0x5ad64c841c314a1c318818c2)] ?_
  decide +kernel

theorem step28596 : Forces 15 137 14 [1,3,13,11,0,5,9,0,12,7,0,10,6,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step28597 : Forces 15 137 14 [1,3,0,11,13,5,9,0,12,7,0,10,6,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step28598 : Forces 15 137 14 [1,3,0,11,0,5,9,13,12,7,0,10,6,2] [] Required := by
  refine priced 10001 [(625,p 0x3a72d4316922394834518828c2),(469,p 0x3a62d42d691e314824418820c2),(156,p 0x192d6a1e314824418820c2)] ?_
  decide +kernel

theorem step28599 : Forces 15 137 14 [1,3,0,11,0,5,9,0,12,7,13,10,6,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step17147 : Forces 15 137 13 [1,3,0,11,0,5,9,0,12,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step28595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28596⟩, True.intro⟩, step28597⟩, True.intro⟩, True.intro⟩, step28598⟩, True.intro⟩, True.intro⟩, step28599⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17148 : Forces 15 137 13 [1,3,0,11,0,5,9,0,0,7,12,10,6,2] [] Required := by
  refine priced 58 [(4,p 0xcae520e250622394834518828c2),(2,p 0xbaa4a0e21061e314824418820c2),(2,p 0x154c841c314a1c318818c2)] ?_
  decide +kernel

theorem step8112 : Forces 15 137 12 [1,3,0,11,0,5,9,0,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step17143 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17144⟩, True.intro⟩, step17145⟩, True.intro⟩, True.intro⟩, step17146⟩, step17147⟩, True.intro⟩, step17148⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8113 : Forces 15 137 12 [1,3,0,0,11,5,9,0,0,7,0,10,6,2] [] Required := by
  refine collision 4 6 11 13 16 ?_
  decide +kernel

theorem step8114 : Forces 15 137 12 [1,3,0,0,0,5,9,11,0,7,0,10,6,2] [] Required := by
  refine priced 10001 [(267,p 0x74e5a8b94940a49c524c44f34518828c2),(533,p 0x74e5a8b94940a49c524c44f2c418820c2),(400,p 0x3a62d454a4a04a4e3cd24418820c2),(400,p 0xb5ac52523491c318818c2)] ?_
  decide +kernel

theorem step8115 : Forces 15 137 12 [1,3,0,0,0,5,9,0,11,7,0,10,6,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step8116 : Forces 15 137 12 [1,3,0,0,0,5,9,0,0,7,11,10,6,2] [] Required := by
  refine collision 9 11 11 14 18 ?_
  decide +kernel

theorem step3467 : Forces 15 137 11 [1,3,0,0,0,5,9,0,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step8110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8111⟩, step8112⟩, step8113⟩, True.intro⟩, True.intro⟩, step8114⟩, step8115⟩, True.intro⟩, step8116⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1837 : Forces 15 137 10 [1,3,0,0,0,5,9,0,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step3460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step3461⟩, step3462⟩, step3463⟩, True.intro⟩, True.intro⟩, step3464⟩, step3465⟩, True.intro⟩, step3466⟩, step3467⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
