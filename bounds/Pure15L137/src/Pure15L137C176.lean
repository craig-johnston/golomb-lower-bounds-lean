import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5810 : Forces 15 137 11 [1,3,0,0,8,0,0,9,6,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62922d482a990628f34518828c2),(2,p 0x3aeae5a9229482688e628d24418820c2),(2,p 0x1d5d529492278c62891c318818c2)] ?_
  decide +kernel

theorem step5811 : Forces 15 137 11 [1,3,10,0,8,0,0,9,6,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xcae52943c63182108)] ?_
  decide +kernel

theorem step13347 : Forces 15 137 12 [1,3,0,10,8,0,0,9,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a4154c8314398834518828c2),(2,p 0x1d7572d4914a413447314318824418820c2),(2,p 0x75754a52489e318a1c318818c2)] ?_
  decide +kernel

theorem step13348 : Forces 15 137 12 [1,3,11,10,8,0,0,9,6,0,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step13349 : Forces 15 137 12 [1,3,0,10,8,11,0,9,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(270,p 0xebae9ca48c520a94730939441c834618830c2),(135,p 0xebae9ca48c520a92730939441c834618830c2),(271,p 0xebae98a48b520a92730939441c834618830c2),(270,p 0x75d5ca52452904c839839ca2c418820c2)] ?_
  decide +kernel

theorem step13350 : Forces 15 137 12 [1,3,0,10,8,0,11,9,6,0,0,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xebad96a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step13351 : Forces 15 137 12 [1,3,0,10,8,0,0,9,6,11,0,0,5,2] [] Required := by
  refine priced 10001 [(313,p 0xeba72d4396918b417549314418834618830c2),(156,p 0xeba72d4316916b4154c8314398834518828c2),(312,p 0xeba72d42d6916b4154c831439882c518828c2),(469,p 0x74b5ac89a318a24318818c2)] ?_
  decide +kernel

theorem step13352 : Forces 15 137 12 [1,3,0,10,8,0,0,9,6,0,11,0,5,2] [] Required := by
  refine priced 41 [(1,p 0xe9cc59d394918a4174c9314418834618830c2),(1,p 0xe9cc59d314916a4154c831439882c518828c2),(2,p 0xe9cc5972d4914a41344731431882c418820c2),(1,p 0xe9cc5972d4914a413447314318824418820c2)] ?_
  decide +kernel

theorem step13353 : Forces 15 137 12 [1,3,0,10,8,0,0,9,6,0,0,11,5,2] [] Required := by
  refine collision 3 5 11 14 18 ?_
  decide +kernel

theorem step5812 : Forces 15 137 11 [1,3,0,10,8,0,0,9,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step13347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13348⟩, True.intro⟩, True.intro⟩, step13349⟩, step13350⟩, True.intro⟩, True.intro⟩, step13351⟩, step13352⟩, step13353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13354 : Forces 15 137 12 [1,3,0,0,8,10,0,9,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a41524e610728f34518828c2),(2,p 0x1d7572d4914a41320e60e728d24418820c2),(2,p 0x75754a52488e73091c318818c2)] ?_
  decide +kernel

theorem step13355 : Forces 15 137 12 [1,3,11,0,8,10,0,9,6,0,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step13356 : Forces 15 137 12 [1,3,0,11,8,10,0,9,6,0,0,0,5,2] [] Required := by
  refine priced 10002 [(270,p 0xebae9ca48c520a94730939441c834618830c2),(135,p 0xebae9ca48c520a92730939441c834618830c2),(271,p 0xebae98a48b520a92730939441c834618830c2),(270,p 0x75d5ca52452904c839839ca2c418820c2)] ?_
  decide +kernel

theorem step13357 : Forces 15 137 12 [1,3,0,0,8,10,11,9,6,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62922d4814a38f34518828c2),(2,p 0x1d7572d4914a40d24418820c2),(2,p 0xeaea94a4891c318818c2)] ?_
  decide +kernel

theorem step13358 : Forces 15 137 12 [1,3,0,0,8,10,0,9,6,11,0,0,5,2] [] Required := by
  refine priced 9999 [(344,p 0xeba72d439691ab41728e614729134618830c2),(137,p 0xeba72d4396918b41528e612729134618830c2),(69,p 0xeba72d42d6916b41528e612729134618830c2),(137,p 0xeba72d42d6916b41528e612728f34618830c2),(516,p 0x1d2d6b0e73891c318818c2)] ?_
  decide +kernel

theorem step23976 : Forces 15 137 13 [1,3,0,0,8,10,0,9,6,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step23977 : Forces 15 137 13 [1,3,12,0,8,10,0,9,6,0,11,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step23978 : Forces 15 137 13 [1,3,0,12,8,10,0,9,6,0,11,0,5,2] [] Required := by
  refine priced 9997 [(57,p 0x74e62ce9ca48c520b94730939449c834618830c2),(288,p 0x74e62ce9ca48c520a92730939441c834618830c2),(172,p 0x74e62ce98a48b520a92730939439c834618830c2),(632,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step23979 : Forces 15 137 13 [1,3,0,0,8,10,12,9,6,0,11,0,5,2] [] Required := by
  refine priced 10003 [(278,p 0x3a731674e52462902d4714a30f34618830c2),(139,p 0x1d398b325a922d4814a38d2c518828c2),(833,p 0xe9cc5972d4914a40d24418820c2),(139,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step23980 : Forces 15 137 13 [1,3,0,0,8,10,0,9,6,12,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step32251 : Forces 15 137 14 [1,3,0,0,8,10,0,9,6,0,11,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d314916a41524e610728f34518828c2),(2,p 0x172d4914a41320e60e728d24418820c2),(2,p 0x54a52488e73091c318818c2)] ?_
  decide +kernel

theorem step32252 : Forces 15 137 14 [1,3,13,0,8,10,0,9,6,0,11,12,5,2] [] Required := by
  refine collision 0 3 11 13 17 ?_
  decide +kernel

theorem step32253 : Forces 15 137 14 [1,3,0,13,8,10,0,9,6,0,11,12,5,2] [] Required := by
  refine priced 10004 [(556,p 0xe9ca48c520a92730939441c834618830c2),(555,p 0x5ca52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step32254 : Forces 15 137 14 [1,3,0,0,8,10,13,9,6,0,11,12,5,2] [] Required := by
  refine collision 6 9 10 13 28 ?_
  decide +kernel

theorem step32255 : Forces 15 137 14 [1,3,0,0,8,10,0,9,6,13,11,12,5,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step23981 : Forces 15 137 13 [1,3,0,0,8,10,0,9,6,0,11,12,5,2] [] Required := by
  refine splitGap ?_ step32251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32252⟩, step32253⟩, True.intro⟩, True.intro⟩, step32254⟩, True.intro⟩, True.intro⟩, step32255⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13359 : Forces 15 137 12 [1,3,0,0,8,10,0,9,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step23976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23977⟩, step23978⟩, True.intro⟩, True.intro⟩, step23979⟩, True.intro⟩, True.intro⟩, step23980⟩, True.intro⟩, step23981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13360 : Forces 15 137 12 [1,3,0,0,8,10,0,9,6,0,0,11,5,2] [] Required := by
  refine collision 4 6 11 14 18 ?_
  decide +kernel

theorem step5813 : Forces 15 137 11 [1,3,0,0,8,10,0,9,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step13354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13355⟩, step13356⟩, True.intro⟩, True.intro⟩, step13357⟩, True.intro⟩, True.intro⟩, step13358⟩, step13359⟩, step13360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13361 : Forces 15 137 12 [1,3,0,0,8,0,10,9,6,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a40a51c990628f34518828c2),(2,p 0xebab96a48a52088e628d24418820c2),(2,p 0x75754a52478c62891c318818c2)] ?_
  decide +kernel

theorem step13362 : Forces 15 137 12 [1,3,11,0,8,0,10,9,6,0,0,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step13363 : Forces 15 137 12 [1,3,0,11,8,0,10,9,6,0,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step13364 : Forces 15 137 12 [1,3,0,0,8,11,10,9,6,0,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step13365 : Forces 15 137 12 [1,3,0,0,8,0,10,9,6,11,0,0,5,2] [] Required := by
  refine priced 10002 [(93,p 0xeba72d4396916b40b59ca92628f2c518828c2),(92,p 0xeba72d4316916b40b59ca92628f2c518828c2),(371,p 0x75d396a18b48b5a0990628f2c518828c2),(370,p 0x75d316a16b48b5a0990628d2c518828c2),(555,p 0x74b5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step23982 : Forces 15 137 13 [1,3,0,0,8,0,10,9,6,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c990628f34518828c2),(2,p 0x74e62cb96a48a52088e628d24418820c2),(2,p 0x731854a52478c62891c318818c2)] ?_
  decide +kernel

theorem step23983 : Forces 15 137 13 [1,3,12,0,8,0,10,9,6,0,11,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step23984 : Forces 15 137 13 [1,3,0,12,8,0,10,9,6,0,11,0,5,2] [] Required := by
  refine priced 10000 [(370,p 0x74e62ce98a48b520528e4c931439882c518828c2),(186,p 0x74e62cc96a48b520528e4c931439882c518828c2),(555,p 0x74e62cc96a48b520528e4c831431882c518828c2)] ?_
  decide +kernel

theorem step23985 : Forces 15 137 13 [1,3,0,0,8,12,10,9,6,0,11,0,5,2] [] Required := by
  refine priced 10003 [(278,p 0x3a731674e52462902d4714a30f34618830c2),(139,p 0x1d398b325a922d4814a38d2c518828c2),(833,p 0xe9cc5972d4914a40d24418820c2),(139,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step23986 : Forces 15 137 13 [1,3,0,0,8,0,10,9,6,12,11,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0x1d398b1cc50c624990628f34518828c2),(434,p 0xe63078c62891c318818c2)] ?_
  decide +kernel

theorem step23987 : Forces 15 137 13 [1,3,0,0,8,0,10,9,6,0,11,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step13366 : Forces 15 137 12 [1,3,0,0,8,0,10,9,6,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step23982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23983⟩, step23984⟩, True.intro⟩, step23985⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23986⟩, True.intro⟩, step23987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13367 : Forces 15 137 12 [1,3,0,0,8,0,10,9,6,0,0,11,5,2] [] Required := by
  refine priced 33 [(2,p 0x75d314916a40a51c992628f2c518828c2),(1,p 0x7592d4914a40a51c990628d2c518828c2),(1,p 0x1954a52478c628b1c318818c2),(1,p 0x1954a52468c628b1c318818c2)] ?_
  decide +kernel

theorem step5814 : Forces 15 137 11 [1,3,0,0,8,0,10,9,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step13361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13362⟩, step13363⟩, True.intro⟩, step13364⟩, True.intro⟩, True.intro⟩, True.intro⟩, step13365⟩, step13366⟩, step13367⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5815 : Forces 15 137 11 [1,3,0,0,8,0,0,9,6,10,0,0,5,2] [] Required := by
  refine priced 9999 [(98,p 0x1d74e5a872d235682ea94629134618830c2),(294,p 0x1d74e5a872d231682ea92628f34618830c2),(98,p 0x1d74e5a862d22d682a990628d2c518828c2),(294,p 0x1d74c5a85ad22d682a990628d2c518828c2),(589,p 0x1d2d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step13368 : Forces 15 137 12 [1,3,0,0,8,0,0,9,6,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d482a990628f34518828c2),(2,p 0x1d398b2e5a9229482688e628d24418820c2),(2,p 0x1cc61529492278c62891c318818c2)] ?_
  decide +kernel

theorem step13369 : Forces 15 137 12 [1,3,11,0,8,0,0,9,6,0,10,0,5,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step13370 : Forces 15 137 12 [1,3,0,11,8,0,0,9,6,0,10,0,5,2] [] Required := by
  refine priced 41 [(1,p 0xe9cc59d394918a4174c9314418834618830c2),(1,p 0xe9cc59d314916a4154c831439882c518828c2),(2,p 0xe9cc5972d4914a41344731431882c418820c2),(1,p 0xe9cc5972d4914a413447314318824418820c2)] ?_
  decide +kernel

theorem step23988 : Forces 15 137 13 [1,3,0,0,8,11,0,9,6,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a41524e610728f34518828c2),(2,p 0xe9cc5972d4914a41320e60e728d24418820c2),(2,p 0x731854a52488e73091c318818c2)] ?_
  decide +kernel

theorem step23989 : Forces 15 137 13 [1,3,12,0,8,11,0,9,6,0,10,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step23990 : Forces 15 137 13 [1,3,0,12,8,11,0,9,6,0,10,0,5,2] [] Required := by
  refine priced 9997 [(57,p 0x74e62ce9ca48c520b94730939449c834618830c2),(288,p 0x74e62ce9ca48c520a92730939441c834618830c2),(172,p 0x74e62ce98a48b520a92730939439c834618830c2),(632,p 0x3a73165cb52452904c839839ca24418820c2)] ?_
  decide +kernel

theorem step32256 : Forces 15 137 14 [1,3,0,0,8,11,12,9,6,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step37102 : Forces 15 137 15 [1,3,13,0,8,11,12,9,6,0,10,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step37103 : Forces 15 137 15 [1,3,13,14,8,11,12,9,6,0,10,0,5,2] [] Required := by
  refine collision 2 4 6 9 27 ?_
  decide +kernel

theorem step37104 : Forces 15 137 15 [1,3,13,0,8,11,12,9,6,14,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c62478c41852082902),(2,p 0x74e62c68841842082102),(2,p 0xe6302108)] ?_
  decide +kernel

theorem step37105 : Forces 15 137 15 [1,3,13,0,8,11,12,9,6,0,10,14,5,2] [] Required := by
  refine collision 6 8 11 14 21 ?_
  decide +kernel

theorem step32257 : Forces 15 137 14 [1,3,13,0,8,11,12,9,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step37102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37103⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37104⟩, True.intro⟩, step37105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32258 : Forces 15 137 14 [1,3,0,13,8,11,12,9,6,0,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step32259 : Forces 15 137 14 [1,3,0,0,8,11,12,9,6,13,10,0,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step32260 : Forces 15 137 14 [1,3,0,0,8,11,12,9,6,0,10,13,5,2] [] Required := by
  refine collision 5 7 10 12 23 ?_
  decide +kernel

theorem step23991 : Forces 15 137 13 [1,3,0,0,8,11,12,9,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step32256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32257⟩, step32258⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32259⟩, True.intro⟩, step32260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23992 : Forces 15 137 13 [1,3,0,0,8,11,0,9,6,12,10,0,5,2] [] Required := by
  refine priced 10000 [(210,p 0x74e62c731439891cc4192ce614729134618830c2),(70,p 0x74e62c731439891cc41528e612728f34618830c2),(559,p 0x3a7316398a18c49524e610728f34518828c2)] ?_
  decide +kernel

theorem step23993 : Forces 15 137 13 [1,3,0,0,8,11,0,9,6,0,10,12,5,2] [] Required := by
  refine collision 4 6 11 14 19 ?_
  decide +kernel

theorem step13371 : Forces 15 137 12 [1,3,0,0,8,11,0,9,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step23988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23989⟩, step23990⟩, True.intro⟩, True.intro⟩, step23991⟩, True.intro⟩, True.intro⟩, step23992⟩, True.intro⟩, step23993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23994 : Forces 15 137 13 [1,3,0,0,8,0,11,9,6,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c990628f34518828c2),(2,p 0x74e62cb96a48a52088e628d24418820c2),(2,p 0x731854a52478c62891c318818c2)] ?_
  decide +kernel

theorem step23995 : Forces 15 137 13 [1,3,12,0,8,0,11,9,6,0,10,0,5,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step23996 : Forces 15 137 13 [1,3,0,12,8,0,11,9,6,0,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step23997 : Forces 15 137 13 [1,3,0,0,8,12,11,9,6,0,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step23998 : Forces 15 137 13 [1,3,0,0,8,0,11,9,6,12,10,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0x1d398b1cc50c624990628f34518828c2),(434,p 0xe63078c62891c318818c2)] ?_
  decide +kernel

theorem step23999 : Forces 15 137 13 [1,3,0,0,8,0,11,9,6,0,10,12,5,2] [] Required := by
  refine priced 10000 [(526,p 0x1d314916a40a51c992628f2c518828c2),(527,p 0xb96a48a52088e628d24418820c2),(526,p 0x5ca52478c628b24318818c2)] ?_
  decide +kernel

theorem step13372 : Forces 15 137 12 [1,3,0,0,8,0,11,9,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step23994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23995⟩, step23996⟩, True.intro⟩, step23997⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23998⟩, True.intro⟩, step23999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13373 : Forces 15 137 12 [1,3,0,0,8,0,0,9,6,11,10,0,5,2] [] Required := by
  refine priced 10000 [(197,p 0xe9cc58e628731239882eb94629134618830c2),(42,p 0xe9cc58e628731239882ea92628f34518828c2),(15,p 0xe9cc58e628731239882e990628f34518828c2),(42,p 0x74e62c731431892e990628f34518828c2),(479,p 0x74e62c731431892a990628f34518828c2),(98,p 0x74e62c731431892a990628d2c518828c2)] ?_
  decide +kernel

theorem step24000 : Forces 15 137 13 [1,3,0,0,8,0,0,9,6,0,10,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x3a62922d482a990628f34518828c2),(2,p 0x2e5a9229482688e628d24418820c2),(2,p 0x1529492278c62891c318818c2)] ?_
  decide +kernel

theorem step24001 : Forces 15 137 13 [1,3,12,0,8,0,0,9,6,0,10,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step32261 : Forces 15 137 14 [1,3,0,12,8,0,0,9,6,0,10,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d314916a4154c8314398834518828c2),(2,p 0x172d4914a413447314318824418820c2),(2,p 0x54a52489e318a1c318818c2)] ?_
  decide +kernel

theorem step32262 : Forces 15 137 14 [1,3,13,12,8,0,0,9,6,0,10,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step32263 : Forces 15 137 14 [1,3,0,12,8,13,0,9,6,0,10,11,5,2] [] Required := by
  refine collision 4 6 10 12 21 ?_
  decide +kernel

theorem step32264 : Forces 15 137 14 [1,3,0,12,8,0,13,9,6,0,10,11,5,2] [] Required := by
  refine collision 6 9 10 14 28 ?_
  decide +kernel

theorem step32265 : Forces 15 137 14 [1,3,0,12,8,0,0,9,6,13,10,11,5,2] [] Required := by
  refine collision 7 10 10 14 28 ?_
  decide +kernel

theorem step24002 : Forces 15 137 13 [1,3,0,12,8,0,0,9,6,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step32261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32262⟩, True.intro⟩, True.intro⟩, step32263⟩, step32264⟩, True.intro⟩, True.intro⟩, step32265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32266 : Forces 15 137 14 [1,3,0,0,8,12,0,9,6,0,10,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d314916a41524e610728f34518828c2),(2,p 0x172d4914a41320e60e728d24418820c2),(2,p 0x54a52488e73091c318818c2)] ?_
  decide +kernel

theorem step32267 : Forces 15 137 14 [1,3,13,0,8,12,0,9,6,0,10,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step32268 : Forces 15 137 14 [1,3,0,13,8,12,0,9,6,0,10,11,5,2] [] Required := by
  refine collision 3 5 10 12 21 ?_
  decide +kernel

theorem step32269 : Forces 15 137 14 [1,3,0,0,8,12,13,9,6,0,10,11,5,2] [] Required := by
  refine collision 6 9 10 14 28 ?_
  decide +kernel

theorem step32270 : Forces 15 137 14 [1,3,0,0,8,12,0,9,6,13,10,11,5,2] [] Required := by
  refine collision 7 10 10 14 28 ?_
  decide +kernel

theorem step24003 : Forces 15 137 13 [1,3,0,0,8,12,0,9,6,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step32266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32267⟩, step32268⟩, True.intro⟩, True.intro⟩, step32269⟩, True.intro⟩, True.intro⟩, step32270⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24004 : Forces 15 137 13 [1,3,0,0,8,0,12,9,6,0,10,11,5,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step24005 : Forces 15 137 13 [1,3,0,0,8,0,0,9,6,12,10,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step13374 : Forces 15 137 12 [1,3,0,0,8,0,0,9,6,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step24000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24001⟩, step24002⟩, True.intro⟩, step24003⟩, step24004⟩, True.intro⟩, True.intro⟩, step24005⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5816 : Forces 15 137 11 [1,3,0,0,8,0,0,9,6,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step13368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13369⟩, step13370⟩, True.intro⟩, step13371⟩, step13372⟩, True.intro⟩, True.intro⟩, step13373⟩, True.intro⟩, step13374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5817 : Forces 15 137 11 [1,3,0,0,8,0,0,9,6,0,0,10,5,2] [] Required := by
  refine collision 7 9 11 13 15 ?_
  decide +kernel

theorem step2513 : Forces 15 137 10 [1,3,0,0,8,0,0,9,6,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step5810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5811⟩, step5812⟩, True.intro⟩, step5813⟩, step5814⟩, True.intro⟩, True.intro⟩, step5815⟩, step5816⟩, step5817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5818 : Forces 15 137 11 [1,3,0,0,8,0,0,0,6,9,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a4baa990628f34518828c2),(2,p 0x3ae96b50b5a4aa688e628d24418820c2),(2,p 0x74b5ac9a278c62891c318818c2)] ?_
  decide +kernel

theorem step5819 : Forces 15 137 11 [1,3,10,0,8,0,0,0,6,9,0,0,5,2] [] Required := by
  refine priced 10001 [(357,p 0x1d74e5a872d25d754931478c41862083102),(179,p 0x1d74e5a872d25d554931478c41862083102),(178,p 0x1d74c5a85ad255544731468a41852082902),(536,p 0xd96b5933c63182108),(357,p 0xd96b5913c63182108),(536,p 0xc96b5913c63182108)] ?_
  decide +kernel

theorem step5820 : Forces 15 137 11 [1,3,0,10,8,0,0,0,6,9,0,0,5,2] [] Required := by
  refine priced 41 [(1,p 0x1d74e5a872d25d5549314418834618830c2),(2,p 0x1d74e5a862d25d54c8314398834518828c2),(1,p 0x1d74b5a85ad255544731431882c518828c2),(1,p 0x318c2239ce)] ?_
  decide +kernel

theorem step5821 : Forces 15 137 11 [1,3,0,0,8,10,0,0,6,9,0,0,5,2] [] Required := by
  refine priced 9998 [(89,p 0x1d74e5a872d26572ce61472933c618830c2),(90,p 0x1d74e5a872d25d528e614728f34618830c2),(535,p 0x1d74e5a872d25d524e612728f34618830c2),(447,p 0x1d2d6b2688e73091c318818c2)] ?_
  decide +kernel

theorem step13375 : Forces 15 137 12 [1,3,0,0,8,0,10,0,6,9,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c990628f34518828c2),(2,p 0x1d74b5a85ad254941c88e628d24418820c2),(2,p 0x3a5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step13376 : Forces 15 137 12 [1,3,11,0,8,0,10,0,6,9,0,0,5,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step13377 : Forces 15 137 12 [1,3,0,11,8,0,10,0,6,9,0,0,5,2] [] Required := by
  refine priced 9999 [(513,p 0xeba72d439692e520e549314398834618830c2),(85,p 0xeba72d431692e520e4c831439882c518828c2),(342,p 0xeba62d42d692a520e44731431882c518828c2),(598,p 0xc6304210)] ?_
  decide +kernel

theorem step13378 : Forces 15 137 12 [1,3,0,0,8,11,10,0,6,9,0,0,5,2] [] Required := by
  refine priced 10003 [(351,p 0xeba72d439692e5a0e29061482913c618830c2),(117,p 0xeba72d439692e520e290612828f3c618830c2),(234,p 0xeba72d439692e520e290612828f34518828c2),(526,p 0x1d2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step13379 : Forces 15 137 12 [1,3,0,0,8,0,10,11,6,9,0,0,5,2] [] Required := by
  refine priced 10001 [(270,p 0xeba72d4396918b40b59ca94629134618830c2),(406,p 0x75d396a18b48b5a0990628d2c518828c2),(675,p 0x1d5cb5a878c628b24318818c2),(135,p 0x74b5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step13380 : Forces 15 137 12 [1,3,0,0,8,0,10,0,6,9,11,0,5,2] [] Required := by
  refine priced 34 [(1,p 0xe9cc58e62873125cb41ca94628f34618830c2),(1,p 0xe9cc58e62873125ca41c990628f34518828c2),(1,p 0xe9cc58e62863125ca41c990628f2c518828c2)] ?_
  decide +kernel

theorem step24006 : Forces 15 137 13 [1,3,0,0,8,0,10,0,6,9,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c990628f34518828c2),(2,p 0x74b5a85ad254941c88e628d24418820c2),(2,p 0x5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step24007 : Forces 15 137 13 [1,3,12,0,8,0,10,0,6,9,0,11,5,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step32271 : Forces 15 137 14 [1,3,0,12,8,0,10,0,6,9,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3a72d431692e520e4c8314398834518828c2),(2,p 0x3a5ad42d692a4a0e447314318824418820c2),(2,p 0x16b59321071e318a1c318818c2)] ?_
  decide +kernel

theorem step32272 : Forces 15 137 14 [1,3,13,12,8,0,10,0,6,9,0,11,5,2] [] Required := by
  refine collision 1 3 11 13 16 ?_
  decide +kernel

theorem step32273 : Forces 15 137 14 [1,3,0,12,8,13,10,0,6,9,0,11,5,2] [] Required := by
  refine priced 5001 [(345,p 0x1d396a1cb4972907148309414420834618830c2),(43,p 0x74e5a862d254a41c4a0c34618830c2),(86,p 0xb5ac4a1024318818c2)] ?_
  decide +kernel

theorem step32274 : Forces 15 137 14 [1,3,0,12,8,0,10,13,6,9,0,11,5,2] [] Required := by
  refine priced 10003 [(488,p 0xe9cb50e5a45ad0549314398834518828c2),(244,p 0xe9cb50c5a45ad04c831439882c518828c2),(975,p 0x2d6b1a318a1c318818c2)] ?_
  decide +kernel

theorem step32275 : Forces 15 137 14 [1,3,0,12,8,0,10,0,6,9,13,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step24008 : Forces 15 137 13 [1,3,0,12,8,0,10,0,6,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step32271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32272⟩, True.intro⟩, True.intro⟩, step32273⟩, True.intro⟩, step32274⟩, True.intro⟩, True.intro⟩, step32275⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24009 : Forces 15 137 13 [1,3,0,0,8,12,10,0,6,9,0,11,5,2] [] Required := by
  refine priced 10003 [(741,p 0x3a72d439692e520e290612828f34618830c2),(370,p 0xb5ac99083891c318818c2)] ?_
  decide +kernel

theorem step24010 : Forces 15 137 13 [1,3,0,0,8,0,10,12,6,9,0,11,5,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step24011 : Forces 15 137 13 [1,3,0,0,8,0,10,0,6,9,12,11,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step13381 : Forces 15 137 12 [1,3,0,0,8,0,10,0,6,9,0,11,5,2] [] Required := by
  refine splitGap ?_ step24006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24007⟩, step24008⟩, True.intro⟩, step24009⟩, True.intro⟩, step24010⟩, True.intro⟩, True.intro⟩, step24011⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5822 : Forces 15 137 11 [1,3,0,0,8,0,10,0,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step13375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13376⟩, step13377⟩, True.intro⟩, step13378⟩, True.intro⟩, step13379⟩, True.intro⟩, True.intro⟩, step13380⟩, step13381⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5823 : Forces 15 137 11 [1,3,0,0,8,0,0,10,6,9,0,0,5,2] [] Required := by
  refine priced 9999 [(98,p 0x1d74e5a872d235682ea94629134618830c2),(294,p 0x1d74e5a872d231682ea92628f34618830c2),(98,p 0x1d74e5a862d22d682a990628d2c518828c2),(294,p 0x1d74c5a85ad22d682a990628d2c518828c2),(589,p 0x1d2d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step5824 : Forces 15 137 11 [1,3,0,0,8,0,0,0,6,9,10,0,5,2] [] Required := by
  refine priced 9998 [(417,p 0x1d398b1cc50e624baea92628f34618830c2),(416,p 0x1d398b1cc50e624baa990628f34518828c2)] ?_
  decide +kernel

theorem step5825 : Forces 15 137 11 [1,3,0,0,8,0,0,0,6,9,0,10,5,2] [] Required := by
  refine collision 8 10 11 13 15 ?_
  decide +kernel

theorem step2514 : Forces 15 137 10 [1,3,0,0,8,0,0,0,6,9,0,0,5,2] [] Required := by
  refine splitGap ?_ step5818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5819⟩, step5820⟩, True.intro⟩, step5821⟩, step5822⟩, step5823⟩, True.intro⟩, True.intro⟩, step5824⟩, step5825⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
