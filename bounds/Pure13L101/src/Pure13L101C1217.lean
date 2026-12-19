import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step16476 : Forces 13 101 8 [1,5,4,0,0,3,0,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965965324e62278a41852082902),(1,p 0x196594d320e61e68841842082102),(1,p 0x196534d11ce61a2908)] ?_
  decide +kernel

theorem step16477 : Forces 13 101 8 [1,5,4,7,0,3,0,0,0,0,0,2] [] Required := by
  refine priced 10002 [(267,p 0xcb2cb2a9473111ca40c51862883142),(133,p 0x32cb2aa649cc3c62903146),(133,p 0x1965955320e61e3148),(134,p 0x196594d320e61e3148),(133,p 0x196574d320e61e3148),(133,p 0x196554d120e61a2948),(1067,p 0x196534d11ce61a2948)] ?_
  decide +kernel

theorem step16478 : Forces 13 101 8 [1,5,4,0,7,3,0,0,0,0,0,2] [] Required := by
  refine collision 0 3 4 6 10 ?_
  decide +kernel

theorem step16479 : Forces 13 101 8 [1,5,4,0,0,3,7,0,0,0,0,2] [] Required := by
  refine collision 0 3 5 7 10 ?_
  decide +kernel

theorem step36872 : Forces 13 101 9 [1,5,4,0,0,3,0,7,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62278a41852082902),(1,p 0xcb2c92941320e61e68841842082102),(1,p 0xcb299294111ce61a2908)] ?_
  decide +kernel

theorem step36873 : Forces 13 101 9 [1,5,4,8,0,3,0,7,0,0,0,2] [] Required := by
  refine priced 10000 [(370,p 0x65964c4a0992730f18a40c51862883142),(556,p 0xcb2a94941120e61a3148),(741,p 0xcb2a92941120e61a2948),(740,p 0x32aa64a50447398314a),(186,p 0x32aa64a50)] ?_
  decide +kernel

theorem step36874 : Forces 13 101 9 [1,5,4,0,8,3,0,7,0,0,0,2] [] Required := by
  refine priced 9998 [(577,p 0x65964c4a0a92730939478c41862083102),(192,p 0x65964c4a0992730839478c41862083102),(1154,p 0x195494a439ce),(769,p 0x64a52839ce)] ?_
  decide +kernel

theorem step36875 : Forces 13 101 9 [1,5,4,0,0,3,8,7,0,0,0,2] [] Required := by
  refine priced 9999 [(263,p 0x65964c4a0524e29262689041872083902),(921,p 0x1965525281a48841842082102),(658,p 0x195d525281a2108),(395,p 0x195d325281a2108),(526,p 0x1955325281a2108)] ?_
  decide +kernel

theorem step36876 : Forces 13 101 9 [1,5,4,0,0,3,0,7,8,0,0,2] [] Required := by
  refine priced 10004 [(455,p 0x659314918a41524e62268c41862083102),(681,p 0x659294914a41120e61a48841842082102),(228,p 0xcae52923c73986922106),(1363,p 0xc94a50f1ce61a2108),(114,p 0x62d6)] ?_
  decide +kernel

theorem step215356 : Forces 13 101 12 [1,5,4,0,0,3,0,7,0,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step215357 : Forces 13 101 12 [1,5,4,11,0,3,0,7,0,8,0,2] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step308164 : Forces 13 101 13 [1,5,4,0,11,3,0,7,0,8,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step308165 : Forces 13 101 13 [1,5,4,12,11,3,0,7,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step308166 : Forces 13 101 13 [1,5,4,0,11,3,12,7,0,8,0,2] [] Required := by
  refine priced 10000 [(333,p 0xc98b519312814938a49878c41862083102),(500,p 0x3262d454a4a058a41842082102),(1334,p 0xc98b5152528122106)] ?_
  decide +kernel

theorem step308167 : Forces 13 101 13 [1,5,4,0,11,3,0,7,12,8,0,2] [] Required := by
  refine priced 9998 [(526,p 0x19316a18b48c5a0a94730839478c41862083102),(263,p 0x19316a18b48c5a0a92730839468c41862083102),(1843,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step308168 : Forces 13 101 13 [1,5,4,0,11,3,0,7,0,8,12,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step215358 : Forces 13 101 12 [1,5,4,0,11,3,0,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step308164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step308165⟩, True.intro⟩, True.intro⟩, step308166⟩, True.intro⟩, step308167⟩, True.intro⟩, step308168⟩, True.intro⟩
  decide +kernel

theorem step215359 : Forces 13 101 12 [1,5,4,0,0,3,11,7,0,8,0,2] [] Required := by
  refine priced 10001 [(83,p 0x3262d464c4a0524e29262689041872083902),(209,p 0x3262d464c4a0524e29262289041872083902),(83,p 0x3262d464c4a0524e29262278c41862083102),(83,p 0x19316a2a525025271e48841842082102),(1667,p 0x3262d45494a06922106)] ?_
  decide +kernel

theorem step215360 : Forces 13 101 12 [1,5,4,0,0,3,0,7,11,8,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d4316918b41528e62268c41862083102),(2,p 0x3262d44473986922106)] ?_
  decide +kernel

theorem step215361 : Forces 13 101 12 [1,5,4,0,0,3,0,7,0,8,11,2] [] Required := by
  refine priced 9999 [(357,p 0xc98941324e62268c41862083102),(714,p 0xa92941120e61a48841842082102),(1429,p 0x2a4a504473986922106)] ?_
  decide +kernel

theorem step138231 : Forces 13 101 11 [1,5,4,0,0,3,0,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step215356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step215357⟩, step215358⟩, True.intro⟩, step215359⟩, True.intro⟩, step215360⟩, True.intro⟩, step215361⟩, True.intro⟩
  decide +kernel

theorem step77894 : Forces 13 101 10 [1,5,4,0,0,3,0,7,0,8,0,2] [] Required := by
  refine advance 0 3 ?_ step138231
  decide +kernel

theorem step36877 : Forces 13 101 9 [1,5,4,0,0,3,0,7,0,8,0,2] [] Required := by
  refine advance 1 3 ?_ step77894
  decide +kernel

theorem step36878 : Forces 13 101 9 [1,5,4,0,0,3,0,7,0,0,8,2] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

theorem step16480 : Forces 13 101 8 [1,5,4,0,0,3,0,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step36872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36873⟩, step36874⟩, True.intro⟩, step36875⟩, True.intro⟩, step36876⟩, step36877⟩, step36878⟩, True.intro⟩
  decide +kernel

theorem step16481 : Forces 13 101 8 [1,5,4,0,0,3,0,0,7,0,0,2] [] Required := by
  refine priced 2 [(1,p 0x32a94a4933c73986922106)] ?_
  decide +kernel

theorem step36879 : Forces 13 101 9 [1,5,4,0,0,3,0,0,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62278a41852082902),(1,p 0xc98b5194d320e61e68841842082102),(1,p 0xc98b5134d11ce61a2908)] ?_
  decide +kernel

theorem step36880 : Forces 13 101 9 [1,5,4,8,0,3,0,0,0,7,0,2] [] Required := by
  refine priced 10000 [(156,p 0x64c5a8caa990730f18a40c51862883142),(625,p 0xc98b51955320e61e3148),(157,p 0xc98b51955120e61e3148),(312,p 0xc98b51555120e61a3148),(625,p 0xc98b5154d120e61a3148),(156,p 0xc98b5154d11ce61a3148)] ?_
  decide +kernel

theorem step36881 : Forces 13 101 9 [1,5,4,0,8,3,0,0,0,7,0,2] [] Required := by
  refine priced 10006 [(152,p 0x64c5a8cb2a94730939478e41862083102),(606,p 0x64c5a8caa992730939478c41862083102),(984,p 0x316b2689e39cc),(1591,p 0x316b264210)] ?_
  decide +kernel

theorem step36882 : Forces 13 101 9 [1,5,4,0,0,3,8,0,0,7,0,2] [] Required := by
  refine priced 10000 [(357,p 0x64c5a8cae520e29062278e41862083102),(1191,p 0x64c5a8aa6420e21061e48841842082102),(119,p 0x325ad45484206922106),(1190,p 0x62d64c8420294a),(1072,p 0x4a52)] ?_
  decide +kernel

theorem step215362 : Forces 13 101 12 [1,5,4,0,0,3,0,8,0,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step215363 : Forces 13 101 12 [1,5,4,11,0,3,0,8,0,7,0,2] [] Required := by
  refine priced 4 [(1,p 0x64c5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step308169 : Forces 13 101 13 [1,5,4,0,11,3,0,8,0,7,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step308170 : Forces 13 101 13 [1,5,4,12,11,3,0,8,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step308171 : Forces 13 101 13 [1,5,4,0,11,3,12,8,0,7,0,2] [] Required := by
  refine priced 10000 [(333,p 0xc98b519312814938a49878c41862083102),(500,p 0x3262d454a4a058a41842082102),(1334,p 0xc98b5152528122106)] ?_
  decide +kernel

theorem step308172 : Forces 13 101 13 [1,5,4,0,11,3,0,8,12,7,0,2] [] Required := by
  refine priced 9998 [(526,p 0x19316a18b48c5a0a94730839478c41862083102),(263,p 0x19316a18b48c5a0a92730839468c41862083102),(1843,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step308173 : Forces 13 101 13 [1,5,4,0,11,3,0,8,0,7,12,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step215364 : Forces 13 101 12 [1,5,4,0,11,3,0,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step308169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step308170⟩, True.intro⟩, True.intro⟩, step308171⟩, True.intro⟩, step308172⟩, True.intro⟩, step308173⟩, True.intro⟩
  decide +kernel

theorem step215365 : Forces 13 101 12 [1,5,4,0,0,3,11,8,0,7,0,2] [] Required := by
  refine priced 10001 [(83,p 0x3262d464c4a0524e29262689041872083902),(209,p 0x3262d464c4a0524e29262289041872083902),(83,p 0x3262d464c4a0524e29262278c41862083102),(83,p 0x19316a2a525025271e48841842082102),(1667,p 0x3262d45494a06922106)] ?_
  decide +kernel

theorem step215366 : Forces 13 101 12 [1,5,4,0,0,3,0,8,11,7,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d4316918b41528e62268c41862083102),(1,p 0x3262d44483986922106),(1,p 0x3262d43c73986922106)] ?_
  decide +kernel

theorem step215367 : Forces 13 101 12 [1,5,4,0,0,3,0,8,0,7,11,2] [] Required := by
  refine priced 9999 [(357,p 0xc98941324e62268c41862083102),(714,p 0xa92941120e61a48841842082102),(1429,p 0x2a4a504473986922106)] ?_
  decide +kernel

theorem step138232 : Forces 13 101 11 [1,5,4,0,0,3,0,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step215362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step215363⟩, step215364⟩, True.intro⟩, step215365⟩, True.intro⟩, step215366⟩, True.intro⟩, step215367⟩, True.intro⟩
  decide +kernel

theorem step77895 : Forces 13 101 10 [1,5,4,0,0,3,0,8,0,7,0,2] [] Required := by
  refine advance 0 3 ?_ step138232
  decide +kernel

theorem step36883 : Forces 13 101 9 [1,5,4,0,0,3,0,8,0,7,0,2] [] Required := by
  refine advance 1 3 ?_ step77895
  decide +kernel

theorem step36884 : Forces 13 101 9 [1,5,4,0,0,3,0,0,8,7,0,2] [] Required := by
  refine priced 33 [(1,p 0x64c5a862d265528e62278c41862083102),(2,p 0x64c5a862d255320e61e68841842082102),(3,p 0xc96b5133c73986922106),(1,p 0x62d64cf1ce61a2108),(1,p 0x62d644f1ce61a2108)] ?_
  decide +kernel

theorem step36885 : Forces 13 101 9 [1,5,4,0,0,3,0,0,0,7,8,2] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

theorem step16482 : Forces 13 101 8 [1,5,4,0,0,3,0,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step36879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36880⟩, step36881⟩, True.intro⟩, step36882⟩, step36883⟩, step36884⟩, True.intro⟩, step36885⟩, True.intro⟩
  decide +kernel

theorem step16483 : Forces 13 101 8 [1,5,4,0,0,3,0,0,0,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step7538 : Forces 13 101 7 [1,5,4,0,0,3,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step16476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step16477⟩, step16478⟩, True.intro⟩, step16479⟩, step16480⟩, step16481⟩, step16482⟩, step16483⟩, True.intro⟩
  decide +kernel

theorem step2981 : Forces 13 101 6 [1,5,4,0,0,3,0,0,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step7538
  decide +kernel

theorem step2982 : Forces 13 101 6 [1,0,4,5,0,3,0,0,0,0,0,2] [] Required := by
  refine priced 10002 [(833,p 0x196595d324e61e314818a3122082),(417,p 0x196554d120e61e314818a3122082),(417,p 0xcb2aa6890730d14a4122082)] ?_
  decide +kernel

theorem step7539 : Forces 13 101 7 [1,0,4,0,5,3,0,0,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965965324e610728f1483162882),(1,p 0x196594d320e60e728d1083122082),(1,p 0x32ca69a239cc14840e1882)] ?_
  decide +kernel

theorem step7540 : Forces 13 101 7 [1,6,4,0,5,3,0,0,0,0,0,2] [] Required := by
  refine priced 10000 [(1111,p 0xcb2caa990730839468a41852082902),(1667,p 0xcaa9a239ce),(555,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step7541 : Forces 13 101 7 [1,0,4,6,5,3,0,0,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6596594c939841ca1ce4162882),(1,p 0x32cb29a641cc1ce5122082),(1,p 0x196534d11ce60e1882)] ?_
  decide +kernel

theorem step7542 : Forces 13 101 7 [1,0,4,0,5,3,6,0,0,0,0,2] [] Required := by
  refine priced 10004 [(667,p 0xcb2cb2520e290612828f1c831a3082),(166,p 0x32caa890838b10830e1882),(167,p 0xcb2aa2420e10840e1882),(167,p 0x65955121070e1882),(166,p 0x1965321080e1882),(167,p 0x1955321080e1882)] ?_
  decide +kernel

theorem step16484 : Forces 13 101 8 [1,0,4,0,5,3,0,6,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f1483162882),(1,p 0xcb2c92941320e60e728d1083122082),(1,p 0x1965325282239cc14840e1882)] ?_
  decide +kernel

theorem step16485 : Forces 13 101 8 [1,7,4,0,5,3,0,6,0,0,0,2] [] Required := by
  refine collision 0 2 4 6 8 ?_
  decide +kernel

theorem step16486 : Forces 13 101 8 [1,0,4,7,5,3,0,6,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x32cb262504c939841ca1ce4162882),(1,p 0x1965925282641cc1ce5122082),(1,p 0xcb299294111ce60e1882)] ?_
  decide +kernel

theorem step16487 : Forces 13 101 8 [1,0,4,0,5,3,7,6,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x19659252812938b1483122082),(1,p 0x19655252812938b14830e1882)] ?_
  decide +kernel

theorem step16488 : Forces 13 101 8 [1,0,4,0,5,3,0,6,7,0,0,2] [] Required := by
  refine priced 9998 [(349,p 0x659314918a41528e612728d18831a3082),(232,p 0x659314918a41528e612728d1883162882),(349,p 0x659314918a41324e610728d1883162882),(465,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step16489 : Forces 13 101 8 [1,0,4,0,5,3,0,6,0,7,0,2] [] Required := by
  refine priced 10004 [(244,p 0x64c5a8c98941528e612728f18831a3082),(244,p 0x64c5a8c98941524e612728f18831a3082),(244,p 0x64c5a8c94941120e610728d14830e1882),(488,p 0x64c5a8b94941120e610728d14830e1882),(1097,p 0x316b0a1082)] ?_
  decide +kernel

theorem step138233 : Forces 13 101 11 [1,0,4,0,5,3,0,6,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step138234 : Forces 13 101 11 [1,10,4,0,5,3,0,6,0,0,7,2] [] Required := by
  refine priced 9997 [(714,p 0x1964c4a0a92730939478e41862083102),(1429,p 0x5494a439ce),(1428,p 0x5294)] ?_
  decide +kernel

theorem step138235 : Forces 13 101 11 [1,0,4,10,5,3,0,6,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step138236 : Forces 13 101 11 [1,0,4,0,5,3,10,6,0,0,7,2] [] Required := by
  refine priced 10000 [(147,p 0x1964c4a0524e25261292911c831a3082),(735,p 0x659252812938d14830e1882),(1030,p 0x32a92940d10830e1882),(735,p 0x25290a1082)] ?_
  decide +kernel

theorem step138237 : Forces 13 101 11 [1,0,4,0,5,3,0,6,10,0,7,2] [] Required := by
  refine priced 9997 [(714,p 0x19314918a41324e612728f1883162882),(357,p 0x19314918a41324e610728d18830e1882),(358,p 0x294a0a1082)] ?_
  decide +kernel

theorem step215368 : Forces 13 101 12 [1,0,4,0,5,3,0,6,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step380494 : Forces 13 101 14 [1,11,4,0,5,3,0,6,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step380495 : Forces 13 101 14 [1,11,4,13,5,3,0,6,0,10,7,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step380496 : Forces 13 101 14 [1,11,4,0,5,3,13,6,0,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step380497 : Forces 13 101 14 [1,11,4,0,5,3,0,6,13,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step308174 : Forces 13 101 13 [1,11,4,0,5,3,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step380494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step380495⟩, True.intro⟩, True.intro⟩, step380496⟩, True.intro⟩, step380497⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215369 : Forces 13 101 12 [1,11,4,0,5,3,0,6,0,10,7,2] [] Required := by
  refine advance 0 2 ?_ step308174
  decide +kernel

theorem step215370 : Forces 13 101 12 [1,0,4,11,5,3,0,6,0,10,7,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step215371 : Forces 13 101 12 [1,0,4,0,5,3,11,6,0,10,7,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step215372 : Forces 13 101 12 [1,0,4,0,5,3,0,6,11,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step138238 : Forces 13 101 11 [1,0,4,0,5,3,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step215368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step215369⟩, True.intro⟩, step215370⟩, True.intro⟩, True.intro⟩, step215371⟩, True.intro⟩, step215372⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77896 : Forces 13 101 10 [1,0,4,0,5,3,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step138233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step138234⟩, True.intro⟩, step138235⟩, True.intro⟩, True.intro⟩, step138236⟩, True.intro⟩, step138237⟩, step138238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36886 : Forces 13 101 9 [1,0,4,0,5,3,0,6,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step77896
  decide +kernel

theorem step16490 : Forces 13 101 8 [1,0,4,0,5,3,0,6,0,0,7,2] [] Required := by
  refine advance 4 6 ?_ step36886
  decide +kernel

theorem step7543 : Forces 13 101 7 [1,0,4,0,5,3,0,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step16484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16485⟩, True.intro⟩, step16486⟩, True.intro⟩, True.intro⟩, step16487⟩, True.intro⟩, step16488⟩, step16489⟩, step16490⟩, True.intro⟩
  decide +kernel

theorem step7544 : Forces 13 101 7 [1,0,4,0,5,3,0,0,6,0,0,2] [] Required := by
  refine priced 10000 [(714,p 0xcb2629265524e612728f18831a3082),(715,p 0x32c94a4933c739839ca10840e1882)] ?_
  decide +kernel

theorem step16491 : Forces 13 101 8 [1,0,4,0,5,3,0,0,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f1483162882),(1,p 0xc98b5194d320e60e728d1083122082),(1,p 0x19316a269a239cc14840e1882)] ?_
  decide +kernel

theorem step16492 : Forces 13 101 8 [1,7,4,0,5,3,0,0,0,6,0,2] [] Required := by
  refine collision 0 2 4 6 8 ?_
  decide +kernel

theorem step16493 : Forces 13 101 8 [1,0,4,7,5,3,0,0,0,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d46594c939841ca1ce4162882),(1,p 0x19316a329a641cc1ce5122082),(1,p 0xc98b5134d11ce60e1882)] ?_
  decide +kernel

theorem step16494 : Forces 13 101 8 [1,0,4,0,5,3,7,0,0,6,0,2] [] Required := by
  refine priced 10006 [(417,p 0x64c5a8cb2620e310614828f1c831e3882),(833,p 0x19316a2a890838b14830e1882),(417,p 0x3262d455121070e1882)] ?_
  decide +kernel

theorem step16495 : Forces 13 101 8 [1,0,4,0,5,3,0,7,0,6,0,2] [] Required := by
  refine priced 10003 [(256,p 0x64c5a8c98941528e612728f1c831a3082),(257,p 0x64c5a8c98941528e612728f18831a3082),(513,p 0x64c5a8c94941120e610728d18830e1882),(256,p 0x19316a12948f1ce60e1882),(897,p 0x316b0a1082)] ?_
  decide +kernel

theorem step16496 : Forces 13 101 8 [1,0,4,0,5,3,0,0,7,6,0,2] [] Required := by
  refine priced 9998 [(561,p 0x64c5a862d265528e612728f1c831a3082),(51,p 0x64c5a862d265528e612728d1883162882),(26,p 0x64c5a862d25511ce60e728b10830e1882),(510,p 0x64c5a862d24cf1ce60e728b10830e1882),(25,p 0x19316a18b4933c739839ca10840e1882),(434,p 0xc98b5131ce70e1882)] ?_
  decide +kernel

theorem step16497 : Forces 13 101 8 [1,0,4,0,5,3,0,0,0,6,7,2] [] Required := by
  refine priced 10002 [(299,p 0x1965320e610728d1883122082),(671,p 0x1955120e610728d1883122082),(448,p 0x1955120e610728d14830e1882),(597,p 0x1344f1ce60e1882)] ?_
  decide +kernel

theorem step7545 : Forces 13 101 7 [1,0,4,0,5,3,0,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step16491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16492⟩, True.intro⟩, step16493⟩, True.intro⟩, True.intro⟩, step16494⟩, step16495⟩, step16496⟩, True.intro⟩, step16497⟩, True.intro⟩
  decide +kernel

theorem step7546 : Forces 13 101 7 [1,0,4,0,5,3,0,0,0,0,6,2] [] Required := by
  refine collision 4 6 10 12 8 ?_
  decide +kernel

theorem step2983 : Forces 13 101 6 [1,0,4,0,5,3,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step7539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7540⟩, True.intro⟩, step7541⟩, True.intro⟩, True.intro⟩, step7542⟩, step7543⟩, step7544⟩, step7545⟩, step7546⟩, True.intro⟩
  decide +kernel

theorem step7547 : Forces 13 101 7 [1,0,4,0,0,3,5,0,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965964941c4a0c44f1483162882),(1,p 0x196594c941c420c3cd1083122082),(1,p 0x32ca6990838d14840e1882)] ?_
  decide +kernel

theorem step7548 : Forces 13 101 7 [1,6,4,0,0,3,5,0,0,0,0,2] [] Required := by
  refine priced 2 [(1,p 0x1955344841c6922106),(1,p 0x2a4a52)] ?_
  decide +kernel

theorem step7549 : Forces 13 101 7 [1,0,4,6,0,3,5,0,0,0,0,2] [] Required := by
  refine priced 9996 [(225,p 0xcb2cb2620e310626414820a31e3882),(41,p 0xcb2ca64a0e21061e394818a3122082),(902,p 0x659653250710830f18a4122082),(41,p 0x659553250710830f18a4122082),(225,p 0x6594d1210710830d14a40e1882),(123,p 0x1955321080e1882)] ?_
  decide +kernel

theorem step7550 : Forces 13 101 7 [1,0,4,0,6,3,5,0,0,0,0,2] [] Required := by
  refine priced 10004 [(667,p 0xcb2cb2520e290612828f1c831a3082),(166,p 0x32caa890838b10830e1882),(167,p 0xcb2aa2420e10840e1882),(167,p 0x65955121070e1882),(166,p 0x1965321080e1882),(167,p 0x1955321080e1882)] ?_
  decide +kernel

theorem step7551 : Forces 13 101 7 [1,0,4,0,0,3,5,6,0,0,0,2] [] Required := by
  refine priced 10000 [(497,p 0xcb2c98940c49c624c45120831a3082),(45,p 0xcb2c98940b49c524c44f1c83122082),(136,p 0x32ca64a5034b10830e1882),(135,p 0xcb2992940d14840e1882),(136,p 0x32c92948b10840e1882),(647,p 0x32a92948b10840e1882),(136,p 0xcaa4a5210840e1882)] ?_
  decide +kernel

theorem step16498 : Forces 13 101 8 [1,0,4,0,0,3,5,0,6,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f1483162882),(1,p 0xcb262924c941c420c3cd1083122082),(1,p 0x64c528990838d14840e1882)] ?_
  decide +kernel

theorem step16499 : Forces 13 101 8 [1,7,4,0,0,3,5,0,6,0,0,2] [] Required := by
  refine collision 0 2 5 7 8 ?_
  decide +kernel

theorem step16500 : Forces 13 101 8 [1,0,4,7,0,3,5,0,6,0,0,2] [] Required := by
  refine priced 10002 [(502,p 0x65931492a4a0e25061e39481ca3122082),(114,p 0x32c98a493250712830f18a4122082),(937,p 0x32c98a493250710830f18a4122082),(114,p 0x3252944c941c420c18a5122082),(68,p 0x19294a26420e),(114,p 0x316b26420e),(46,p 0x62d6)] ?_
  decide +kernel

theorem step16501 : Forces 13 101 8 [1,0,4,0,7,3,5,0,6,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x65931492e520e250612828f1c83162882),(1,p 0x32c98a493250710830b14830e1882),(1,p 0x19294a0e1882)] ?_
  decide +kernel

theorem step16502 : Forces 13 101 8 [1,0,4,0,0,3,5,7,6,0,0,2] [] Required := by
  refine priced 10002 [(411,p 0x32c98a48c520528e44d1883162882),(222,p 0x1964c524629044d1883162882),(126,p 0x1964c5245a9044d1483162882),(159,p 0x1964b524529044b1483162882),(601,p 0x32629434910830e1882),(32,p 0x3262942c910830e1882),(31,p 0x32529414a50e1882),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step16503 : Forces 13 101 8 [1,0,4,0,0,3,5,0,6,7,0,2] [] Required := by
  refine priced 100 [(4,p 0x64c5a862d254a41c4a0c44d1883122082),(7,p 0x64c5a862d254941c4a0c3cd1883122082),(5,p 0x3262d4316926420e3c910830e1882),(2,p 0x18b58d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step138239 : Forces 13 101 11 [1,0,4,0,0,3,5,0,6,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step308175 : Forces 13 101 13 [1,10,4,0,0,3,5,0,6,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step308176 : Forces 13 101 13 [1,10,4,12,0,3,5,0,6,0,7,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step308177 : Forces 13 101 13 [1,10,4,0,12,3,5,0,6,0,7,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step308178 : Forces 13 101 13 [1,10,4,0,0,3,5,12,6,0,7,2] [] Required := by
  refine priced 10001 [(909,p 0x1931492268a41842082102),(455,p 0x1931491e68841842082102),(454,p 0x64a5247922106)] ?_
  decide +kernel

theorem step308179 : Forces 13 101 13 [1,10,4,0,0,3,5,0,6,12,7,2] [] Required := by
  refine priced 10000 [(1111,p 0x264a0e25061e68a41842082102),(741,p 0x99083884187922106),(370,p 0x84207922106)] ?_
  decide +kernel

theorem step215373 : Forces 13 101 12 [1,10,4,0,0,3,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step308175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step308176⟩, step308177⟩, True.intro⟩, True.intro⟩, step308178⟩, True.intro⟩, step308179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138240 : Forces 13 101 11 [1,10,4,0,0,3,5,0,6,0,7,2] [] Required := by
  refine advance 0 2 ?_ step215373
  decide +kernel

theorem step138241 : Forces 13 101 11 [1,0,4,10,0,3,5,0,6,0,7,2] [] Required := by
  refine priced 33 [(1,p 0x1931492a4a0e25062239481ca3122082),(2,p 0x1931492a4a0e25061e314814a3122082),(1,p 0x193149264a0e25061e314814a3122082),(1,p 0xc98a493250710830f18a4122082)] ?_
  decide +kernel

theorem step138242 : Forces 13 101 11 [1,0,4,0,10,3,5,0,6,0,7,2] [] Required := by
  refine priced 10000 [(370,p 0x19314932620e31061482911c831e3882),(371,p 0x1931492a4a0e250610828f1c83122082),(1481,p 0x294a0a1082)] ?_
  decide +kernel

theorem step138243 : Forces 13 101 11 [1,0,4,0,0,3,5,10,6,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x3262923cb1483122082),(1,p 0x3252923cb14830e1882)] ?_
  decide +kernel

theorem step138244 : Forces 13 101 11 [1,0,4,0,0,3,5,0,6,10,7,2] [] Required := by
  refine priced 50 [(2,p 0x54941c4a0c3cf1883122082),(3,p 0x4c941c420c3cd1083122082),(1,p 0x4c941c420c3cb10830e1882),(3,p 0x4c841c420c3cb10830e1882),(1,p 0x4c841c420c3c910830e1882)] ?_
  decide +kernel

theorem step77897 : Forces 13 101 10 [1,0,4,0,0,3,5,0,6,0,7,2] [] Required := by
  refine splitGap ?_ step138239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step138240⟩, True.intro⟩, step138241⟩, step138242⟩, True.intro⟩, True.intro⟩, step138243⟩, True.intro⟩, step138244⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36887 : Forces 13 101 9 [1,0,4,0,0,3,5,0,6,0,7,2] [] Required := by
  refine advance 10 12 ?_ step77897
  decide +kernel

theorem step16504 : Forces 13 101 8 [1,0,4,0,0,3,5,0,6,0,7,2] [] Required := by
  refine advance 5 7 ?_ step36887
  decide +kernel

theorem step7552 : Forces 13 101 7 [1,0,4,0,0,3,5,0,6,0,0,2] [] Required := by
  refine splitGap ?_ step16498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16499⟩, True.intro⟩, step16500⟩, step16501⟩, True.intro⟩, True.intro⟩, step16502⟩, True.intro⟩, step16503⟩, step16504⟩, True.intro⟩
  decide +kernel

theorem step7553 : Forces 13 101 7 [1,0,4,0,0,3,5,0,0,6,0,2] [] Required := by
  refine priced 20 [(1,p 0xc98b51954a41c4a0c3cf1883122082),(1,p 0xc98b51954941c420c3cd1483122082),(2,p 0xc98b51544841c420c3c910830e1882)] ?_
  decide +kernel

theorem step7554 : Forces 13 101 7 [1,0,4,0,0,3,5,0,0,0,6,2] [] Required := by
  refine collision 5 7 10 12 8 ?_
  decide +kernel

theorem step2984 : Forces 13 101 6 [1,0,4,0,0,3,5,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step7547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7548⟩, True.intro⟩, step7549⟩, step7550⟩, True.intro⟩, True.intro⟩, step7551⟩, step7552⟩, step7553⟩, step7554⟩, True.intro⟩
  decide +kernel

end Pure13L101
