import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7571 : Forces 13 101 7 [1,0,4,0,0,3,0,0,0,5,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32ca649cc44f1483162882),(1,p 0x19316a329a641cc3cd1083122082),(1,p 0x64c5a89a688e730d14840e1882)] ?_
  decide +kernel

theorem step36918 : Forces 13 101 9 [1,6,4,0,0,3,0,0,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62278a41852082902),(1,p 0xc98b5194d320e61e68841842082102),(1,p 0xc98b5134d11ce61a2908)] ?_
  decide +kernel

theorem step36919 : Forces 13 101 9 [1,6,4,8,0,3,0,0,0,5,0,2] [] Required := by
  refine priced 10000 [(156,p 0x64c5a8caa990730f18a40c51862883142),(625,p 0xc98b51955320e61e3148),(157,p 0xc98b51955120e61e3148),(312,p 0xc98b51555120e61a3148),(625,p 0xc98b5154d120e61a3148),(156,p 0xc98b5154d11ce61a3148)] ?_
  decide +kernel

theorem step36920 : Forces 13 101 9 [1,6,4,0,8,3,0,0,0,5,0,2] [] Required := by
  refine collision 0 3 4 6 11 ?_
  decide +kernel

theorem step36921 : Forces 13 101 9 [1,6,4,0,0,3,8,0,0,5,0,2] [] Required := by
  refine collision 0 3 5 7 11 ?_
  decide +kernel

theorem step77942 : Forces 13 101 10 [1,6,4,0,0,3,0,8,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step77943 : Forces 13 101 10 [1,6,4,9,0,3,0,8,0,5,0,2] [] Required := by
  refine priced 10001 [(49,p 0x3262d464c4a0a94731120a40e51862883142),(392,p 0xc98b51529282641cc3462902946),(883,p 0x64c5a8a94941320e61a3148),(392,p 0x64c5a8a9494111ce61a3148),(343,p 0x64c5a899294111ce61a2948),(392,p 0x64c5a8992940f1ce61a2948)] ?_
  decide +kernel

theorem step380498 : Forces 13 101 14 [1,6,4,0,9,3,0,8,0,5,0,2] [13] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step380499 : Forces 13 101 14 [1,6,4,13,9,3,0,8,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step380500 : Forces 13 101 14 [1,6,4,0,9,3,13,8,0,5,0,2] [] Required := by
  refine priced 16 [(1,p 0x19316a326250292714930949478e41862083102),(1,p 0xc98b5152528122106)] ?_
  decide +kernel

theorem step380501 : Forces 13 101 14 [1,6,4,0,9,3,0,8,13,5,0,2] [] Required := by
  refine priced 13 [(1,p 0x19316a18b48c5a0a94730839478c41862083102)] ?_
  decide +kernel

theorem step420162 : Forces 13 101 15 [1,6,4,0,9,3,0,8,0,5,13,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step420163 : Forces 13 101 15 [1,6,4,14,9,3,0,8,0,5,13,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step447105 : Forces 13 101 17 [1,6,4,0,9,3,14,8,0,5,13,2] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step447106 : Forces 13 101 17 [1,6,4,16,9,3,14,8,0,5,13,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step447107 : Forces 13 101 17 [1,6,4,0,9,3,14,8,16,5,13,2] [] Required := by
  refine collision 4 8 8 11 34 ?_
  decide +kernel

theorem step439316 : Forces 13 101 16 [1,6,4,0,9,3,14,8,0,5,13,2] [] Required := by
  refine splitGap ?_ step447105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447106⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447107⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420164 : Forces 13 101 15 [1,6,4,0,9,3,14,8,0,5,13,2] [] Required := by
  refine advance 10 12 ?_ step439316
  decide +kernel

theorem step420165 : Forces 13 101 15 [1,6,4,0,9,3,0,8,14,5,13,2] [] Required := by
  refine priced 9998 [(769,p 0xa94730839478c41862083102),(1539,p 0x39ce)] ?_
  decide +kernel

theorem step380502 : Forces 13 101 14 [1,6,4,0,9,3,0,8,0,5,13,2] [] Required := by
  refine splitGap ?_ step420162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420163⟩, True.intro⟩, True.intro⟩, step420164⟩, True.intro⟩, step420165⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308180 : Forces 13 101 13 [1,6,4,0,9,3,0,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step380498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step380499⟩, True.intro⟩, True.intro⟩, step380500⟩, True.intro⟩, step380501⟩, True.intro⟩, step380502⟩, True.intro⟩
  decide +kernel

theorem step215394 : Forces 13 101 12 [1,6,4,0,9,3,0,8,0,5,0,2] [] Required := by
  refine advance 4 6 ?_ step308180
  decide +kernel

theorem step138259 : Forces 13 101 11 [1,6,4,0,9,3,0,8,0,5,0,2] [] Required := by
  refine advance 0 3 ?_ step215394
  decide +kernel

theorem step77944 : Forces 13 101 10 [1,6,4,0,9,3,0,8,0,5,0,2] [] Required := by
  refine advance 1 3 ?_ step138259
  decide +kernel

theorem step77945 : Forces 13 101 10 [1,6,4,0,0,3,9,8,0,5,0,2] [] Required := by
  refine priced 10001 [(183,p 0x3262d464c4a0524e29262689041872083902),(549,p 0x19316a2a525025271e68841842082102),(61,p 0x19316a2a525025271e48841842082102),(548,p 0xc98b51525281e48841842082102),(976,p 0xc98b51525281a2108)] ?_
  decide +kernel

theorem step77946 : Forces 13 101 10 [1,6,4,0,0,3,0,8,9,5,0,2] [] Required := by
  refine priced 40 [(2,p 0x3262d4316918b41528e62268c41862083102),(2,p 0x19316a18b49320e61e68841842082102),(1,p 0x3262d44473986922106),(1,p 0xc98b5111ce61a2108),(1,p 0xc98b50f1ce61a2108)] ?_
  decide +kernel

theorem step77947 : Forces 13 101 10 [1,6,4,0,0,3,0,8,0,5,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step36922 : Forces 13 101 9 [1,6,4,0,0,3,0,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step77942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77943⟩, step77944⟩, True.intro⟩, step77945⟩, True.intro⟩, step77946⟩, True.intro⟩, step77947⟩, True.intro⟩
  decide +kernel

theorem step36923 : Forces 13 101 9 [1,6,4,0,0,3,0,0,8,5,0,2] [] Required := by
  refine priced 33 [(1,p 0x64c5a862d265528e62278c41862083102),(2,p 0x64c5a862d255320e61e68841842082102),(3,p 0xc96b5133c73986922106),(1,p 0x62d64cf1ce61a2108),(1,p 0x62d644f1ce61a2108)] ?_
  decide +kernel

theorem step36924 : Forces 13 101 9 [1,6,4,0,0,3,0,0,0,5,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step16548 : Forces 13 101 8 [1,6,4,0,0,3,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step36918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step36919⟩, step36920⟩, True.intro⟩, step36921⟩, step36922⟩, step36923⟩, True.intro⟩, step36924⟩, True.intro⟩
  decide +kernel

theorem step7572 : Forces 13 101 7 [1,6,4,0,0,3,0,0,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step16548
  decide +kernel

theorem step7573 : Forces 13 101 7 [1,0,4,6,0,3,0,0,0,5,0,2] [] Required := by
  refine priced 10002 [(27,p 0xc98b51965930e622414820a31a3082),(245,p 0xc98b51965528e62241481ca31a3082),(27,p 0xc98b51965528e62241481ca3162882),(924,p 0xc98b51955120e61a314818a3122082),(380,p 0xc98b51545120e60e1882),(218,p 0xc5ac89e39cc)] ?_
  decide +kernel

theorem step16549 : Forces 13 101 8 [1,0,4,0,6,3,0,0,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f1483162882),(1,p 0xc98b5194d320e60e728d1083122082),(1,p 0x19316a269a239cc14840e1882)] ?_
  decide +kernel

theorem step16550 : Forces 13 101 8 [1,7,4,0,6,3,0,0,0,5,0,2] [] Required := by
  refine priced 10000 [(645,p 0x64c5a8cb2a92730939478c41862083102),(161,p 0x64c5a8caa890730839468c41852082902),(646,p 0x19316a2a89e39cc),(645,p 0x316b2239ce)] ?_
  decide +kernel

theorem step16551 : Forces 13 101 8 [1,0,4,7,6,3,0,0,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d46594c939841ca1ce4162882),(1,p 0x19316a329a641cc1ce5122082),(1,p 0xc98b5134d11ce60e1882)] ?_
  decide +kernel

theorem step16552 : Forces 13 101 8 [1,0,4,0,6,3,7,0,0,5,0,2] [] Required := by
  refine priced 10006 [(417,p 0x64c5a8cb2620e310614828f1c831e3882),(833,p 0x19316a2a890838b14830e1882),(417,p 0x3262d455121070e1882)] ?_
  decide +kernel

theorem step36925 : Forces 13 101 9 [1,0,4,0,6,3,0,7,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step36926 : Forces 13 101 9 [1,8,4,0,6,3,0,7,0,5,0,2] [] Required := by
  refine collision 0 2 4 6 9 ?_
  decide +kernel

theorem step36927 : Forces 13 101 9 [1,0,4,8,6,3,0,7,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step36928 : Forces 13 101 9 [1,0,4,0,6,3,8,7,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step36929 : Forces 13 101 9 [1,0,4,0,6,3,0,7,8,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step36930 : Forces 13 101 9 [1,0,4,0,6,3,0,7,0,5,8,2] [] Required := by
  refine priced 10002 [(385,p 0xc94941120e610728d1883122082),(1153,p 0xc94941120e610728d18830e1882),(770,p 0x4a521ce70e1882)] ?_
  decide +kernel

theorem step16553 : Forces 13 101 8 [1,0,4,0,6,3,0,7,0,5,0,2] [] Required := by
  refine splitGap ?_ step36925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36926⟩, True.intro⟩, step36927⟩, True.intro⟩, True.intro⟩, step36928⟩, True.intro⟩, step36929⟩, True.intro⟩, step36930⟩, True.intro⟩
  decide +kernel

theorem step16554 : Forces 13 101 8 [1,0,4,0,6,3,0,0,7,5,0,2] [] Required := by
  refine priced 9998 [(561,p 0x64c5a862d265528e612728f1c831a3082),(51,p 0x64c5a862d265528e612728d1883162882),(26,p 0x64c5a862d25511ce60e728b10830e1882),(510,p 0x64c5a862d24cf1ce60e728b10830e1882),(25,p 0x19316a18b4933c739839ca10840e1882),(434,p 0xc98b5131ce70e1882)] ?_
  decide +kernel

theorem step16555 : Forces 13 101 8 [1,0,4,0,6,3,0,0,0,5,7,2] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step7574 : Forces 13 101 7 [1,0,4,0,6,3,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step16549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16550⟩, True.intro⟩, step16551⟩, True.intro⟩, True.intro⟩, step16552⟩, step16553⟩, step16554⟩, True.intro⟩, step16555⟩, True.intro⟩
  decide +kernel

theorem step7575 : Forces 13 101 7 [1,0,4,0,0,3,6,0,0,5,0,2] [] Required := by
  refine priced 20 [(1,p 0xc98b51954a41c4a0c3cf1883122082),(1,p 0xc98b51954941c420c3cd1483122082),(2,p 0xc98b51544841c420c3c910830e1882)] ?_
  decide +kernel

theorem step16556 : Forces 13 101 8 [1,0,4,0,0,3,0,6,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f1483162882),(1,p 0xc98b51925282641cc3cd1083122082),(1,p 0x3262d44c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step77948 : Forces 13 101 10 [1,7,4,0,0,3,0,6,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step77949 : Forces 13 101 10 [1,7,4,9,0,3,0,6,0,5,0,2] [] Required := by
  refine priced 10001 [(49,p 0x3262d464c4a0a94731120a40e51862883142),(392,p 0xc98b51529282641cc3462902946),(883,p 0x64c5a8a94941320e61a3148),(392,p 0x64c5a8a9494111ce61a3148),(343,p 0x64c5a899294111ce61a2948),(392,p 0x64c5a8992940f1ce61a2948)] ?_
  decide +kernel

theorem step77950 : Forces 13 101 10 [1,7,4,0,9,3,0,6,0,5,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step77951 : Forces 13 101 10 [1,7,4,0,0,3,9,6,0,5,0,2] [] Required := by
  refine collision 0 3 5 7 12 ?_
  decide +kernel

theorem step77952 : Forces 13 101 10 [1,7,4,0,0,3,0,6,9,5,0,2] [] Required := by
  refine priced 40 [(2,p 0x3262d4316918b41528e62268c41862083102),(2,p 0x19316a18b49320e61e68841842082102),(1,p 0x3262d44473986922106),(1,p 0xc98b5111ce61a2108),(1,p 0xc98b50f1ce61a2108)] ?_
  decide +kernel

theorem step77953 : Forces 13 101 10 [1,7,4,0,0,3,0,6,0,5,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step36931 : Forces 13 101 9 [1,7,4,0,0,3,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step77948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step77949⟩, step77950⟩, True.intro⟩, step77951⟩, True.intro⟩, step77952⟩, True.intro⟩, step77953⟩, True.intro⟩
  decide +kernel

theorem step16557 : Forces 13 101 8 [1,7,4,0,0,3,0,6,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step36931
  decide +kernel

theorem step16558 : Forces 13 101 8 [1,0,4,7,0,3,0,6,0,5,0,2] [] Required := by
  refine priced 10002 [(476,p 0x64c5a8c98941528e622394818a3122082),(147,p 0x64c5a8c96941120e61a314818a3122082),(128,p 0x64c5a8a94941120e61a314814a3122082),(787,p 0x64c5a8a92941120e61a314814a3122082),(129,p 0xc98b51525282241cc18a5122082)] ?_
  decide +kernel

theorem step36932 : Forces 13 101 9 [1,0,4,0,7,3,0,6,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f1483162882),(1,p 0x64c5a8c92941320e60e728d1083122082),(1,p 0xc98b51325282239cc14840e1882)] ?_
  decide +kernel

theorem step215395 : Forces 13 101 12 [1,8,4,0,7,3,0,6,0,5,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step215396 : Forces 13 101 12 [1,8,4,11,7,3,0,6,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step215397 : Forces 13 101 12 [1,8,4,0,7,3,11,6,0,5,0,2] [] Required := by
  refine priced 10001 [(83,p 0x19316a326250292714930949489041872083902),(209,p 0xc98b519312814938a49889041872083902),(83,p 0xc98b519312814938a49878c41862083102),(83,p 0x64c5a8a94940949c48841842082102),(1667,p 0xc98b5152528122106)] ?_
  decide +kernel

theorem step215398 : Forces 13 101 12 [1,8,4,0,7,3,0,6,11,5,0,2] [] Required := by
  refine priced 16 [(1,p 0x19316a18b48c5a0a94730839468c41862083102),(1,p 0xc98b51120e6122106),(1,p 0xc98b50f1ce6122106)] ?_
  decide +kernel

theorem step215399 : Forces 13 101 12 [1,8,4,0,7,3,0,6,0,5,11,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step138260 : Forces 13 101 11 [1,8,4,0,7,3,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step215395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step215396⟩, True.intro⟩, True.intro⟩, step215397⟩, True.intro⟩, step215398⟩, True.intro⟩, step215399⟩, True.intro⟩
  decide +kernel

theorem step77954 : Forces 13 101 10 [1,8,4,0,7,3,0,6,0,5,0,2] [] Required := by
  refine advance 4 6 ?_ step138260
  decide +kernel

theorem step36933 : Forces 13 101 9 [1,8,4,0,7,3,0,6,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step77954
  decide +kernel

theorem step36934 : Forces 13 101 9 [1,0,4,8,7,3,0,6,0,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a3262504c939841ca1ce4162882),(1,p 0xc98b51925282641cc1ce5122082),(1,p 0x64c5a899294111ce60e1882)] ?_
  decide +kernel

theorem step36935 : Forces 13 101 9 [1,0,4,0,7,3,8,6,0,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step36936 : Forces 13 101 9 [1,0,4,0,7,3,0,6,8,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d4316918b41728e612729120831a3082),(104,p 0x3262d4316918b41728e612728f1c831a3082),(48,p 0x3262d4316918b41728e610728f1c831a3082),(19,p 0x3262d4316918b41720e610728f1c83162882),(200,p 0x3262d4316918b41720e610728d1883162882),(200,p 0x3262d4316918b41520e610728d1883162882),(19,p 0x3262d4316916b41520e610728d1883162882),(19,p 0x3262d4316916b41120e60e728d1483162882),(57,p 0x3262d4316916b41120e60e728b1483122082),(38,p 0x19316a18b49120e60e728b1483122082),(19,p 0x64c5a8890730b1483122082),(915,p 0x64c5a888e730910830e1882)] ?_
  decide +kernel

theorem step36937 : Forces 13 101 9 [1,0,4,0,7,3,0,6,0,5,8,2] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step16559 : Forces 13 101 8 [1,0,4,0,7,3,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step36932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36933⟩, True.intro⟩, step36934⟩, True.intro⟩, True.intro⟩, step36935⟩, True.intro⟩, step36936⟩, True.intro⟩, step36937⟩, True.intro⟩
  decide +kernel

theorem step16560 : Forces 13 101 8 [1,0,4,0,0,3,7,6,0,5,0,2] [] Required := by
  refine priced 10005 [(323,p 0x64c5a8c98940c49c624c55120831e3882),(161,p 0x64c5a8c98940a49c524c44f1883162882),(564,p 0x19316a2a525034910830e1882),(646,p 0x3262d42c910830e1882)] ?_
  decide +kernel

theorem step16561 : Forces 13 101 8 [1,0,4,0,0,3,0,6,7,5,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a862d231682e51cc4d120831a3082),(104,p 0x64c5a862d231682e51cc4cf1c831a3082),(48,p 0x64c5a862d231682e51cc44f1c831a3082),(19,p 0x64c5a862d231682e41cc44f1c83162882),(200,p 0x64c5a862d231682e41cc44d1883162882),(200,p 0x64c5a862d231682a41cc44d1883162882),(19,p 0x64c5a862d22d682a41cc44d1883162882),(19,p 0x64c5a862d22d682241cc3cd1483162882),(57,p 0x64c5a862d22d682241cc3cb1483122082),(38,p 0x3262d431692241cc3cb1483122082),(19,p 0x19316a2241cc34b1483122082),(915,p 0x19316a2239cc34910830e1882)] ?_
  decide +kernel

theorem step36938 : Forces 13 101 9 [1,0,4,0,0,3,0,6,0,5,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step36939 : Forces 13 101 9 [1,8,4,0,0,3,0,6,0,5,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step36940 : Forces 13 101 9 [1,0,4,8,0,3,0,6,0,5,7,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step138261 : Forces 13 101 11 [1,0,4,0,8,3,0,6,0,5,7,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step138262 : Forces 13 101 11 [1,10,4,0,8,3,0,6,0,5,7,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step138263 : Forces 13 101 11 [1,0,4,10,8,3,0,6,0,5,7,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step138264 : Forces 13 101 11 [1,0,4,0,8,3,10,6,0,5,7,2] [] Required := by
  refine priced 10002 [(1667,p 0xc94940d14830e1882),(1666,p 0x10840a1082)] ?_
  decide +kernel

theorem step138265 : Forces 13 101 11 [1,0,4,0,8,3,0,6,10,5,7,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step77955 : Forces 13 101 10 [1,0,4,0,8,3,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step138261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step138262⟩, True.intro⟩, step138263⟩, True.intro⟩, True.intro⟩, step138264⟩, True.intro⟩, step138265⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step36941 : Forces 13 101 9 [1,0,4,0,8,3,0,6,0,5,7,2] [] Required := by
  refine advance 10 12 ?_ step77955
  decide +kernel

theorem step36942 : Forces 13 101 9 [1,0,4,0,0,3,8,6,0,5,7,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step36943 : Forces 13 101 9 [1,0,4,0,0,3,0,6,8,5,7,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step16562 : Forces 13 101 8 [1,0,4,0,0,3,0,6,0,5,7,2] [] Required := by
  refine splitGap ?_ step36938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step36939⟩, True.intro⟩, step36940⟩, step36941⟩, True.intro⟩, step36942⟩, True.intro⟩, step36943⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7576 : Forces 13 101 7 [1,0,4,0,0,3,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step16556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16557⟩, True.intro⟩, step16558⟩, step16559⟩, True.intro⟩, step16560⟩, True.intro⟩, step16561⟩, True.intro⟩, step16562⟩, True.intro⟩
  decide +kernel

theorem step7577 : Forces 13 101 7 [1,0,4,0,0,3,0,0,6,5,0,2] [] Required := by
  refine priced 10001 [(137,p 0xc98b50c5a4cae51cc54f1c831a3082),(411,p 0xc98b50c5a4aaa49cc44d1883122082),(342,p 0xc98b50c5a4aa641cc3cd1883122082),(69,p 0xc98b50c5a4aa239cc3c910830e1882),(959,p 0x64c5a899e39cc34910830e1882)] ?_
  decide +kernel

theorem step16563 : Forces 13 101 8 [1,0,4,0,0,3,0,0,0,5,6,2] [7] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f1483162882),(1,p 0x329a641cc3cd1083122082),(1,p 0x9a688e730d14840e1882)] ?_
  decide +kernel

theorem step16564 : Forces 13 101 8 [1,7,4,0,0,3,0,0,0,5,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step16565 : Forces 13 101 8 [1,0,4,7,0,3,0,0,0,5,6,2] [] Required := by
  refine collision 2 4 9 11 11 ?_
  decide +kernel

theorem step16566 : Forces 13 101 8 [1,0,4,0,7,3,0,0,0,5,6,2] [] Required := by
  refine priced 10002 [(299,p 0x1965320e610728d1883122082),(671,p 0x1955120e610728d1883122082),(448,p 0x1955120e610728d14830e1882),(597,p 0x1344f1ce60e1882)] ?_
  decide +kernel

theorem step16567 : Forces 13 101 8 [1,0,4,0,0,3,7,0,0,5,6,2] [] Required := by
  refine priced 10 [(1,p 0x1954941c4a0c3cd1883122082),(1,p 0x1544841c420c3c910830e1882)] ?_
  decide +kernel

theorem step77956 : Forces 13 101 10 [1,0,4,0,0,3,0,7,0,5,6,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step77957 : Forces 13 101 10 [1,9,4,0,0,3,0,7,0,5,6,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step77958 : Forces 13 101 10 [1,0,4,9,0,3,0,7,0,5,6,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step138266 : Forces 13 101 11 [1,0,4,0,9,3,0,7,0,5,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step138267 : Forces 13 101 11 [1,10,4,0,9,3,0,7,0,5,6,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step138268 : Forces 13 101 11 [1,0,4,10,9,3,0,7,0,5,6,2] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step138269 : Forces 13 101 11 [1,0,4,0,9,3,10,7,0,5,6,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step138270 : Forces 13 101 11 [1,0,4,0,9,3,0,7,10,5,6,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step77959 : Forces 13 101 10 [1,0,4,0,9,3,0,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step138266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step138267⟩, True.intro⟩, step138268⟩, True.intro⟩, True.intro⟩, step138269⟩, True.intro⟩, step138270⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77960 : Forces 13 101 10 [1,0,4,0,0,3,9,7,0,5,6,2] [] Required := by
  refine priced 3335 [(139,p 0xc98940c49c624c4d120831a3082),(486,p 0x264a5034910830e1882)] ?_
  decide +kernel

theorem step77961 : Forces 13 101 10 [1,0,4,0,0,3,0,7,9,5,6,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step36944 : Forces 13 101 9 [1,0,4,0,0,3,0,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step77956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step77957⟩, True.intro⟩, step77958⟩, step77959⟩, True.intro⟩, step77960⟩, True.intro⟩, step77961⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16568 : Forces 13 101 8 [1,0,4,0,0,3,0,7,0,5,6,2] [] Required := by
  refine advance 10 12 ?_ step36944
  decide +kernel

theorem step16569 : Forces 13 101 8 [1,0,4,0,0,3,0,0,7,5,6,2] [] Required := by
  refine priced 10001 [(463,p 0xca649cc3cd1883122082),(93,p 0xaa641cc3cd1883122082),(463,p 0xaa641cc3cd18830e1882),(92,p 0xa9e39cc3cd18830e1882),(1111,p 0x99e39cc34910830e1882)] ?_
  decide +kernel

theorem step7578 : Forces 13 101 7 [1,0,4,0,0,3,0,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step16563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16564⟩, True.intro⟩, step16565⟩, step16566⟩, True.intro⟩, step16567⟩, step16568⟩, step16569⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2987 : Forces 13 101 6 [1,0,4,0,0,3,0,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step7571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7572⟩, True.intro⟩, step7573⟩, step7574⟩, True.intro⟩, step7575⟩, step7576⟩, step7577⟩, True.intro⟩, step7578⟩, True.intro⟩
  decide +kernel

theorem step7579 : Forces 13 101 7 [1,0,4,0,0,3,0,0,0,0,5,2] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f1483162882),(1,p 0xcb29a641cc3cd1083122082),(1,p 0x329a688e730d14840e1882)] ?_
  decide +kernel

theorem step7580 : Forces 13 101 7 [1,6,4,0,0,3,0,0,0,0,5,2] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step7581 : Forces 13 101 7 [1,0,4,6,0,3,0,0,0,0,5,2] [] Required := by
  refine priced 10002 [(455,p 0x6595d324e61e394818a3122082),(454,p 0x6594d324e61e314818a3122082),(455,p 0x6574d120e61a314814a3122082),(303,p 0x32aa6890730d14a4122082),(151,p 0x294a2239ce),(455,p 0x4210)] ?_
  decide +kernel

end Pure13L101
