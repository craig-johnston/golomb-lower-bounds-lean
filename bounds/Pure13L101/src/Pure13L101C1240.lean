import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37255 : Forces 13 101 9 [1,5,0,7,0,3,0,0,4,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e62239482c518828c2),(1,p 0xcb262924d320e61e314824418820c2),(1,p 0x3262944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step37256 : Forces 13 101 9 [1,5,8,7,0,3,0,0,4,0,0,2] [] Required := by
  refine priced 2 [(1,p 0x32a94a4933c7398314a)] ?_
  decide +kernel

theorem step37257 : Forces 13 101 9 [1,5,0,7,8,3,0,0,4,0,0,2] [] Required := by
  refine priced 9999 [(417,p 0x659314932a94730939441c834618830c2),(416,p 0x659314932992730839439c834618830c2),(834,p 0x64a52839ce),(833,p 0x325294)] ?_
  decide +kernel

theorem step37258 : Forces 13 101 9 [1,5,0,7,0,3,8,0,4,0,0,2] [] Required := by
  refine priced 13 [(1,p 0x65931492a4a0e25061e39482c418820c2),(1,p 0x6593149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step37259 : Forces 13 101 9 [1,5,0,7,0,3,0,8,4,0,0,2] [] Required := by
  refine priced 10000 [(357,p 0x659314918a41528e626414834618830c2),(143,p 0x659314918a41524e622394834618830c2),(71,p 0x659314918a41324e61e314834418820c2),(572,p 0x659314914a41324e61a314824418820c2)] ?_
  decide +kernel

theorem step78538 : Forces 13 101 10 [1,5,0,7,0,3,0,0,4,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62239482c518828c2),(1,p 0x64c5a862d24d320e61e314824418820c2),(1,p 0x3262d44d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step78539 : Forces 13 101 10 [1,5,9,7,0,3,0,0,4,8,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b50c5a4aa649cc3c62903146),(1,p 0x3262d44d11ce61a2948)] ?_
  decide +kernel

theorem step78540 : Forces 13 101 10 [1,5,0,7,9,3,0,0,4,8,0,2] [] Required := by
  refine collision 4 6 8 10 12 ?_
  decide +kernel

theorem step78541 : Forces 13 101 10 [1,5,0,7,0,3,9,0,4,8,0,2] [] Required := by
  refine collision 5 7 8 10 12 ?_
  decide +kernel

theorem step78542 : Forces 13 101 10 [1,5,0,7,0,3,0,9,4,8,0,2] [] Required := by
  refine priced 10002 [(208,p 0x3262d4316918b41528e626414834618830c2),(209,p 0x3262d4316918b41528e622394834618830c2),(833,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step78543 : Forces 13 101 10 [1,5,0,7,0,3,0,0,4,8,9,2] [] Required := by
  refine priced 20 [(1,p 0x55320e61e314824418820c2),(1,p 0x55120e61e314824418820c2),(1,p 0x55120e61e314824318818c2),(1,p 0x5511ce61e314824318818c2)] ?_
  decide +kernel

theorem step37260 : Forces 13 101 9 [1,5,0,7,0,3,0,0,4,8,0,2] [] Required := by
  refine splitGap ?_ step78538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78539⟩, True.intro⟩, step78540⟩, True.intro⟩, step78541⟩, step78542⟩, True.intro⟩, True.intro⟩, step78543⟩, True.intro⟩
  decide +kernel

theorem step78544 : Forces 13 101 10 [1,5,0,7,0,3,0,0,4,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step78545 : Forces 13 101 10 [1,5,9,7,0,3,0,0,4,0,8,2] [] Required := by
  refine priced 10001 [(93,p 0x19314932992730f1ca40c51862883142),(94,p 0x1931492a992730f1ca40c51862883142),(93,p 0x1931492a992730f18a40c51862883142),(1122,p 0x64c524aa649cc3c62902946)] ?_
  decide +kernel

theorem step215960 : Forces 13 101 12 [1,5,0,7,9,3,0,0,4,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step215961 : Forces 13 101 12 [1,5,11,7,9,3,0,0,4,0,8,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step380818 : Forces 13 101 14 [1,5,0,7,9,3,11,0,4,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step380819 : Forces 13 101 14 [1,5,13,7,9,3,11,0,4,0,8,2] [] Required := by
  refine collision 0 3 3 6 19 ?_
  decide +kernel

theorem step380820 : Forces 13 101 14 [1,5,0,7,9,3,11,13,4,0,8,2] [] Required := by
  refine priced 13 [(1,p 0xc98a48c520628e3c618830c2)] ?_
  decide +kernel

theorem step380821 : Forces 13 101 14 [1,5,0,7,9,3,11,0,4,13,8,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step308781 : Forces 13 101 13 [1,5,0,7,9,3,11,0,4,0,8,2] [] Required := by
  refine splitGap ?_ step380818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380819⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380820⟩, True.intro⟩, step380821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215962 : Forces 13 101 12 [1,5,0,7,9,3,11,0,4,0,8,2] [] Required := by
  refine advance 4 6 ?_ step308781
  decide +kernel

theorem step215963 : Forces 13 101 12 [1,5,0,7,9,3,0,11,4,0,8,2] [] Required := by
  refine priced 9998 [(769,p 0xc98a48c520a94730939441c834618830c2),(769,p 0xa52818c6),(770,p 0x5294)] ?_
  decide +kernel

theorem step215964 : Forces 13 101 12 [1,5,0,7,9,3,0,0,4,11,8,2] [] Required := by
  refine collision 3 6 9 11 19 ?_
  decide +kernel

theorem step138868 : Forces 13 101 11 [1,5,0,7,9,3,0,0,4,0,8,2] [] Required := by
  refine splitGap ?_ step215960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215961⟩, True.intro⟩, True.intro⟩, True.intro⟩, step215962⟩, step215963⟩, True.intro⟩, step215964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78546 : Forces 13 101 10 [1,5,0,7,9,3,0,0,4,0,8,2] [] Required := by
  refine advance 10 12 ?_ step138868
  decide +kernel

theorem step78547 : Forces 13 101 10 [1,5,0,7,0,3,9,0,4,0,8,2] [] Required := by
  refine priced 20 [(1,p 0x1931492a4a0e25061e394834418820c2),(1,p 0x1931492a4a0e25061e394824418820c2),(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step215965 : Forces 13 101 12 [1,5,0,7,0,3,0,9,4,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step215966 : Forces 13 101 12 [1,5,11,7,0,3,0,9,4,0,8,2] [] Required := by
  refine priced 9997 [(270,p 0xc98a48c52099273111ca40c51862883142),(1081,p 0x32629229482649cc3c62902946)] ?_
  decide +kernel

theorem step215967 : Forces 13 101 12 [1,5,0,7,11,3,0,9,4,0,8,2] [] Required := by
  refine priced 9997 [(625,p 0xc98a48c520a94730939441c834618830c2),(208,p 0xc98a48c520992730839439c834618830c2)] ?_
  decide +kernel

theorem step215968 : Forces 13 101 12 [1,5,0,7,0,3,11,9,4,0,8,2] [] Required := by
  refine priced 9997 [(270,p 0xc98a48c520528e29462649483c618830c2),(901,p 0x32629229481e314824418820c2),(180,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step215969 : Forces 13 101 12 [1,5,0,7,0,3,0,9,4,11,8,2] [] Required := by
  refine priced 9997 [(235,p 0x1528e626414834618830c2),(118,p 0x1524e622394834618830c2),(823,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step138869 : Forces 13 101 11 [1,5,0,7,0,3,0,9,4,0,8,2] [] Required := by
  refine splitGap ?_ step215965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215966⟩, True.intro⟩, step215967⟩, True.intro⟩, step215968⟩, True.intro⟩, True.intro⟩, step215969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78548 : Forces 13 101 10 [1,5,0,7,0,3,0,9,4,0,8,2] [] Required := by
  refine advance 10 12 ?_ step138869
  decide +kernel

theorem step215970 : Forces 13 101 12 [1,5,0,7,0,3,0,0,4,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step215971 : Forces 13 101 12 [1,5,11,7,0,3,0,0,4,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step215972 : Forces 13 101 12 [1,5,0,7,11,3,0,0,4,9,8,2] [] Required := by
  refine collision 3 6 8 11 21 ?_
  decide +kernel

theorem step215973 : Forces 13 101 12 [1,5,0,7,0,3,11,0,4,9,8,2] [] Required := by
  refine priced 10000 [(909,p 0x2a4a0e25061e394824418820c2),(455,p 0x264a0e21061e314824418820c2),(454,p 0x1321071e314824318818c2)] ?_
  decide +kernel

theorem step215974 : Forces 13 101 12 [1,5,0,7,0,3,0,11,4,9,8,2] [] Required := by
  refine priced 9997 [(235,p 0x1528e626414834618830c2),(118,p 0x1524e622394834618830c2),(823,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step138870 : Forces 13 101 11 [1,5,0,7,0,3,0,0,4,9,8,2] [] Required := by
  refine splitGap ?_ step215970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215971⟩, True.intro⟩, step215972⟩, True.intro⟩, step215973⟩, step215974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78549 : Forces 13 101 10 [1,5,0,7,0,3,0,0,4,9,8,2] [] Required := by
  refine advance 10 12 ?_ step138870
  decide +kernel

theorem step37261 : Forces 13 101 9 [1,5,0,7,0,3,0,0,4,0,8,2] [] Required := by
  refine splitGap ?_ step78544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78545⟩, True.intro⟩, step78546⟩, True.intro⟩, step78547⟩, step78548⟩, True.intro⟩, step78549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16710 : Forces 13 101 8 [1,5,0,7,0,3,0,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step37255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37256⟩, True.intro⟩, step37257⟩, True.intro⟩, step37258⟩, step37259⟩, True.intro⟩, step37260⟩, step37261⟩, True.intro⟩
  decide +kernel

theorem step37262 : Forces 13 101 9 [1,5,0,0,7,3,0,0,4,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f2c518828c2),(1,p 0xcb262924d320e60e728d24418820c2),(1,p 0x19314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step37263 : Forces 13 101 9 [1,5,8,0,7,3,0,0,4,0,0,2] [] Required := by
  refine priced 9999 [(81,p 0x659314932a94730939478e41862083102),(163,p 0x659314932992730739478c41862083102),(163,p 0x65931492a992730739478c41862083102),(162,p 0x65931492a990730739468c41862083102),(2683,p 0x32a94a4933c73982108)] ?_
  decide +kernel

theorem step37264 : Forces 13 101 9 [1,5,0,8,7,3,0,0,4,0,0,2] [] Required := by
  refine priced 9999 [(417,p 0x659314932a94730939441c834618830c2),(416,p 0x659314932992730839439c834618830c2),(834,p 0x64a52839ce),(833,p 0x325294)] ?_
  decide +kernel

theorem step37265 : Forces 13 101 9 [1,5,0,0,7,3,8,0,4,0,0,2] [] Required := by
  refine priced 9998 [(217,p 0x659314932620e31061482933c718838c2),(435,p 0x659314932520e290612828f3c618830c2),(1087,p 0x64a52818c6),(652,p 0x325294),(218,p 0x62d6)] ?_
  decide +kernel

theorem step37266 : Forces 13 101 9 [1,5,0,0,7,3,0,8,4,0,0,2] [] Required := by
  refine priced 10000 [(714,p 0x659314918a41528e612728f34618830c2),(179,p 0x659314916a41324e610728d24318818c2),(714,p 0x64a52818c6),(1607,p 0x5ad6)] ?_
  decide +kernel

theorem step37267 : Forces 13 101 9 [1,5,0,0,7,3,0,0,4,8,0,2] [] Required := by
  refine priced 10002 [(588,p 0x64c5a862d265528e612728f34618830c2),(294,p 0x64c5a862d25511ce60e728d24318818c2),(589,p 0x64c5a862d24cf1ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step37268 : Forces 13 101 9 [1,5,0,0,7,3,0,0,4,0,8,2] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step16711 : Forces 13 101 8 [1,5,0,0,7,3,0,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step37262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37263⟩, step37264⟩, True.intro⟩, True.intro⟩, step37265⟩, step37266⟩, True.intro⟩, step37267⟩, step37268⟩, True.intro⟩
  decide +kernel

theorem step37269 : Forces 13 101 9 [1,5,0,0,0,3,7,0,4,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step78550 : Forces 13 101 10 [1,5,8,0,0,3,7,0,4,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062278a41852082902),(1,p 0x6593149264a0e21061e68841842082102),(1,p 0xc98a51321071a2908)] ?_
  decide +kernel

theorem step78551 : Forces 13 101 10 [1,5,8,9,0,3,7,0,4,0,0,2] [] Required := by
  refine priced 20 [(1,p 0xcb2629254941c4a0c3c72903146),(1,p 0x65931492a4a0e25061e3948),(1,p 0x6593149264a0e25061e3948)] ?_
  decide +kernel

theorem step78552 : Forces 13 101 10 [1,5,8,0,9,3,7,0,4,0,0,2] [] Required := by
  refine priced 8 [(1,p 0x32c98a495250712830841478a41842082102),(1,p 0x325294)] ?_
  decide +kernel

theorem step78553 : Forces 13 101 10 [1,5,8,0,0,3,7,9,4,0,0,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step78554 : Forces 13 101 10 [1,5,8,0,0,3,7,0,4,9,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step78555 : Forces 13 101 10 [1,5,8,0,0,3,7,0,4,0,9,2] [] Required := by
  refine priced 10002 [(1429,p 0x193149264a0e25061e68841842082102),(1428,p 0x529421081a2108)] ?_
  decide +kernel

theorem step37270 : Forces 13 101 9 [1,5,8,0,0,3,7,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step78550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78551⟩, step78552⟩, True.intro⟩, True.intro⟩, step78553⟩, True.intro⟩, step78554⟩, step78555⟩, True.intro⟩
  decide +kernel

theorem step37271 : Forces 13 101 9 [1,5,0,8,0,3,7,0,4,0,0,2] [] Required := by
  refine priced 13 [(1,p 0x65931492a4a0e25061e39482c418820c2),(1,p 0x6593149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step37272 : Forces 13 101 9 [1,5,0,0,8,3,7,0,4,0,0,2] [] Required := by
  refine priced 9998 [(217,p 0x659314932620e31061482933c718838c2),(435,p 0x659314932520e290612828f3c618830c2),(1087,p 0x64a52818c6),(652,p 0x325294),(218,p 0x62d6)] ?_
  decide +kernel

theorem step37273 : Forces 13 101 9 [1,5,0,0,0,3,7,8,4,0,0,2] [] Required := by
  refine priced 10001 [(187,p 0x659314918a40c51c628c55344718838c2),(187,p 0x659314914a40a51c528c4cd24418820c2),(841,p 0xcb262923cd24418820c2),(280,p 0x3252943491c318818c2)] ?_
  decide +kernel

theorem step37274 : Forces 13 101 9 [1,5,0,0,0,3,7,0,4,8,0,2] [] Required := by
  refine priced 10002 [(1364,p 0x64c5a862d254941c4a0c3cf24418820c2),(454,p 0xc5ac42103491c318818c2),(455,p 0x18b58629418c6)] ?_
  decide +kernel

theorem step37275 : Forces 13 101 9 [1,5,0,0,0,3,7,0,4,0,8,2] [] Required := by
  refine collision 5 7 10 12 10 ?_
  decide +kernel

theorem step16712 : Forces 13 101 8 [1,5,0,0,0,3,7,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step37269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37270⟩, step37271⟩, step37272⟩, True.intro⟩, True.intro⟩, step37273⟩, True.intro⟩, step37274⟩, step37275⟩, True.intro⟩
  decide +kernel

theorem step37276 : Forces 13 101 9 [1,5,0,0,0,3,0,7,4,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629231482649cc44f2c518828c2),(1,p 0x65931492641cc3cd24418820c2),(1,p 0x19314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step78556 : Forces 13 101 10 [1,5,8,0,0,3,0,7,4,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62278a41852082902),(1,p 0x32c98a49320e61e68841842082102),(1,p 0xc98a5111ce61a2908)] ?_
  decide +kernel

theorem step78557 : Forces 13 101 10 [1,5,8,9,0,3,0,7,4,0,0,2] [] Required := by
  refine priced 10000 [(526,p 0x32c98a48c520992730f18a40c51862883142),(1053,p 0x659294914a41324e61a3148)] ?_
  decide +kernel

theorem step78558 : Forces 13 101 10 [1,5,8,0,9,3,0,7,4,0,0,2] [] Required := by
  refine priced 10002 [(758,p 0x32c98a48c520a94730939468c41862083102),(151,p 0x32c98a48c520a94730939468841842082102)] ?_
  decide +kernel

theorem step78559 : Forces 13 101 10 [1,5,8,0,0,3,9,7,4,0,0,2] [] Required := by
  refine priced 2 [(1,p 0x64a5286922106)] ?_
  decide +kernel

theorem step78560 : Forces 13 101 10 [1,5,8,0,0,3,0,7,4,9,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step78561 : Forces 13 101 10 [1,5,8,0,0,3,0,7,4,0,9,2] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step37277 : Forces 13 101 9 [1,5,8,0,0,3,0,7,4,0,0,2] [] Required := by
  refine splitGap ?_ step78556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78557⟩, step78558⟩, True.intro⟩, step78559⟩, True.intro⟩, True.intro⟩, step78560⟩, step78561⟩, True.intro⟩
  decide +kernel

theorem step37278 : Forces 13 101 9 [1,5,0,8,0,3,0,7,4,0,0,2] [] Required := by
  refine priced 10000 [(357,p 0x659314918a41528e626414834618830c2),(143,p 0x659314918a41524e622394834618830c2),(71,p 0x659314918a41324e61e314834418820c2),(572,p 0x659314914a41324e61a314824418820c2)] ?_
  decide +kernel

theorem step37279 : Forces 13 101 9 [1,5,0,0,8,3,0,7,4,0,0,2] [] Required := by
  refine collision 4 6 7 9 11 ?_
  decide +kernel

theorem step37280 : Forces 13 101 9 [1,5,0,0,0,3,8,7,4,0,0,2] [] Required := by
  refine collision 5 7 7 9 11 ?_
  decide +kernel

theorem step37281 : Forces 13 101 9 [1,5,0,0,0,3,0,7,4,8,0,2] [] Required := by
  refine priced 10003 [(417,p 0x64c5a862d231682a51cc4cf34618830c2),(69,p 0x64c5a862d231682a49cc44d24418820c2),(660,p 0x64c5a862d231682641cc3cd24418820c2),(208,p 0x19316a1e39cc3491c318818c2)] ?_
  decide +kernel

theorem step78562 : Forces 13 101 10 [1,5,0,0,0,3,0,7,4,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step308782 : Forces 13 101 13 [1,5,9,0,0,3,0,7,4,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step380822 : Forces 13 101 14 [1,5,9,12,0,3,0,7,4,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step380823 : Forces 13 101 14 [1,5,9,12,13,3,0,7,4,0,8,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step380824 : Forces 13 101 14 [1,5,9,12,0,3,13,7,4,0,8,2] [] Required := by
  refine collision 0 4 5 9 27 ?_
  decide +kernel

theorem step380825 : Forces 13 101 14 [1,5,9,12,0,3,0,7,4,13,8,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step308783 : Forces 13 101 13 [1,5,9,12,0,3,0,7,4,0,8,2] [] Required := by
  refine splitGap ?_ step380822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380823⟩, True.intro⟩, step380824⟩, True.intro⟩, True.intro⟩, step380825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308784 : Forces 13 101 13 [1,5,9,0,12,3,0,7,4,0,8,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step308785 : Forces 13 101 13 [1,5,9,0,0,3,12,7,4,0,8,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step308786 : Forces 13 101 13 [1,5,9,0,0,3,0,7,4,12,8,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e68841842082102)] ?_
  decide +kernel

theorem step215975 : Forces 13 101 12 [1,5,9,0,0,3,0,7,4,0,8,2] [] Required := by
  refine splitGap ?_ step308782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step308783⟩, step308784⟩, True.intro⟩, step308785⟩, True.intro⟩, True.intro⟩, step308786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138871 : Forces 13 101 11 [1,5,9,0,0,3,0,7,4,0,8,2] [] Required := by
  refine advance 7 9 ?_ step215975
  decide +kernel

theorem step78563 : Forces 13 101 10 [1,5,9,0,0,3,0,7,4,0,8,2] [] Required := by
  refine advance 10 12 ?_ step138871
  decide +kernel

theorem step308787 : Forces 13 101 13 [1,5,0,9,0,3,0,7,4,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step380826 : Forces 13 101 14 [1,5,12,9,0,3,0,7,4,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step380827 : Forces 13 101 14 [1,5,12,9,13,3,0,7,4,0,8,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step380828 : Forces 13 101 14 [1,5,12,9,0,3,13,7,4,0,8,2] [] Required := by
  refine collision 0 4 5 9 27 ?_
  decide +kernel

theorem step380829 : Forces 13 101 14 [1,5,12,9,0,3,0,7,4,13,8,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step308788 : Forces 13 101 13 [1,5,12,9,0,3,0,7,4,0,8,2] [] Required := by
  refine splitGap ?_ step380826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380827⟩, True.intro⟩, step380828⟩, True.intro⟩, True.intro⟩, step380829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308789 : Forces 13 101 13 [1,5,0,9,12,3,0,7,4,0,8,2] [] Required := by
  refine priced 10002 [(645,p 0xc98a48c520a94730939439c834618830c2),(323,p 0x64c52462904c939839ca2c418820c2)] ?_
  decide +kernel

theorem step308790 : Forces 13 101 13 [1,5,0,9,0,3,12,7,4,0,8,2] [] Required := by
  refine priced 10005 [(455,p 0xc98a48c520628e31462649483c618830c2),(454,p 0x32629229481e314824418820c2)] ?_
  decide +kernel

theorem step308791 : Forces 13 101 13 [1,5,0,9,0,3,0,7,4,12,8,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step215976 : Forces 13 101 12 [1,5,0,9,0,3,0,7,4,0,8,2] [] Required := by
  refine splitGap ?_ step308787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308788⟩, True.intro⟩, step308789⟩, True.intro⟩, step308790⟩, True.intro⟩, True.intro⟩, step308791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138872 : Forces 13 101 11 [1,5,0,9,0,3,0,7,4,0,8,2] [] Required := by
  refine advance 7 9 ?_ step215976
  decide +kernel

theorem step78564 : Forces 13 101 10 [1,5,0,9,0,3,0,7,4,0,8,2] [] Required := by
  refine advance 10 12 ?_ step138872
  decide +kernel

theorem step78565 : Forces 13 101 10 [1,5,0,0,9,3,0,7,4,0,8,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a41528e612728f34618830c2),(1,p 0x19314918a41324e610728d2c418820c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step78566 : Forces 13 101 10 [1,5,0,0,0,3,9,7,4,0,8,2] [] Required := by
  refine priced 10002 [(143,p 0x19314918a40c51c628c5533c618830c2),(1143,p 0x3262923cd24418820c2),(428,p 0x2a52923cb1c318818c2)] ?_
  decide +kernel

theorem step78567 : Forces 13 101 10 [1,5,0,0,0,3,0,7,4,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step37282 : Forces 13 101 9 [1,5,0,0,0,3,0,7,4,0,8,2] [] Required := by
  refine splitGap ?_ step78562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78563⟩, step78564⟩, step78565⟩, True.intro⟩, step78566⟩, True.intro⟩, True.intro⟩, step78567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16713 : Forces 13 101 8 [1,5,0,0,0,3,0,7,4,0,0,2] [] Required := by
  refine splitGap ?_ step37276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37277⟩, step37278⟩, step37279⟩, True.intro⟩, step37280⟩, True.intro⟩, True.intro⟩, step37281⟩, step37282⟩, True.intro⟩
  decide +kernel

theorem step37283 : Forces 13 101 9 [1,5,0,0,0,3,0,0,4,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca649cc44f2c518828c2),(1,p 0xc98b50c5a49a641cc3cd24418820c2),(1,p 0x64c5a89a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step37284 : Forces 13 101 9 [1,5,8,0,0,3,0,0,4,7,0,2] [] Required := by
  refine priced 9999 [(192,p 0x64c5a862d265528e62278c41862083102),(193,p 0x64c5a862d255324e61e68a41842082102),(577,p 0x64c5a862d255320e61e68a41842082102),(192,p 0x64c5a862d255320e61e68841842082102),(769,p 0x325ad44cf1ce61a2108),(192,p 0x62d644f1ce61a2108)] ?_
  decide +kernel

theorem step37285 : Forces 13 101 9 [1,5,0,8,0,3,0,0,4,7,0,2] [] Required := by
  refine priced 50 [(1,p 0x64c5a862d265528e626394834618830c2),(1,p 0x64c5a862d255324e61e394824418820c2),(3,p 0x64c5a862d255320e61e314824418820c2),(1,p 0x64c5a862d25511ce61e314824418820c2),(2,p 0x64c5a862d25511ce61e314824318818c2)] ?_
  decide +kernel

theorem step37286 : Forces 13 101 9 [1,5,0,0,8,3,0,0,4,7,0,2] [] Required := by
  refine collision 4 6 8 10 11 ?_
  decide +kernel

theorem step37287 : Forces 13 101 9 [1,5,0,0,0,3,8,0,4,7,0,2] [] Required := by
  refine collision 5 7 8 10 11 ?_
  decide +kernel

theorem step37288 : Forces 13 101 9 [1,5,0,0,0,3,0,8,4,7,0,2] [] Required := by
  refine priced 10003 [(417,p 0x64c5a862d231682a51cc4cf34618830c2),(69,p 0x64c5a862d231682a49cc44d24418820c2),(660,p 0x64c5a862d231682641cc3cd24418820c2),(208,p 0x19316a1e39cc3491c318818c2)] ?_
  decide +kernel

theorem step37289 : Forces 13 101 9 [1,5,0,0,0,3,0,0,4,7,8,2] [] Required := by
  refine priced 10000 [(833,p 0xaa641cc3cd24418820c2),(834,p 0xaa241cc3cd24318818c2),(416,p 0x99e39cc34d24318818c2)] ?_
  decide +kernel

theorem step16714 : Forces 13 101 8 [1,5,0,0,0,3,0,0,4,7,0,2] [] Required := by
  refine splitGap ?_ step37283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37284⟩, step37285⟩, step37286⟩, True.intro⟩, step37287⟩, step37288⟩, True.intro⟩, True.intro⟩, step37289⟩, True.intro⟩
  decide +kernel

end Pure13L101
