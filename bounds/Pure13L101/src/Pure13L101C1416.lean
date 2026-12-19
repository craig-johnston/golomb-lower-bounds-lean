import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step39971 : Forces 13 101 9 [1,4,7,0,0,6,0,0,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e62278a41852082902),(1,p 0xcb262924d320e61e68841842082102),(1,p 0x3262944d11ce61a2908)] ?_
  decide +kernel

theorem step39972 : Forces 13 101 9 [1,4,7,8,0,6,0,0,3,0,0,2] [] Required := by
  refine priced 10001 [(930,p 0x65931492a992730f18a40c51852882942),(233,p 0xcb262925511ce61a2948),(697,p 0x32a94a493447398294a),(233,p 0x32a94a4933c7398294a)] ?_
  decide +kernel

theorem step39973 : Forces 13 101 9 [1,4,7,0,8,6,0,0,3,0,0,2] [] Required := by
  refine priced 10000 [(769,p 0x65931492a992730739468c41852082902),(1923,p 0x32a94a4933c73982108),(385,p 0xcaa52924c739c2108),(385,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step83277 : Forces 13 101 10 [1,4,7,0,0,6,8,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062278a41852082902),(1,p 0x6593149264a0e21061e68841842082102),(1,p 0xc98a51321071a2908)] ?_
  decide +kernel

theorem step83278 : Forces 13 101 10 [1,4,7,9,0,6,8,0,3,0,0,2] [] Required := by
  refine priced 2 [(1,p 0x32a94a489420314a)] ?_
  decide +kernel

theorem step83279 : Forces 13 101 10 [1,4,7,0,9,6,8,0,3,0,0,2] [] Required := by
  refine priced 10004 [(667,p 0x32c98a497290712830941478c41862083102),(1333,p 0x32a94a4894202108),(1333,p 0x325294)] ?_
  decide +kernel

theorem step83280 : Forces 13 101 10 [1,4,7,0,0,6,8,9,3,0,0,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step83281 : Forces 13 101 10 [1,4,7,0,0,6,8,0,3,9,0,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step83282 : Forces 13 101 10 [1,4,7,0,0,6,8,0,3,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step39974 : Forces 13 101 9 [1,4,7,0,0,6,8,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83278⟩, step83279⟩, True.intro⟩, True.intro⟩, step83280⟩, True.intro⟩, step83281⟩, step83282⟩, True.intro⟩
  decide +kernel

theorem step39975 : Forces 13 101 9 [1,4,7,0,0,6,0,8,3,0,0,2] [] Required := by
  refine collision 1 3 7 9 11 ?_
  decide +kernel

theorem step39976 : Forces 13 101 9 [1,4,7,0,0,6,0,0,3,8,0,2] [] Required := by
  refine collision 1 3 8 10 11 ?_
  decide +kernel

theorem step83283 : Forces 13 101 10 [1,4,7,0,0,6,0,0,3,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step83284 : Forces 13 101 10 [1,4,7,9,0,6,0,0,3,0,8,2] [] Required := by
  refine priced 10001 [(566,p 0x1931492a992730f18a40c51852882942),(377,p 0x64c524aa641cc3c62902946),(378,p 0x3262924d31ce61a3148),(1132,p 0x14a5133c7398294a)] ?_
  decide +kernel

theorem step385590 : Forces 13 101 14 [1,4,7,0,9,6,0,0,3,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step385591 : Forces 13 101 14 [1,4,7,13,9,6,0,0,3,0,8,2] [] Required := by
  refine priced 10002 [(441,p 0x19314932992730939439c8),(147,p 0xc98a4994c939839ca),(687,p 0xc98a4934c839839ca),(49,p 0xc98a4933c739839ca),(147,p 0x54a52499e39cc)] ?_
  decide +kernel

theorem step422916 : Forces 13 101 15 [1,4,7,0,9,6,13,0,3,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step422917 : Forces 13 101 15 [1,4,7,14,9,6,13,0,3,0,8,2] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c)] ?_
  decide +kernel

theorem step422918 : Forces 13 101 15 [1,4,7,0,9,6,13,14,3,0,8,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step422919 : Forces 13 101 15 [1,4,7,0,9,6,13,0,3,14,8,2] [] Required := by
  refine priced 2 [(1,p 0x94202108),(1,p 0x2108)] ?_
  decide +kernel

theorem step385592 : Forces 13 101 14 [1,4,7,0,9,6,13,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step422916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step422917⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422918⟩, True.intro⟩, step422919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385593 : Forces 13 101 14 [1,4,7,0,9,6,0,13,3,0,8,2] [] Required := by
  refine priced 2 [(1,p 0xa94a48739c2108),(1,p 0x739c2108)] ?_
  decide +kernel

theorem step385594 : Forces 13 101 14 [1,4,7,0,9,6,0,0,3,13,8,2] [] Required := by
  refine priced 9999 [(769,p 0x2a98e730739468a41852082902),(3077,p 0x4c739c2108)] ?_
  decide +kernel

theorem step315561 : Forces 13 101 13 [1,4,7,0,9,6,0,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step385590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385591⟩, True.intro⟩, True.intro⟩, step385592⟩, step385593⟩, True.intro⟩, step385594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222270 : Forces 13 101 12 [1,4,7,0,9,6,0,0,3,0,8,2] [] Required := by
  refine advance 0 3 ?_ step315561
  decide +kernel

theorem step144151 : Forces 13 101 11 [1,4,7,0,9,6,0,0,3,0,8,2] [] Required := by
  refine advance 1 3 ?_ step222270
  decide +kernel

theorem step83285 : Forces 13 101 10 [1,4,7,0,9,6,0,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144151
  decide +kernel

theorem step385595 : Forces 13 101 14 [1,4,7,0,0,6,9,0,3,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step422920 : Forces 13 101 15 [1,4,7,13,0,6,9,0,3,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step422921 : Forces 13 101 15 [1,4,7,13,14,6,9,0,3,0,8,2] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step422922 : Forces 13 101 15 [1,4,7,13,0,6,9,14,3,0,8,2] [] Required := by
  refine priced 1 [(1,p 0xa528294a)] ?_
  decide +kernel

theorem step422923 : Forces 13 101 15 [1,4,7,13,0,6,9,0,3,14,8,2] [] Required := by
  refine collision 1 4 9 12 24 ?_
  decide +kernel

theorem step385596 : Forces 13 101 14 [1,4,7,13,0,6,9,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step422920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422921⟩, True.intro⟩, True.intro⟩, step422922⟩, True.intro⟩, step422923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422924 : Forces 13 101 15 [1,4,7,0,13,6,9,0,3,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step447878 : Forces 13 101 17 [1,4,7,14,13,6,9,0,3,0,8,2] [16] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step447879 : Forces 13 101 17 [1,4,7,14,13,6,9,16,3,0,8,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step447880 : Forces 13 101 17 [1,4,7,14,13,6,9,0,3,16,8,2] [] Required := by
  refine collision 0 4 9 12 26 ?_
  decide +kernel

theorem step440548 : Forces 13 101 16 [1,4,7,14,13,6,9,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step447878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447879⟩, True.intro⟩, step447880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step422925 : Forces 13 101 15 [1,4,7,14,13,6,9,0,3,0,8,2] [] Required := by
  refine advance 5 7 ?_ step440548
  decide +kernel

theorem step422926 : Forces 13 101 15 [1,4,7,0,13,6,9,14,3,0,8,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step422927 : Forces 13 101 15 [1,4,7,0,13,6,9,0,3,14,8,2] [] Required := by
  refine priced 2 [(1,p 0x94202108),(1,p 0x2108)] ?_
  decide +kernel

theorem step385597 : Forces 13 101 14 [1,4,7,0,13,6,9,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step422924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step422925⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422926⟩, True.intro⟩, step422927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385598 : Forces 13 101 14 [1,4,7,0,0,6,9,13,3,0,8,2] [] Required := by
  refine priced 2 [(1,p 0x152949162108),(1,p 0x162108)] ?_
  decide +kernel

theorem step385599 : Forces 13 101 14 [1,4,7,0,0,6,9,0,3,13,8,2] [] Required := by
  refine priced 2 [(1,p 0x2508162108),(1,p 0x162108)] ?_
  decide +kernel

theorem step315562 : Forces 13 101 13 [1,4,7,0,0,6,9,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step385595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385596⟩, step385597⟩, True.intro⟩, True.intro⟩, step385598⟩, True.intro⟩, step385599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222271 : Forces 13 101 12 [1,4,7,0,0,6,9,0,3,0,8,2] [] Required := by
  refine advance 0 3 ?_ step315562
  decide +kernel

theorem step144152 : Forces 13 101 11 [1,4,7,0,0,6,9,0,3,0,8,2] [] Required := by
  refine advance 1 3 ?_ step222271
  decide +kernel

theorem step83286 : Forces 13 101 10 [1,4,7,0,0,6,9,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144152
  decide +kernel

theorem step83287 : Forces 13 101 10 [1,4,7,0,0,6,0,9,3,0,8,2] [] Required := by
  refine collision 0 3 7 9 12 ?_
  decide +kernel

theorem step83288 : Forces 13 101 10 [1,4,7,0,0,6,0,0,3,9,8,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step39977 : Forces 13 101 9 [1,4,7,0,0,6,0,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step83283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83284⟩, step83285⟩, True.intro⟩, step83286⟩, step83287⟩, True.intro⟩, step83288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18013 : Forces 13 101 8 [1,4,7,0,0,6,0,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step39971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39972⟩, step39973⟩, True.intro⟩, step39974⟩, step39975⟩, True.intro⟩, step39976⟩, step39977⟩, True.intro⟩
  decide +kernel

theorem step39978 : Forces 13 101 9 [1,4,0,7,0,6,0,0,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e62239482c518828c2),(1,p 0xcb262924d320e61e314824418820c2),(1,p 0x3262944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step39979 : Forces 13 101 9 [1,4,8,7,0,6,0,0,3,0,0,2] [] Required := by
  refine priced 10001 [(930,p 0x65931492a992730f18a40c51852882942),(233,p 0xcb262925511ce61a2948),(697,p 0x32a94a493447398294a),(233,p 0x32a94a4933c7398294a)] ?_
  decide +kernel

theorem step83289 : Forces 13 101 10 [1,4,0,7,8,6,0,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314932992730839439c82c518828c2),(1,p 0x32c98a4934c839839ca24418820c2),(1,p 0x64c5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step83290 : Forces 13 101 10 [1,4,9,7,8,6,0,0,3,0,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step83291 : Forces 13 101 10 [1,4,0,7,8,6,9,0,3,0,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step83292 : Forces 13 101 10 [1,4,0,7,8,6,0,9,3,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x32c98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step144153 : Forces 13 101 11 [1,4,0,7,8,6,0,0,3,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step144154 : Forces 13 101 11 [1,4,10,7,8,6,0,0,3,9,0,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step144155 : Forces 13 101 11 [1,4,0,7,8,6,10,0,3,9,0,2] [] Required := by
  refine priced 10001 [(526,p 0xc98b50c5a4c94838a4184a0a34618830c2),(527,p 0x64c5a862d254941c420c2c418820c2),(1315,p 0x62d6)] ?_
  decide +kernel

theorem step144156 : Forces 13 101 11 [1,4,0,7,8,6,0,10,3,9,0,2] [] Required := by
  refine priced 10001 [(143,p 0x19316a18b48c5a0c94730a39441c834518828c2),(857,p 0xc98b50c5a462d054939841ca34518828c2)] ?_
  decide +kernel

theorem step144157 : Forces 13 101 11 [1,4,0,7,8,6,0,0,3,9,10,2] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step83293 : Forces 13 101 10 [1,4,0,7,8,6,0,0,3,9,0,2] [] Required := by
  refine splitGap ?_ step144153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144154⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144155⟩, step144156⟩, True.intro⟩, True.intro⟩, step144157⟩, True.intro⟩
  decide +kernel

theorem step144158 : Forces 13 101 11 [1,4,0,7,8,6,0,0,3,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step144159 : Forces 13 101 11 [1,4,10,7,8,6,0,0,3,0,9,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step315563 : Forces 13 101 13 [1,4,0,7,8,6,10,0,3,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315564 : Forces 13 101 13 [1,4,12,7,8,6,10,0,3,0,9,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step315565 : Forces 13 101 13 [1,4,0,7,8,6,10,12,3,0,9,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step315566 : Forces 13 101 13 [1,4,0,7,8,6,10,0,3,12,9,2] [] Required := by
  refine collision 3 6 9 11 21 ?_
  decide +kernel

theorem step222272 : Forces 13 101 12 [1,4,0,7,8,6,10,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step315563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315565⟩, True.intro⟩, step315566⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144160 : Forces 13 101 11 [1,4,0,7,8,6,10,0,3,0,9,2] [] Required := by
  refine advance 10 12 ?_ step222272
  decide +kernel

theorem step144161 : Forces 13 101 11 [1,4,0,7,8,6,0,10,3,0,9,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520a92730839439c834518828c2)] ?_
  decide +kernel

theorem step144162 : Forces 13 101 11 [1,4,0,7,8,6,0,0,3,10,9,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step83294 : Forces 13 101 10 [1,4,0,7,8,6,0,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step144158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144159⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144160⟩, step144161⟩, True.intro⟩, step144162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39980 : Forces 13 101 9 [1,4,0,7,8,6,0,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83290⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83291⟩, step83292⟩, True.intro⟩, step83293⟩, step83294⟩, True.intro⟩
  decide +kernel

theorem step39981 : Forces 13 101 9 [1,4,0,7,0,6,8,0,3,0,0,2] [] Required := by
  refine priced 7 [(1,p 0x65931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step83295 : Forces 13 101 10 [1,4,0,7,0,6,0,8,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step83296 : Forces 13 101 10 [1,4,9,7,0,6,0,8,3,0,0,2] [] Required := by
  refine priced 10004 [(390,p 0x32c98a48c520a9473131ca40c51862883142),(129,p 0xcb2629231482649cc3c62902946),(520,p 0xcb2629229482649cc3c62902946),(130,p 0xcb2629229482649cc3462902946)] ?_
  decide +kernel

theorem step83297 : Forces 13 101 10 [1,4,0,7,9,6,0,8,3,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x32c98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step83298 : Forces 13 101 10 [1,4,0,7,0,6,9,8,3,0,0,2] [] Required := by
  refine priced 10001 [(357,p 0x32c98a48c520628e294626494834618830c2),(143,p 0x1964c524629029472239482c418820c2),(786,p 0xcb2529229481a314824418820c2),(1071,p 0x62d6)] ?_
  decide +kernel

theorem step83299 : Forces 13 101 10 [1,4,0,7,0,6,0,8,3,9,0,2] [] Required := by
  refine priced 84 [(1,p 0x3262d4316918b41930e62a494834518828c2),(5,p 0x3262d4316918b41524e622314834518828c2),(4,p 0x3262d4316918b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step83300 : Forces 13 101 10 [1,4,0,7,0,6,0,8,3,0,9,2] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step39982 : Forces 13 101 9 [1,4,0,7,0,6,0,8,3,0,0,2] [] Required := by
  refine splitGap ?_ step83295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83296⟩, True.intro⟩, step83297⟩, True.intro⟩, step83298⟩, True.intro⟩, True.intro⟩, step83299⟩, step83300⟩, True.intro⟩
  decide +kernel

theorem step83301 : Forces 13 101 10 [1,4,0,7,0,6,0,0,3,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62239482c518828c2),(1,p 0x64c5a862d24d320e61e314824418820c2),(1,p 0x3262d44d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step83302 : Forces 13 101 10 [1,4,9,7,0,6,0,0,3,8,0,2] [] Required := by
  refine priced 9999 [(139,p 0x3262d4316932a94730f1ca40c51862883142),(139,p 0x3262d431692aa92730f1ca40c51862883142),(278,p 0xc98b50c5a4aaa49cc3c62902946),(138,p 0xc98b50c5a4aa649cc3c62902946),(1389,p 0x3262d44d11ce61a2948)] ?_
  decide +kernel

theorem step144163 : Forces 13 101 11 [1,4,0,7,9,6,0,0,3,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step144164 : Forces 13 101 11 [1,4,10,7,9,6,0,0,3,8,0,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step144165 : Forces 13 101 11 [1,4,0,7,9,6,10,0,3,8,0,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step144166 : Forces 13 101 11 [1,4,0,7,9,6,0,10,3,8,0,2] [] Required := by
  refine priced 10001 [(143,p 0x19316a18b48c5a0c94730a39441c834518828c2),(857,p 0xc98b50c5a462d054939841ca34518828c2)] ?_
  decide +kernel

theorem step144167 : Forces 13 101 11 [1,4,0,7,9,6,0,0,3,8,10,2] [] Required := by
  refine priced 4 [(1,p 0x1544739839ca24318818c2)] ?_
  decide +kernel

theorem step83303 : Forces 13 101 10 [1,4,0,7,9,6,0,0,3,8,0,2] [] Required := by
  refine splitGap ?_ step144163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144164⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144165⟩, step144166⟩, True.intro⟩, True.intro⟩, step144167⟩, True.intro⟩
  decide +kernel

theorem step83304 : Forces 13 101 10 [1,4,0,7,0,6,9,0,3,8,0,2] [] Required := by
  refine priced 9997 [(370,p 0x3262d431692e520e25061e39482c418820c2),(741,p 0x3262d431692a4a0e21061e39482c418820c2),(370,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step83305 : Forces 13 101 10 [1,4,0,7,0,6,0,9,3,8,0,2] [] Required := by
  refine priced 84 [(1,p 0x3262d4316918b41930e62a494834518828c2),(5,p 0x3262d4316918b41524e622314834518828c2),(4,p 0x3262d4316918b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step83306 : Forces 13 101 10 [1,4,0,7,0,6,0,0,3,8,9,2] [] Required := by
  refine collision 8 10 10 12 11 ?_
  decide +kernel

theorem step39983 : Forces 13 101 9 [1,4,0,7,0,6,0,0,3,8,0,2] [] Required := by
  refine splitGap ?_ step83301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83302⟩, True.intro⟩, step83303⟩, True.intro⟩, step83304⟩, step83305⟩, True.intro⟩, True.intro⟩, step83306⟩, True.intro⟩
  decide +kernel

theorem step83307 : Forces 13 101 10 [1,4,0,7,0,6,0,0,3,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step83308 : Forces 13 101 10 [1,4,9,7,0,6,0,0,3,0,8,2] [] Required := by
  refine priced 10003 [(476,p 0x1931492a992730f18a40c51852882942),(953,p 0x64c524aa649cc3c62902946)] ?_
  decide +kernel

theorem step222273 : Forces 13 101 12 [1,4,0,7,9,6,0,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step222274 : Forces 13 101 12 [1,4,11,7,9,6,0,0,3,0,8,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step315567 : Forces 13 101 13 [1,4,0,7,9,6,11,0,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315568 : Forces 13 101 13 [1,4,12,7,9,6,11,0,3,0,8,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step315569 : Forces 13 101 13 [1,4,0,7,9,6,11,12,3,0,8,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step315570 : Forces 13 101 13 [1,4,0,7,9,6,11,0,3,12,8,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step222275 : Forces 13 101 12 [1,4,0,7,9,6,11,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step315567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315568⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315569⟩, True.intro⟩, step315570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315571 : Forces 13 101 13 [1,4,0,7,9,6,0,11,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step315572 : Forces 13 101 13 [1,4,12,7,9,6,0,11,3,0,8,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step315573 : Forces 13 101 13 [1,4,0,7,9,6,12,11,3,0,8,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520528e34618830c2),(2,p 0xc98a48c520528e34518828c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step315574 : Forces 13 101 13 [1,4,0,7,9,6,0,11,3,12,8,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step222276 : Forces 13 101 12 [1,4,0,7,9,6,0,11,3,0,8,2] [] Required := by
  refine splitGap ?_ step315571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315572⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315573⟩, True.intro⟩, True.intro⟩, step315574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222277 : Forces 13 101 12 [1,4,0,7,9,6,0,0,3,11,8,2] [] Required := by
  refine collision 3 6 8 11 22 ?_
  decide +kernel

theorem step144168 : Forces 13 101 11 [1,4,0,7,9,6,0,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step222273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222274⟩, True.intro⟩, True.intro⟩, True.intro⟩, step222275⟩, step222276⟩, True.intro⟩, step222277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83309 : Forces 13 101 10 [1,4,0,7,9,6,0,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144168
  decide +kernel

theorem step222278 : Forces 13 101 12 [1,4,0,7,0,6,9,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step222279 : Forces 13 101 12 [1,4,11,7,0,6,9,0,3,0,8,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step315575 : Forces 13 101 13 [1,4,0,7,11,6,9,0,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step315576 : Forces 13 101 13 [1,4,12,7,11,6,9,0,3,0,8,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step315577 : Forces 13 101 13 [1,4,0,7,11,6,9,12,3,0,8,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step315578 : Forces 13 101 13 [1,4,0,7,11,6,9,0,3,12,8,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step222280 : Forces 13 101 12 [1,4,0,7,11,6,9,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step315575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315576⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315577⟩, True.intro⟩, step315578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315579 : Forces 13 101 13 [1,4,0,7,0,6,9,11,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step315580 : Forces 13 101 13 [1,4,12,7,0,6,9,11,3,0,8,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step315581 : Forces 13 101 13 [1,4,0,7,12,6,9,11,3,0,8,2] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c3c618830c2)] ?_
  decide +kernel

theorem step315582 : Forces 13 101 13 [1,4,0,7,0,6,9,11,3,12,8,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step222281 : Forces 13 101 12 [1,4,0,7,0,6,9,11,3,0,8,2] [] Required := by
  refine splitGap ?_ step315579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315580⟩, True.intro⟩, step315581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315583 : Forces 13 101 13 [1,4,0,7,0,6,9,0,3,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step315584 : Forces 13 101 13 [1,4,12,7,0,6,9,0,3,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step315585 : Forces 13 101 13 [1,4,0,7,12,6,9,0,3,11,8,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step315586 : Forces 13 101 13 [1,4,0,7,0,6,9,12,3,11,8,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step222282 : Forces 13 101 12 [1,4,0,7,0,6,9,0,3,11,8,2] [] Required := by
  refine splitGap ?_ step315583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315584⟩, True.intro⟩, step315585⟩, True.intro⟩, True.intro⟩, step315586⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144169 : Forces 13 101 11 [1,4,0,7,0,6,9,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step222278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222279⟩, True.intro⟩, step222280⟩, True.intro⟩, True.intro⟩, step222281⟩, True.intro⟩, step222282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83310 : Forces 13 101 10 [1,4,0,7,0,6,9,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144169
  decide +kernel

theorem step222283 : Forces 13 101 12 [1,4,0,7,0,6,0,9,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step385600 : Forces 13 101 14 [1,4,11,7,0,6,0,9,3,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step385601 : Forces 13 101 14 [1,4,11,7,13,6,0,9,3,0,8,2] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c520a92730939439c8),(527,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step385602 : Forces 13 101 14 [1,4,11,7,0,6,13,9,3,0,8,2] [] Required := by
  refine collision 1 4 6 8 22 ?_
  decide +kernel

theorem step385603 : Forces 13 101 14 [1,4,11,7,0,6,0,9,3,13,8,2] [] Required := by
  refine collision 0 4 9 12 23 ?_
  decide +kernel

theorem step315587 : Forces 13 101 13 [1,4,11,7,0,6,0,9,3,0,8,2] [] Required := by
  refine splitGap ?_ step385600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385601⟩, True.intro⟩, step385602⟩, True.intro⟩, True.intro⟩, step385603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222284 : Forces 13 101 12 [1,4,11,7,0,6,0,9,3,0,8,2] [] Required := by
  refine advance 7 9 ?_ step315587
  decide +kernel

theorem step385604 : Forces 13 101 14 [1,4,0,7,11,6,0,9,3,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step385605 : Forces 13 101 14 [1,4,13,7,11,6,0,9,3,0,8,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step385606 : Forces 13 101 14 [1,4,0,7,11,6,13,9,3,0,8,2] [] Required := by
  refine priced 9998 [(556,p 0x19314918a40c51c528c34618830c2),(277,p 0xc98a48c520528e34618830c2)] ?_
  decide +kernel

theorem step385607 : Forces 13 101 14 [1,4,0,7,11,6,0,9,3,13,8,2] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step315588 : Forces 13 101 13 [1,4,0,7,11,6,0,9,3,0,8,2] [] Required := by
  refine splitGap ?_ step385604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385605⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385606⟩, True.intro⟩, True.intro⟩, step385607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222285 : Forces 13 101 12 [1,4,0,7,11,6,0,9,3,0,8,2] [] Required := by
  refine advance 7 9 ?_ step315588
  decide +kernel

theorem step385608 : Forces 13 101 14 [1,4,0,7,0,6,11,9,3,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step385609 : Forces 13 101 14 [1,4,13,7,0,6,11,9,3,0,8,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step385610 : Forces 13 101 14 [1,4,0,7,13,6,11,9,3,0,8,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step385611 : Forces 13 101 14 [1,4,0,7,0,6,11,9,3,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step315589 : Forces 13 101 13 [1,4,0,7,0,6,11,9,3,0,8,2] [] Required := by
  refine splitGap ?_ step385608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step385609⟩, True.intro⟩, step385610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222286 : Forces 13 101 12 [1,4,0,7,0,6,11,9,3,0,8,2] [] Required := by
  refine advance 7 9 ?_ step315589
  decide +kernel

theorem step222287 : Forces 13 101 12 [1,4,0,7,0,6,0,9,3,11,8,2] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step144170 : Forces 13 101 11 [1,4,0,7,0,6,0,9,3,0,8,2] [] Required := by
  refine splitGap ?_ step222283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222284⟩, True.intro⟩, step222285⟩, True.intro⟩, step222286⟩, True.intro⟩, True.intro⟩, step222287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83311 : Forces 13 101 10 [1,4,0,7,0,6,0,9,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144170
  decide +kernel

theorem step222288 : Forces 13 101 12 [1,4,0,7,0,6,0,0,3,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step222289 : Forces 13 101 12 [1,4,11,7,0,6,0,0,3,9,8,2] [] Required := by
  refine collision 1 4 8 12 22 ?_
  decide +kernel

theorem step222290 : Forces 13 101 12 [1,4,0,7,11,6,0,0,3,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step222291 : Forces 13 101 12 [1,4,0,7,0,6,11,0,3,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step222292 : Forces 13 101 12 [1,4,0,7,0,6,0,11,3,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step144171 : Forces 13 101 11 [1,4,0,7,0,6,0,0,3,9,8,2] [] Required := by
  refine splitGap ?_ step222288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222289⟩, True.intro⟩, step222290⟩, True.intro⟩, step222291⟩, step222292⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83312 : Forces 13 101 10 [1,4,0,7,0,6,0,0,3,9,8,2] [] Required := by
  refine advance 10 12 ?_ step144171
  decide +kernel

theorem step39984 : Forces 13 101 9 [1,4,0,7,0,6,0,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step83307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83308⟩, True.intro⟩, step83309⟩, True.intro⟩, step83310⟩, step83311⟩, True.intro⟩, step83312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18014 : Forces 13 101 8 [1,4,0,7,0,6,0,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step39978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39979⟩, True.intro⟩, step39980⟩, True.intro⟩, step39981⟩, step39982⟩, True.intro⟩, step39983⟩, step39984⟩, True.intro⟩
  decide +kernel

end Pure13L101
