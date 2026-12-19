import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37106 : Forces 13 101 9 [1,5,0,7,0,3,0,4,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step37107 : Forces 13 101 9 [1,5,8,7,0,3,0,4,0,0,0,2] [] Required := by
  refine priced 10000 [(370,p 0x65964c4a0992730f18a40c51862883142),(556,p 0xcb2a94941120e61a3148),(741,p 0xcb2a92941120e61a2948),(740,p 0x32aa64a50447398314a),(186,p 0x32aa64a50)] ?_
  decide +kernel

theorem step37108 : Forces 13 101 9 [1,5,0,7,8,3,0,4,0,0,0,2] [] Required := by
  refine priced 10003 [(270,p 0x65964c4a0a94730939441c83c618830c2),(271,p 0x65964c4a0a94730939441c834618830c2),(270,p 0x65964a4a0992730839441c834618830c2),(2027,p 0x325294)] ?_
  decide +kernel

theorem step37109 : Forces 13 101 9 [1,5,0,7,0,3,8,4,0,0,0,2] [] Required := by
  refine priced 10002 [(833,p 0x6595ca4a04a4e252622394824418820c2),(417,p 0x65954a4a04a4e25261e314824418820c2),(417,p 0x32caa4a5025271e314824418820c2),(1250,p 0x325294)] ?_
  decide +kernel

theorem step78288 : Forces 13 101 10 [1,5,0,7,0,3,0,4,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step78289 : Forces 13 101 10 [1,5,9,7,0,3,0,4,8,0,0,2] [] Required := by
  refine priced 10000 [(526,p 0x32c98a48c520992730f18a40c51862883142),(1053,p 0x659294914a41324e61a3148)] ?_
  decide +kernel

theorem step78290 : Forces 13 101 10 [1,5,0,7,9,3,0,4,8,0,0,2] [] Required := by
  refine collision 4 6 7 9 12 ?_
  decide +kernel

theorem step78291 : Forces 13 101 10 [1,5,0,7,0,3,9,4,8,0,0,2] [] Required := by
  refine collision 5 7 7 9 12 ?_
  decide +kernel

theorem step78292 : Forces 13 101 10 [1,5,0,7,0,3,0,4,8,9,0,2] [] Required := by
  refine priced 10002 [(208,p 0x3262d4316918b41528e626414834618830c2),(209,p 0x3262d4316918b41528e622394834618830c2),(833,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step138620 : Forces 13 101 11 [1,5,0,7,0,3,0,4,8,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step138621 : Forces 13 101 11 [1,5,10,7,0,3,0,4,8,0,9,2] [] Required := by
  refine priced 10000 [(469,p 0xc98a48c520992731118a40c51862883142),(312,p 0x192d4914a41324e61a3148),(469,p 0x19294914a41324e61a3148),(312,p 0x19294914a41320e61a3148)] ?_
  decide +kernel

theorem step138622 : Forces 13 101 11 [1,5,0,7,10,3,0,4,8,0,9,2] [] Required := by
  refine priced 9997 [(625,p 0xc98a48c520a94730939441c834618830c2),(208,p 0xc98a48a520990730839441c834618830c2),(417,p 0x5294)] ?_
  decide +kernel

theorem step138623 : Forces 13 101 11 [1,5,0,7,0,3,10,4,8,0,9,2] [] Required := by
  refine priced 9997 [(217,p 0xc98a48c520628e31462641483c618830c2),(870,p 0x326292294822314824418820c2),(652,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step138624 : Forces 13 101 11 [1,5,0,7,0,3,0,4,8,10,9,2] [] Required := by
  refine priced 10004 [(385,p 0x1528e622414834618830c2),(769,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step78293 : Forces 13 101 10 [1,5,0,7,0,3,0,4,8,0,9,2] [] Required := by
  refine splitGap ?_ step138620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138621⟩, True.intro⟩, step138622⟩, True.intro⟩, step138623⟩, True.intro⟩, True.intro⟩, step138624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37110 : Forces 13 101 9 [1,5,0,7,0,3,0,4,8,0,0,2] [] Required := by
  refine splitGap ?_ step78288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78289⟩, True.intro⟩, step78290⟩, True.intro⟩, step78291⟩, True.intro⟩, True.intro⟩, step78292⟩, step78293⟩, True.intro⟩
  decide +kernel

theorem step78294 : Forces 13 101 10 [1,5,0,7,0,3,0,4,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step78295 : Forces 13 101 10 [1,5,9,7,0,3,0,4,0,8,0,2] [] Required := by
  refine priced 10001 [(49,p 0x3262d464c4a0a94731120a40e51862883142),(392,p 0xc98b51529282641cc3462902946),(883,p 0x64c5a8a94941320e61a3148),(392,p 0x64c5a8a9494111ce61a3148),(343,p 0x64c5a899294111ce61a2948),(392,p 0x64c5a8992940f1ce61a2948)] ?_
  decide +kernel

theorem step78296 : Forces 13 101 10 [1,5,0,7,9,3,0,4,0,8,0,2] [] Required := by
  refine priced 9998 [(556,p 0x3262d464c4a0a94730939441c834618830c2),(277,p 0x3262d464c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step138625 : Forces 13 101 11 [1,5,0,7,0,3,9,4,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step138626 : Forces 13 101 11 [1,5,10,7,0,3,9,4,0,8,0,2] [] Required := by
  refine collision 0 3 5 8 16 ?_
  decide +kernel

theorem step138627 : Forces 13 101 11 [1,5,0,7,10,3,9,4,0,8,0,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step138628 : Forces 13 101 11 [1,5,0,7,0,3,9,4,10,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step138629 : Forces 13 101 11 [1,5,0,7,0,3,9,4,0,8,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step78297 : Forces 13 101 10 [1,5,0,7,0,3,9,4,0,8,0,2] [] Required := by
  refine splitGap ?_ step138625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138626⟩, True.intro⟩, step138627⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138628⟩, True.intro⟩, step138629⟩, True.intro⟩
  decide +kernel

theorem step78298 : Forces 13 101 10 [1,5,0,7,0,3,0,4,9,8,0,2] [] Required := by
  refine priced 10002 [(208,p 0x3262d4316918b41528e626414834618830c2),(209,p 0x3262d4316918b41528e622394834618830c2),(833,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step138630 : Forces 13 101 11 [1,5,0,7,0,3,0,4,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step138631 : Forces 13 101 11 [1,5,10,7,0,3,0,4,0,8,9,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step138632 : Forces 13 101 11 [1,5,0,7,10,3,0,4,0,8,9,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step138633 : Forces 13 101 11 [1,5,0,7,0,3,10,4,0,8,9,2] [] Required := by
  refine collision 5 8 9 11 17 ?_
  decide +kernel

theorem step138634 : Forces 13 101 11 [1,5,0,7,0,3,0,4,10,8,9,2] [] Required := by
  refine priced 10004 [(385,p 0x1528e622414834618830c2),(769,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step78299 : Forces 13 101 10 [1,5,0,7,0,3,0,4,0,8,9,2] [] Required := by
  refine splitGap ?_ step138630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138631⟩, True.intro⟩, step138632⟩, True.intro⟩, step138633⟩, True.intro⟩, step138634⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37111 : Forces 13 101 9 [1,5,0,7,0,3,0,4,0,8,0,2] [] Required := by
  refine splitGap ?_ step78294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78295⟩, True.intro⟩, step78296⟩, True.intro⟩, step78297⟩, True.intro⟩, step78298⟩, True.intro⟩, step78299⟩, True.intro⟩
  decide +kernel

theorem step78300 : Forces 13 101 10 [1,5,0,7,0,3,0,4,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step78301 : Forces 13 101 10 [1,5,9,7,0,3,0,4,0,0,8,2] [] Required := by
  refine priced 10000 [(357,p 0x1964c4a0a9273111ca40c51862883142),(1072,p 0x32a94941120e61a3148),(535,p 0xba64a50448398314a),(715,p 0x4a52)] ?_
  decide +kernel

theorem step78302 : Forces 13 101 10 [1,5,0,7,9,3,0,4,0,0,8,2] [] Required := by
  refine priced 25 [(1,p 0x1964c4a0a94730939441c83c618830c2),(1,p 0x1964c4a0a92730839441c834618830c2),(1,p 0x2a4a52),(3,p 0x5294)] ?_
  decide +kernel

theorem step215733 : Forces 13 101 12 [1,5,0,7,0,3,9,4,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step215734 : Forces 13 101 12 [1,5,11,7,0,3,9,4,0,0,8,2] [] Required := by
  refine collision 1 3 5 8 16 ?_
  decide +kernel

theorem step215735 : Forces 13 101 12 [1,5,0,7,11,3,9,4,0,0,8,2] [] Required := by
  refine priced 10002 [(741,p 0x32c94940949c4a4c34618830c2),(370,p 0x324a521c318818c2),(3704,p 0x2a4a52)] ?_
  decide +kernel

theorem step215736 : Forces 13 101 12 [1,5,0,7,0,3,9,4,11,0,8,2] [] Required := by
  refine priced 9997 [(333,p 0xc98a48c520628e314626414834618830c2),(334,p 0x32629229481e314824418820c2),(666,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step420255 : Forces 13 101 15 [1,5,0,7,0,3,9,4,0,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step420256 : Forces 13 101 15 [1,5,14,7,0,3,9,4,0,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step420257 : Forces 13 101 15 [1,5,0,7,14,3,9,4,0,11,8,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step420258 : Forces 13 101 15 [1,5,0,7,0,3,9,4,14,11,8,2] [] Required := by
  refine priced 10000 [(526,p 0x2241482c418820c2),(1053,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step380709 : Forces 13 101 14 [1,5,0,7,0,3,9,4,0,11,8,2] [] Required := by
  refine splitGap ?_ step420255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420256⟩, True.intro⟩, step420257⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420258⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308573 : Forces 13 101 13 [1,5,0,7,0,3,9,4,0,11,8,2] [] Required := by
  refine advance 6 8 ?_ step380709
  decide +kernel

theorem step215737 : Forces 13 101 12 [1,5,0,7,0,3,9,4,0,11,8,2] [] Required := by
  refine advance 5 7 ?_ step308573
  decide +kernel

theorem step138635 : Forces 13 101 11 [1,5,0,7,0,3,9,4,0,0,8,2] [] Required := by
  refine splitGap ?_ step215733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215734⟩, True.intro⟩, step215735⟩, True.intro⟩, True.intro⟩, True.intro⟩, step215736⟩, step215737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78303 : Forces 13 101 10 [1,5,0,7,0,3,9,4,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step138635
  decide +kernel

theorem step215738 : Forces 13 101 12 [1,5,0,7,0,3,0,4,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step308574 : Forces 13 101 13 [1,5,11,7,0,3,0,4,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step308575 : Forces 13 101 13 [1,5,11,7,12,3,0,4,9,0,8,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step308576 : Forces 13 101 13 [1,5,11,7,0,3,12,4,9,0,8,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step308577 : Forces 13 101 13 [1,5,11,7,0,3,0,4,9,12,8,2] [] Required := by
  refine priced 10000 [(196,p 0x2641cc3c62903146),(196,p 0x1320e61a3148),(1961,p 0x1120e61a3148)] ?_
  decide +kernel

theorem step215739 : Forces 13 101 12 [1,5,11,7,0,3,0,4,9,0,8,2] [] Required := by
  refine splitGap ?_ step308574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308575⟩, True.intro⟩, step308576⟩, True.intro⟩, True.intro⟩, step308577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215740 : Forces 13 101 12 [1,5,0,7,11,3,0,4,9,0,8,2] [] Required := by
  refine priced 9998 [(769,p 0xc98a48c520a94730939441c834618830c2),(769,p 0xa52818c6),(770,p 0x5294)] ?_
  decide +kernel

theorem step215741 : Forces 13 101 12 [1,5,0,7,0,3,11,4,9,0,8,2] [] Required := by
  refine priced 10002 [(238,p 0xc98a48c520628e314626494834618830c2),(79,p 0xc98a48c520528e294622414824418820c2),(1112,p 0x32529229481e314824418820c2)] ?_
  decide +kernel

theorem step215742 : Forces 13 101 12 [1,5,0,7,0,3,0,4,9,11,8,2] [] Required := by
  refine priced 9997 [(235,p 0x1528e626414834618830c2),(118,p 0x1524e622394834618830c2),(823,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step138636 : Forces 13 101 11 [1,5,0,7,0,3,0,4,9,0,8,2] [] Required := by
  refine splitGap ?_ step215738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215739⟩, True.intro⟩, step215740⟩, True.intro⟩, step215741⟩, True.intro⟩, True.intro⟩, step215742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78304 : Forces 13 101 10 [1,5,0,7,0,3,0,4,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step138636
  decide +kernel

theorem step215743 : Forces 13 101 12 [1,5,0,7,0,3,0,4,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step215744 : Forces 13 101 12 [1,5,11,7,0,3,0,4,0,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step215745 : Forces 13 101 12 [1,5,0,7,11,3,0,4,0,9,8,2] [] Required := by
  refine priced 9997 [(417,p 0x64c4a0a94730939441c834618830c2),(416,p 0x64c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step308578 : Forces 13 101 13 [1,5,0,7,0,3,11,4,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step308579 : Forces 13 101 13 [1,5,12,7,0,3,11,4,0,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step308580 : Forces 13 101 13 [1,5,0,7,12,3,11,4,0,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step308581 : Forces 13 101 13 [1,5,0,7,0,3,11,4,12,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step215746 : Forces 13 101 12 [1,5,0,7,0,3,11,4,0,9,8,2] [] Required := by
  refine splitGap ?_ step308578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308579⟩, True.intro⟩, step308580⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308581⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308582 : Forces 13 101 13 [1,5,0,7,0,3,0,4,11,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step308583 : Forces 13 101 13 [1,5,12,7,0,3,0,4,11,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step308584 : Forces 13 101 13 [1,5,0,7,12,3,0,4,11,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step308585 : Forces 13 101 13 [1,5,0,7,0,3,12,4,11,9,8,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step215747 : Forces 13 101 12 [1,5,0,7,0,3,0,4,11,9,8,2] [] Required := by
  refine splitGap ?_ step308582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308583⟩, True.intro⟩, step308584⟩, True.intro⟩, step308585⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138637 : Forces 13 101 11 [1,5,0,7,0,3,0,4,0,9,8,2] [] Required := by
  refine splitGap ?_ step215743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215744⟩, True.intro⟩, step215745⟩, True.intro⟩, step215746⟩, True.intro⟩, step215747⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78305 : Forces 13 101 10 [1,5,0,7,0,3,0,4,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step138637
  decide +kernel

theorem step37112 : Forces 13 101 9 [1,5,0,7,0,3,0,4,0,0,8,2] [] Required := by
  refine splitGap ?_ step78300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78301⟩, True.intro⟩, step78302⟩, True.intro⟩, step78303⟩, True.intro⟩, step78304⟩, step78305⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16632 : Forces 13 101 8 [1,5,0,7,0,3,0,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step37106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37107⟩, True.intro⟩, step37108⟩, True.intro⟩, step37109⟩, True.intro⟩, step37110⟩, step37111⟩, step37112⟩, True.intro⟩
  decide +kernel

theorem step37113 : Forces 13 101 9 [1,5,0,0,7,3,0,4,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f2c518828c2),(1,p 0xcb2c92941320e60e728d24418820c2),(1,p 0x6594c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step78306 : Forces 13 101 10 [1,5,8,0,7,3,0,4,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a0992730839478a41852082902),(1,p 0x6596494a0990730739468841842082102),(1,p 0x32ca64a504473982908)] ?_
  decide +kernel

theorem step78307 : Forces 13 101 10 [1,5,8,9,7,3,0,4,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x65964c4a0992730839439c8),(1,p 0x32cb24a504c839839ca),(1,p 0x1965325282239cc)] ?_
  decide +kernel

theorem step78308 : Forces 13 101 10 [1,5,8,0,7,3,9,4,0,0,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step78309 : Forces 13 101 10 [1,5,8,0,7,3,0,4,9,0,0,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step215748 : Forces 13 101 12 [1,5,8,0,7,3,0,4,0,9,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step215749 : Forces 13 101 12 [1,5,8,11,7,3,0,4,0,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step215750 : Forces 13 101 12 [1,5,8,0,7,3,11,4,0,9,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step215751 : Forces 13 101 12 [1,5,8,0,7,3,0,4,11,9,0,2] [] Required := by
  refine priced 10000 [(714,p 0x19316a18b48c5a0a94730939478c41862083102),(715,p 0x3262d43c73982108),(714,p 0x62d6)] ?_
  decide +kernel

theorem step215752 : Forces 13 101 12 [1,5,8,0,7,3,0,4,0,9,11,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step138638 : Forces 13 101 11 [1,5,8,0,7,3,0,4,0,9,0,2] [] Required := by
  refine splitGap ?_ step215748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step215749⟩, True.intro⟩, True.intro⟩, step215750⟩, True.intro⟩, step215751⟩, True.intro⟩, step215752⟩, True.intro⟩
  decide +kernel

theorem step78310 : Forces 13 101 10 [1,5,8,0,7,3,0,4,0,9,0,2] [] Required := by
  refine advance 4 6 ?_ step138638
  decide +kernel

theorem step308586 : Forces 13 101 13 [1,5,8,0,7,3,0,4,0,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step308587 : Forces 13 101 13 [1,5,8,12,7,3,0,4,0,0,9,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step308588 : Forces 13 101 13 [1,5,8,0,7,3,12,4,0,0,9,2] [] Required := by
  refine priced 10003 [(345,p 0xcb25a50252712930949488e41862083102),(2414,p 0x194c94a02908)] ?_
  decide +kernel

theorem step308589 : Forces 13 101 13 [1,5,8,0,7,3,0,4,12,0,9,2] [] Required := by
  refine priced 10005 [(435,p 0xc98a48c520992730939478c41862083102),(435,p 0xc98a48c520992730839468c41852082902),(2173,p 0xa52839ce)] ?_
  decide +kernel

theorem step439365 : Forces 13 101 16 [1,5,8,0,7,3,0,4,0,12,9,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step439366 : Forces 13 101 16 [1,5,8,15,7,3,0,4,0,12,9,2] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step447150 : Forces 13 101 17 [1,5,8,0,7,3,15,4,0,12,9,2] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step447151 : Forces 13 101 17 [1,5,8,16,7,3,15,4,0,12,9,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step449988 : Forces 13 101 18 [1,5,8,0,7,3,15,4,16,12,9,2] [17] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step449989 : Forces 13 101 18 [1,5,8,17,7,3,15,4,16,12,9,2] [] Required := by
  refine collision 1 5 8 11 37 ?_
  decide +kernel

theorem step447152 : Forces 13 101 17 [1,5,8,0,7,3,15,4,16,12,9,2] [] Required := by
  refine splitGap ?_ step449988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439367 : Forces 13 101 16 [1,5,8,0,7,3,15,4,0,12,9,2] [] Required := by
  refine splitGap ?_ step447150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447151⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447152⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step447153 : Forces 13 101 17 [1,5,8,0,7,3,0,4,15,12,9,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step447154 : Forces 13 101 17 [1,5,8,16,7,3,0,4,15,12,9,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step447155 : Forces 13 101 17 [1,5,8,0,7,3,16,4,15,12,9,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step439368 : Forces 13 101 16 [1,5,8,0,7,3,0,4,15,12,9,2] [] Required := by
  refine splitGap ?_ step447153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447154⟩, True.intro⟩, True.intro⟩, step447155⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step420259 : Forces 13 101 15 [1,5,8,0,7,3,0,4,0,12,9,2] [] Required := by
  refine splitGap ?_ step439365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step439366⟩, True.intro⟩, True.intro⟩, step439367⟩, True.intro⟩, step439368⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step380710 : Forces 13 101 14 [1,5,8,0,7,3,0,4,0,12,9,2] [] Required := by
  refine advance 0 3 ?_ step420259
  decide +kernel

theorem step308590 : Forces 13 101 13 [1,5,8,0,7,3,0,4,0,12,9,2] [] Required := by
  refine advance 1 3 ?_ step380710
  decide +kernel

theorem step215753 : Forces 13 101 12 [1,5,8,0,7,3,0,4,0,0,9,2] [] Required := by
  refine splitGap ?_ step308586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step308587⟩, True.intro⟩, True.intro⟩, step308588⟩, True.intro⟩, step308589⟩, step308590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138639 : Forces 13 101 11 [1,5,8,0,7,3,0,4,0,0,9,2] [] Required := by
  refine advance 10 12 ?_ step215753
  decide +kernel

theorem step78311 : Forces 13 101 10 [1,5,8,0,7,3,0,4,0,0,9,2] [] Required := by
  refine advance 4 6 ?_ step138639
  decide +kernel

theorem step37114 : Forces 13 101 9 [1,5,8,0,7,3,0,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step78306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78307⟩, True.intro⟩, True.intro⟩, step78308⟩, True.intro⟩, step78309⟩, step78310⟩, step78311⟩, True.intro⟩
  decide +kernel

theorem step37115 : Forces 13 101 9 [1,5,0,8,7,3,0,4,0,0,0,2] [] Required := by
  refine priced 10003 [(270,p 0x65964c4a0a94730939441c83c618830c2),(271,p 0x65964c4a0a94730939441c834618830c2),(270,p 0x65964a4a0992730839441c834618830c2),(2027,p 0x325294)] ?_
  decide +kernel

theorem step37116 : Forces 13 101 9 [1,5,0,0,7,3,8,4,0,0,0,2] [] Required := by
  refine priced 9999 [(1333,p 0x32cae5250252712930f24418820c2),(667,p 0x32c9294891c318818c2)] ?_
  decide +kernel

theorem step37117 : Forces 13 101 9 [1,5,0,0,7,3,0,4,8,0,0,2] [] Required := by
  refine priced 10000 [(714,p 0x659314918a41528e612728f34618830c2),(179,p 0x659314916a41324e610728d24318818c2),(714,p 0x64a52818c6),(1607,p 0x5ad6)] ?_
  decide +kernel

theorem step78312 : Forces 13 101 10 [1,5,0,0,7,3,0,4,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step215754 : Forces 13 101 12 [1,5,9,0,7,3,0,4,0,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step215755 : Forces 13 101 12 [1,5,9,11,7,3,0,4,0,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step215756 : Forces 13 101 12 [1,5,9,0,7,3,11,4,0,8,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step215757 : Forces 13 101 12 [1,5,9,0,7,3,0,4,11,8,0,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step308591 : Forces 13 101 13 [1,5,9,0,7,3,0,4,0,8,11,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step308592 : Forces 13 101 13 [1,5,9,12,7,3,0,4,0,8,11,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step308593 : Forces 13 101 13 [1,5,9,0,7,3,12,4,0,8,11,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step308594 : Forces 13 101 13 [1,5,9,0,7,3,0,4,12,8,11,2] [] Required := by
  refine priced 40 [(3,p 0xa94730939478c41862083102),(1,p 0x4483982108)] ?_
  decide +kernel

theorem step215758 : Forces 13 101 12 [1,5,9,0,7,3,0,4,0,8,11,2] [] Required := by
  refine splitGap ?_ step308591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step308592⟩, True.intro⟩, True.intro⟩, step308593⟩, True.intro⟩, step308594⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138640 : Forces 13 101 11 [1,5,9,0,7,3,0,4,0,8,0,2] [] Required := by
  refine splitGap ?_ step215754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step215755⟩, True.intro⟩, True.intro⟩, step215756⟩, True.intro⟩, step215757⟩, True.intro⟩, step215758⟩, True.intro⟩
  decide +kernel

theorem step78313 : Forces 13 101 10 [1,5,9,0,7,3,0,4,0,8,0,2] [] Required := by
  refine advance 4 6 ?_ step138640
  decide +kernel

theorem step78314 : Forces 13 101 10 [1,5,0,9,7,3,0,4,0,8,0,2] [] Required := by
  refine priced 9998 [(556,p 0x3262d464c4a0a94730939441c834618830c2),(277,p 0x3262d464c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step78315 : Forces 13 101 10 [1,5,0,0,7,3,9,4,0,8,0,2] [] Required := by
  refine priced 10003 [(321,p 0x3262d464c4a0624e312614929344718838c2),(214,p 0x19316a325250292714930f24418820c2),(588,p 0x64c5a8a92940924318818c2),(1230,p 0x316b1218c6)] ?_
  decide +kernel

theorem step78316 : Forces 13 101 10 [1,5,0,0,7,3,0,4,9,8,0,2] [] Required := by
  refine priced 10002 [(667,p 0x3262d4316918b41528e612728d34618830c2),(333,p 0x3262d4316918b41324e610728d24418820c2)] ?_
  decide +kernel

theorem step308595 : Forces 13 101 13 [1,5,0,0,7,3,0,4,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step308596 : Forces 13 101 13 [1,5,12,0,7,3,0,4,0,8,9,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step308597 : Forces 13 101 13 [1,5,0,12,7,3,0,4,0,8,9,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step308598 : Forces 13 101 13 [1,5,0,0,7,3,12,4,0,8,9,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step380711 : Forces 13 101 14 [1,5,0,0,7,3,0,4,12,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step380712 : Forces 13 101 14 [1,5,13,0,7,3,0,4,12,8,9,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step380713 : Forces 13 101 14 [1,5,0,13,7,3,0,4,12,8,9,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step380714 : Forces 13 101 14 [1,5,0,0,7,3,13,4,12,8,9,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step308599 : Forces 13 101 13 [1,5,0,0,7,3,0,4,12,8,9,2] [] Required := by
  refine splitGap ?_ step380711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380712⟩, step380713⟩, True.intro⟩, True.intro⟩, step380714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215759 : Forces 13 101 12 [1,5,0,0,7,3,0,4,0,8,9,2] [] Required := by
  refine splitGap ?_ step308595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308596⟩, step308597⟩, True.intro⟩, True.intro⟩, step308598⟩, True.intro⟩, step308599⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138641 : Forces 13 101 11 [1,5,0,0,7,3,0,4,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step215759
  decide +kernel

theorem step78317 : Forces 13 101 10 [1,5,0,0,7,3,0,4,0,8,9,2] [] Required := by
  refine advance 4 6 ?_ step138641
  decide +kernel

theorem step37118 : Forces 13 101 9 [1,5,0,0,7,3,0,4,0,8,0,2] [] Required := by
  refine splitGap ?_ step78312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78313⟩, step78314⟩, True.intro⟩, True.intro⟩, step78315⟩, True.intro⟩, step78316⟩, True.intro⟩, step78317⟩, True.intro⟩
  decide +kernel

theorem step37119 : Forces 13 101 9 [1,5,0,0,7,3,0,4,0,0,8,2] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step16633 : Forces 13 101 8 [1,5,0,0,7,3,0,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step37113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37114⟩, step37115⟩, True.intro⟩, True.intro⟩, step37116⟩, True.intro⟩, step37117⟩, step37118⟩, step37119⟩, True.intro⟩
  decide +kernel

theorem step16634 : Forces 13 101 8 [1,5,0,0,0,3,7,4,0,0,0,2] [] Required := by
  refine priced 10003 [(111,p 0xcb2c98940c49c624c55344818840c2),(195,p 0xcb2c98940a49c524c44f24418820c2),(750,p 0xcb2a94940949c4a4c44d24418820c2),(527,p 0x32ca64a5034b1c318818c2),(750,p 0x19294a1218c6)] ?_
  decide +kernel

theorem step37120 : Forces 13 101 9 [1,5,0,0,0,3,0,4,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629231482649cc44f2c518828c2),(1,p 0x65931492641cc3cd24418820c2),(1,p 0x19314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step78318 : Forces 13 101 10 [1,5,8,0,0,3,0,4,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62278a41852082902),(1,p 0x32c98a49320e61e68841842082102),(1,p 0xc98a5111ce61a2908)] ?_
  decide +kernel

theorem step78319 : Forces 13 101 10 [1,5,8,9,0,3,0,4,7,0,0,2] [] Required := by
  refine priced 10000 [(526,p 0x32c98a48c520992730f18a40c51862883142),(1053,p 0x659294914a41324e61a3148)] ?_
  decide +kernel

theorem step78320 : Forces 13 101 10 [1,5,8,0,9,3,0,4,7,0,0,2] [] Required := by
  refine priced 10002 [(758,p 0x32c98a48c520a94730939468c41862083102),(151,p 0x32c98a48c520a94730939468841842082102)] ?_
  decide +kernel

theorem step78321 : Forces 13 101 10 [1,5,8,0,0,3,9,4,7,0,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step78322 : Forces 13 101 10 [1,5,8,0,0,3,0,4,7,9,0,2] [] Required := by
  refine priced 40 [(2,p 0x3262d4316918b41528e62268c41862083102),(2,p 0x19316a18b49320e61e68841842082102),(1,p 0x3262d44473986922106),(1,p 0xc98b5111ce61a2108),(1,p 0xc98b50f1ce61a2108)] ?_
  decide +kernel

theorem step78323 : Forces 13 101 10 [1,5,8,0,0,3,0,4,7,0,9,2] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step37121 : Forces 13 101 9 [1,5,8,0,0,3,0,4,7,0,0,2] [] Required := by
  refine splitGap ?_ step78318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step78319⟩, step78320⟩, True.intro⟩, step78321⟩, True.intro⟩, True.intro⟩, step78322⟩, step78323⟩, True.intro⟩
  decide +kernel

theorem step37122 : Forces 13 101 9 [1,5,0,8,0,3,0,4,7,0,0,2] [] Required := by
  refine priced 10000 [(357,p 0x659314918a41528e626414834618830c2),(143,p 0x659314918a41524e622394834618830c2),(71,p 0x659314918a41324e61e314834418820c2),(572,p 0x659314914a41324e61a314824418820c2)] ?_
  decide +kernel

theorem step37123 : Forces 13 101 9 [1,5,0,0,8,3,0,4,7,0,0,2] [] Required := by
  refine collision 4 6 7 9 11 ?_
  decide +kernel

theorem step37124 : Forces 13 101 9 [1,5,0,0,0,3,8,4,7,0,0,2] [] Required := by
  refine collision 5 7 7 9 11 ?_
  decide +kernel

theorem step37125 : Forces 13 101 9 [1,5,0,0,0,3,0,4,7,8,0,2] [] Required := by
  refine priced 10003 [(417,p 0x64c5a862d231682a51cc4cf34618830c2),(69,p 0x64c5a862d231682a49cc44d24418820c2),(660,p 0x64c5a862d231682641cc3cd24418820c2),(208,p 0x19316a1e39cc3491c318818c2)] ?_
  decide +kernel

theorem step78324 : Forces 13 101 10 [1,5,0,0,0,3,0,4,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step308600 : Forces 13 101 13 [1,5,9,0,0,3,0,4,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step380715 : Forces 13 101 14 [1,5,9,12,0,3,0,4,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step380716 : Forces 13 101 14 [1,5,9,12,13,3,0,4,7,0,8,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step380717 : Forces 13 101 14 [1,5,9,12,0,3,13,4,7,0,8,2] [] Required := by
  refine collision 0 4 5 9 27 ?_
  decide +kernel

theorem step380718 : Forces 13 101 14 [1,5,9,12,0,3,0,4,7,13,8,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step308601 : Forces 13 101 13 [1,5,9,12,0,3,0,4,7,0,8,2] [] Required := by
  refine splitGap ?_ step380715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380716⟩, True.intro⟩, step380717⟩, True.intro⟩, True.intro⟩, step380718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308602 : Forces 13 101 13 [1,5,9,0,12,3,0,4,7,0,8,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step308603 : Forces 13 101 13 [1,5,9,0,0,3,12,4,7,0,8,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step308604 : Forces 13 101 13 [1,5,9,0,0,3,0,4,7,12,8,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e68841842082102)] ?_
  decide +kernel

theorem step215760 : Forces 13 101 12 [1,5,9,0,0,3,0,4,7,0,8,2] [] Required := by
  refine splitGap ?_ step308600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step308601⟩, step308602⟩, True.intro⟩, step308603⟩, True.intro⟩, True.intro⟩, step308604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138642 : Forces 13 101 11 [1,5,9,0,0,3,0,4,7,0,8,2] [] Required := by
  refine advance 7 9 ?_ step215760
  decide +kernel

theorem step78325 : Forces 13 101 10 [1,5,9,0,0,3,0,4,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step138642
  decide +kernel

theorem step308605 : Forces 13 101 13 [1,5,0,9,0,3,0,4,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step380719 : Forces 13 101 14 [1,5,12,9,0,3,0,4,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step380720 : Forces 13 101 14 [1,5,12,9,13,3,0,4,7,0,8,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step380721 : Forces 13 101 14 [1,5,12,9,0,3,13,4,7,0,8,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step380722 : Forces 13 101 14 [1,5,12,9,0,3,0,4,7,13,8,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step308606 : Forces 13 101 13 [1,5,12,9,0,3,0,4,7,0,8,2] [] Required := by
  refine splitGap ?_ step380719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380720⟩, True.intro⟩, step380721⟩, True.intro⟩, True.intro⟩, step380722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step308607 : Forces 13 101 13 [1,5,0,9,12,3,0,4,7,0,8,2] [] Required := by
  refine priced 9997 [(345,p 0xc98a48c520a94730939441c834618830c2),(86,p 0x64c52462904c939841ca34618830c2),(603,p 0x64c52462904c939841ca34418820c2)] ?_
  decide +kernel

theorem step308608 : Forces 13 101 13 [1,5,0,9,0,3,12,4,7,0,8,2] [] Required := by
  refine priced 10005 [(455,p 0xc98a48c520628e31462649483c618830c2),(454,p 0x32629229481e314824418820c2)] ?_
  decide +kernel

theorem step308609 : Forces 13 101 13 [1,5,0,9,0,3,0,4,7,12,8,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step215761 : Forces 13 101 12 [1,5,0,9,0,3,0,4,7,0,8,2] [] Required := by
  refine splitGap ?_ step308605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308606⟩, True.intro⟩, step308607⟩, True.intro⟩, step308608⟩, True.intro⟩, True.intro⟩, step308609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138643 : Forces 13 101 11 [1,5,0,9,0,3,0,4,7,0,8,2] [] Required := by
  refine advance 7 9 ?_ step215761
  decide +kernel

theorem step78326 : Forces 13 101 10 [1,5,0,9,0,3,0,4,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step138643
  decide +kernel

theorem step78327 : Forces 13 101 10 [1,5,0,0,9,3,0,4,7,0,8,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a41528e612728f34618830c2),(1,p 0x19314918a41324e610728d2c418820c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step78328 : Forces 13 101 10 [1,5,0,0,0,3,9,4,7,0,8,2] [] Required := by
  refine priced 10002 [(952,p 0x64c524529044f24418820c2),(477,p 0x3252923cd24418820c2),(476,p 0x62943491c318818c2)] ?_
  decide +kernel

theorem step78329 : Forces 13 101 10 [1,5,0,0,0,3,0,4,7,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step37126 : Forces 13 101 9 [1,5,0,0,0,3,0,4,7,0,8,2] [] Required := by
  refine splitGap ?_ step78324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78325⟩, step78326⟩, step78327⟩, True.intro⟩, step78328⟩, True.intro⟩, True.intro⟩, step78329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16635 : Forces 13 101 8 [1,5,0,0,0,3,0,4,7,0,0,2] [] Required := by
  refine splitGap ?_ step37120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37121⟩, step37122⟩, step37123⟩, True.intro⟩, step37124⟩, True.intro⟩, True.intro⟩, step37125⟩, step37126⟩, True.intro⟩
  decide +kernel

end Pure13L101
