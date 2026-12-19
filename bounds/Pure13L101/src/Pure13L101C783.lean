import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31716 : Forces 13 101 9 [1,3,0,5,0,6,0,0,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e62239482c518828c2),(1,p 0xcb262924d320e61e314824418820c2),(1,p 0x3262944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step31717 : Forces 13 101 9 [1,3,8,5,0,6,0,0,7,0,0,2] [] Required := by
  refine priced 10003 [(417,p 0x65931492a990730f1ca40e51862883142),(208,p 0xcb252925511ce61a2948),(625,p 0xcb252924d11ce61a2948),(1458,p 0x32a94a4933c7398294a),(625,p 0xc94a5133c7398294a)] ?_
  decide +kernel

theorem step67174 : Forces 13 101 10 [1,3,0,5,8,6,0,0,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314932992730839439c82c518828c2),(1,p 0x32c98a4934c839839ca24418820c2),(1,p 0x64c5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step67175 : Forces 13 101 10 [1,3,9,5,8,6,0,0,7,0,0,2] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step67176 : Forces 13 101 10 [1,3,0,5,8,6,9,0,7,0,0,2] [] Required := by
  refine priced 10000 [(556,p 0x32c98a499290714830941442083c618830c2),(277,p 0x1964c524a928389418420a34518828c2),(1945,p 0x2e5294)] ?_
  decide +kernel

theorem step67177 : Forces 13 101 10 [1,3,0,5,8,6,0,9,7,0,0,2] [] Required := by
  refine priced 9997 [(625,p 0x32c98a48c520a94730939441c834618830c2),(208,p 0x32c98a48c520992730839439c834618830c2),(1250,p 0x2e5294)] ?_
  decide +kernel

theorem step122880 : Forces 13 101 11 [1,3,0,5,8,6,0,0,7,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step122881 : Forces 13 101 11 [1,3,10,5,8,6,0,0,7,9,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step122882 : Forces 13 101 11 [1,3,0,5,8,6,10,0,7,9,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step122883 : Forces 13 101 11 [1,3,0,5,8,6,0,10,7,9,0,2] [] Required := by
  refine priced 9997 [(625,p 0x19316a18b48c5a0a94730939441c834618830c2),(208,p 0x19316a18b48c5a0992730839439c834618830c2)] ?_
  decide +kernel

theorem step122884 : Forces 13 101 11 [1,3,0,5,8,6,0,0,7,9,10,2] [] Required := by
  refine collision 3 6 9 11 19 ?_
  decide +kernel

theorem step67178 : Forces 13 101 10 [1,3,0,5,8,6,0,0,7,9,0,2] [] Required := by
  refine splitGap ?_ step122880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122881⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122882⟩, step122883⟩, True.intro⟩, True.intro⟩, step122884⟩, True.intro⟩
  decide +kernel

theorem step122885 : Forces 13 101 11 [1,3,0,5,8,6,0,0,7,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step122886 : Forces 13 101 11 [1,3,10,5,8,6,0,0,7,0,9,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step285726 : Forces 13 101 13 [1,3,0,5,8,6,10,0,7,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step285727 : Forces 13 101 13 [1,3,12,5,8,6,10,0,7,0,9,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step285728 : Forces 13 101 13 [1,3,0,5,8,6,10,12,7,0,9,2] [] Required := by
  refine collision 3 6 7 9 19 ?_
  decide +kernel

theorem step285729 : Forces 13 101 13 [1,3,0,5,8,6,10,0,7,12,9,2] [] Required := by
  refine collision 3 6 8 10 19 ?_
  decide +kernel

theorem step196459 : Forces 13 101 12 [1,3,0,5,8,6,10,0,7,0,9,2] [] Required := by
  refine splitGap ?_ step285726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285727⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285728⟩, True.intro⟩, step285729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122887 : Forces 13 101 11 [1,3,0,5,8,6,10,0,7,0,9,2] [] Required := by
  refine advance 10 12 ?_ step196459
  decide +kernel

theorem step122888 : Forces 13 101 11 [1,3,0,5,8,6,0,10,7,0,9,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520a92730939441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step122889 : Forces 13 101 11 [1,3,0,5,8,6,0,0,7,10,9,2] [] Required := by
  refine collision 3 6 9 11 19 ?_
  decide +kernel

theorem step67179 : Forces 13 101 10 [1,3,0,5,8,6,0,0,7,0,9,2] [] Required := by
  refine splitGap ?_ step122885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122886⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122887⟩, step122888⟩, True.intro⟩, step122889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31718 : Forces 13 101 9 [1,3,0,5,8,6,0,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step67174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67175⟩, True.intro⟩, True.intro⟩, True.intro⟩, step67176⟩, step67177⟩, True.intro⟩, step67178⟩, step67179⟩, True.intro⟩
  decide +kernel

theorem step67180 : Forces 13 101 10 [1,3,0,5,0,6,8,0,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062239482c518828c2),(1,p 0x6593149264a0e21061e314824418820c2),(1,p 0xc98a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step67181 : Forces 13 101 10 [1,3,9,5,0,6,8,0,7,0,0,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step67182 : Forces 13 101 10 [1,3,0,5,9,6,8,0,7,0,0,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step122890 : Forces 13 101 11 [1,3,0,5,0,6,8,9,7,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0xcb2629231482239482c518828c2),(1,p 0x65931491e314824418820c2),(1,p 0x19314a1a29481c318818c2)] ?_
  decide +kernel

theorem step122891 : Forces 13 101 11 [1,3,10,5,0,6,8,9,7,0,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step122892 : Forces 13 101 11 [1,3,0,5,10,6,8,9,7,0,0,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step122893 : Forces 13 101 11 [1,3,0,5,0,6,8,9,7,10,0,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step196460 : Forces 13 101 12 [1,3,0,5,0,6,8,9,7,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step196461 : Forces 13 101 12 [1,3,11,5,0,6,8,9,7,0,10,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step196462 : Forces 13 101 12 [1,3,0,5,11,6,8,9,7,0,10,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step196463 : Forces 13 101 12 [1,3,0,5,0,6,8,9,7,11,10,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step122894 : Forces 13 101 11 [1,3,0,5,0,6,8,9,7,0,10,2] [] Required := by
  refine splitGap ?_ step196460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196461⟩, True.intro⟩, step196462⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67183 : Forces 13 101 10 [1,3,0,5,0,6,8,9,7,0,0,2] [] Required := by
  refine splitGap ?_ step122890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122891⟩, True.intro⟩, step122892⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122893⟩, step122894⟩, True.intro⟩
  decide +kernel

theorem step67184 : Forces 13 101 10 [1,3,0,5,0,6,8,0,7,9,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step122895 : Forces 13 101 11 [1,3,0,5,0,6,8,0,7,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step122896 : Forces 13 101 11 [1,3,10,5,0,6,8,0,7,0,9,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step285730 : Forces 13 101 13 [1,3,0,5,10,6,8,0,7,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step285731 : Forces 13 101 13 [1,3,12,5,10,6,8,0,7,0,9,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step285732 : Forces 13 101 13 [1,3,0,5,10,6,8,12,7,0,9,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520528e34618830c2),(454,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step285733 : Forces 13 101 13 [1,3,0,5,10,6,8,0,7,12,9,2] [] Required := by
  refine collision 3 6 9 11 21 ?_
  decide +kernel

theorem step196464 : Forces 13 101 12 [1,3,0,5,10,6,8,0,7,0,9,2] [] Required := by
  refine splitGap ?_ step285730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285732⟩, True.intro⟩, step285733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122897 : Forces 13 101 11 [1,3,0,5,10,6,8,0,7,0,9,2] [] Required := by
  refine advance 10 12 ?_ step196464
  decide +kernel

theorem step285734 : Forces 13 101 13 [1,3,0,5,0,6,8,10,7,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step285735 : Forces 13 101 13 [1,3,12,5,0,6,8,10,7,0,9,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step285736 : Forces 13 101 13 [1,3,0,5,12,6,8,10,7,0,9,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step285737 : Forces 13 101 13 [1,3,0,5,0,6,8,10,7,12,9,2] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step196465 : Forces 13 101 12 [1,3,0,5,0,6,8,10,7,0,9,2] [] Required := by
  refine splitGap ?_ step285734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285735⟩, True.intro⟩, step285736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122898 : Forces 13 101 11 [1,3,0,5,0,6,8,10,7,0,9,2] [] Required := by
  refine advance 10 12 ?_ step196465
  decide +kernel

theorem step285738 : Forces 13 101 13 [1,3,0,5,0,6,8,0,7,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step285739 : Forces 13 101 13 [1,3,12,5,0,6,8,0,7,10,9,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step285740 : Forces 13 101 13 [1,3,0,5,12,6,8,0,7,10,9,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step285741 : Forces 13 101 13 [1,3,0,5,0,6,8,12,7,10,9,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step196466 : Forces 13 101 12 [1,3,0,5,0,6,8,0,7,10,9,2] [] Required := by
  refine splitGap ?_ step285738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285739⟩, True.intro⟩, step285740⟩, True.intro⟩, True.intro⟩, step285741⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122899 : Forces 13 101 11 [1,3,0,5,0,6,8,0,7,10,9,2] [] Required := by
  refine advance 10 12 ?_ step196466
  decide +kernel

theorem step67185 : Forces 13 101 10 [1,3,0,5,0,6,8,0,7,0,9,2] [] Required := by
  refine splitGap ?_ step122895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122896⟩, True.intro⟩, step122897⟩, True.intro⟩, True.intro⟩, step122898⟩, True.intro⟩, step122899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31719 : Forces 13 101 9 [1,3,0,5,0,6,8,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step67180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67181⟩, True.intro⟩, step67182⟩, True.intro⟩, True.intro⟩, step67183⟩, True.intro⟩, step67184⟩, step67185⟩, True.intro⟩
  decide +kernel

theorem step67186 : Forces 13 101 10 [1,3,0,5,0,6,0,8,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step67187 : Forces 13 101 10 [1,3,9,5,0,6,0,8,7,0,0,2] [] Required := by
  refine priced 10000 [(357,p 0x32c98a48c520a9473111ca40c51862883142),(357,p 0x659294914a41320e61a2948),(1429,p 0xc98a5111ce61a2948)] ?_
  decide +kernel

theorem step67188 : Forces 13 101 10 [1,3,0,5,9,6,0,8,7,0,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step67189 : Forces 13 101 10 [1,3,0,5,0,6,9,8,7,0,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step122900 : Forces 13 101 11 [1,3,0,5,0,6,0,8,7,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step122901 : Forces 13 101 11 [1,3,10,5,0,6,0,8,7,9,0,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step122902 : Forces 13 101 11 [1,3,0,5,10,6,0,8,7,9,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step122903 : Forces 13 101 11 [1,3,0,5,0,6,10,8,7,9,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step196467 : Forces 13 101 12 [1,3,0,5,0,6,0,8,7,9,10,2] [11] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step196468 : Forces 13 101 12 [1,3,11,5,0,6,0,8,7,9,10,2] [] Required := by
  refine collision 1 4 9 11 19 ?_
  decide +kernel

theorem step196469 : Forces 13 101 12 [1,3,0,5,11,6,0,8,7,9,10,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step196470 : Forces 13 101 12 [1,3,0,5,0,6,11,8,7,9,10,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step122904 : Forces 13 101 11 [1,3,0,5,0,6,0,8,7,9,10,2] [] Required := by
  refine splitGap ?_ step196467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196468⟩, True.intro⟩, step196469⟩, True.intro⟩, step196470⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67190 : Forces 13 101 10 [1,3,0,5,0,6,0,8,7,9,0,2] [] Required := by
  refine splitGap ?_ step122900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122901⟩, True.intro⟩, step122902⟩, True.intro⟩, step122903⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122904⟩, True.intro⟩
  decide +kernel

theorem step122905 : Forces 13 101 11 [1,3,0,5,0,6,0,8,7,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step122906 : Forces 13 101 11 [1,3,10,5,0,6,0,8,7,0,9,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step122907 : Forces 13 101 11 [1,3,0,5,10,6,0,8,7,0,9,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step285742 : Forces 13 101 13 [1,3,0,5,0,6,10,8,7,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step285743 : Forces 13 101 13 [1,3,12,5,0,6,10,8,7,0,9,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step285744 : Forces 13 101 13 [1,3,0,5,12,6,10,8,7,0,9,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step285745 : Forces 13 101 13 [1,3,0,5,0,6,10,8,7,12,9,2] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step196471 : Forces 13 101 12 [1,3,0,5,0,6,10,8,7,0,9,2] [] Required := by
  refine splitGap ?_ step285742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285743⟩, True.intro⟩, step285744⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122908 : Forces 13 101 11 [1,3,0,5,0,6,10,8,7,0,9,2] [] Required := by
  refine advance 10 12 ?_ step196471
  decide +kernel

theorem step285746 : Forces 13 101 13 [1,3,0,5,0,6,0,8,7,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step285747 : Forces 13 101 13 [1,3,12,5,0,6,0,8,7,10,9,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step285748 : Forces 13 101 13 [1,3,0,5,12,6,0,8,7,10,9,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step285749 : Forces 13 101 13 [1,3,0,5,0,6,12,8,7,10,9,2] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step196472 : Forces 13 101 12 [1,3,0,5,0,6,0,8,7,10,9,2] [] Required := by
  refine splitGap ?_ step285746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285747⟩, True.intro⟩, step285748⟩, True.intro⟩, step285749⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122909 : Forces 13 101 11 [1,3,0,5,0,6,0,8,7,10,9,2] [] Required := by
  refine advance 10 12 ?_ step196472
  decide +kernel

theorem step67191 : Forces 13 101 10 [1,3,0,5,0,6,0,8,7,0,9,2] [] Required := by
  refine splitGap ?_ step122905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122906⟩, True.intro⟩, step122907⟩, True.intro⟩, step122908⟩, True.intro⟩, True.intro⟩, step122909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31720 : Forces 13 101 9 [1,3,0,5,0,6,0,8,7,0,0,2] [] Required := by
  refine splitGap ?_ step67186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67187⟩, True.intro⟩, step67188⟩, True.intro⟩, step67189⟩, True.intro⟩, True.intro⟩, step67190⟩, step67191⟩, True.intro⟩
  decide +kernel

theorem step67192 : Forces 13 101 10 [1,3,0,5,0,6,0,0,7,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62239482c518828c2),(1,p 0x64c5a862d24d320e61e314824418820c2),(1,p 0x3262d44d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step67193 : Forces 13 101 10 [1,3,9,5,0,6,0,0,7,8,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d431693299273111ca40a51852882942),(2,p 0x3262d44d11ce61a2948)] ?_
  decide +kernel

theorem step67194 : Forces 13 101 10 [1,3,0,5,9,6,0,0,7,8,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step67195 : Forces 13 101 10 [1,3,0,5,0,6,9,0,7,8,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step122910 : Forces 13 101 11 [1,3,0,5,0,6,0,9,7,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step122911 : Forces 13 101 11 [1,3,10,5,0,6,0,9,7,8,0,2] [] Required := by
  refine collision 2 4 8 10 15 ?_
  decide +kernel

theorem step122912 : Forces 13 101 11 [1,3,0,5,10,6,0,9,7,8,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step122913 : Forces 13 101 11 [1,3,0,5,0,6,10,9,7,8,0,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step196473 : Forces 13 101 12 [1,3,0,5,0,6,0,9,7,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step196474 : Forces 13 101 12 [1,3,11,5,0,6,0,9,7,8,10,2] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step196475 : Forces 13 101 12 [1,3,0,5,11,6,0,9,7,8,10,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step196476 : Forces 13 101 12 [1,3,0,5,0,6,11,9,7,8,10,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step122914 : Forces 13 101 11 [1,3,0,5,0,6,0,9,7,8,10,2] [] Required := by
  refine splitGap ?_ step196473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196474⟩, True.intro⟩, step196475⟩, True.intro⟩, step196476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67196 : Forces 13 101 10 [1,3,0,5,0,6,0,9,7,8,0,2] [] Required := by
  refine splitGap ?_ step122910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122911⟩, True.intro⟩, step122912⟩, True.intro⟩, step122913⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122914⟩, True.intro⟩
  decide +kernel

theorem step122915 : Forces 13 101 11 [1,3,0,5,0,6,0,0,7,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step122916 : Forces 13 101 11 [1,3,10,5,0,6,0,0,7,8,9,2] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step122917 : Forces 13 101 11 [1,3,0,5,10,6,0,0,7,8,9,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step285750 : Forces 13 101 13 [1,3,0,5,0,6,10,0,7,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step285751 : Forces 13 101 13 [1,3,12,5,0,6,10,0,7,8,9,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step285752 : Forces 13 101 13 [1,3,0,5,12,6,10,0,7,8,9,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step285753 : Forces 13 101 13 [1,3,0,5,0,6,10,12,7,8,9,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step196477 : Forces 13 101 12 [1,3,0,5,0,6,10,0,7,8,9,2] [] Required := by
  refine splitGap ?_ step285750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285751⟩, True.intro⟩, step285752⟩, True.intro⟩, True.intro⟩, step285753⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122918 : Forces 13 101 11 [1,3,0,5,0,6,10,0,7,8,9,2] [] Required := by
  refine advance 10 12 ?_ step196477
  decide +kernel

theorem step122919 : Forces 13 101 11 [1,3,0,5,0,6,0,10,7,8,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step67197 : Forces 13 101 10 [1,3,0,5,0,6,0,0,7,8,9,2] [] Required := by
  refine splitGap ?_ step122915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122916⟩, True.intro⟩, step122917⟩, True.intro⟩, step122918⟩, step122919⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31721 : Forces 13 101 9 [1,3,0,5,0,6,0,0,7,8,0,2] [] Required := by
  refine splitGap ?_ step67192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67193⟩, True.intro⟩, step67194⟩, True.intro⟩, step67195⟩, step67196⟩, True.intro⟩, True.intro⟩, step67197⟩, True.intro⟩
  decide +kernel

theorem step67198 : Forces 13 101 10 [1,3,0,5,0,6,0,0,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step67199 : Forces 13 101 10 [1,3,9,5,0,6,0,0,7,0,8,2] [] Required := by
  refine priced 3 [(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step196478 : Forces 13 101 12 [1,3,0,5,9,6,0,0,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step196479 : Forces 13 101 12 [1,3,11,5,9,6,0,0,7,0,8,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step285754 : Forces 13 101 13 [1,3,0,5,9,6,11,0,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step285755 : Forces 13 101 13 [1,3,12,5,9,6,11,0,7,0,8,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step366787 : Forces 13 101 14 [1,3,0,5,9,6,11,12,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366788 : Forces 13 101 14 [1,3,13,5,9,6,11,12,7,0,8,2] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step366789 : Forces 13 101 14 [1,3,0,5,9,6,11,12,7,13,8,2] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step285756 : Forces 13 101 13 [1,3,0,5,9,6,11,12,7,0,8,2] [] Required := by
  refine splitGap ?_ step366787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285757 : Forces 13 101 13 [1,3,0,5,9,6,11,0,7,12,8,2] [] Required := by
  refine collision 3 6 9 11 20 ?_
  decide +kernel

theorem step196480 : Forces 13 101 12 [1,3,0,5,9,6,11,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step285754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285755⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285756⟩, True.intro⟩, step285757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285758 : Forces 13 101 13 [1,3,0,5,9,6,0,11,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step285759 : Forces 13 101 13 [1,3,12,5,9,6,0,11,7,0,8,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step285760 : Forces 13 101 13 [1,3,0,5,9,6,12,11,7,0,8,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step285761 : Forces 13 101 13 [1,3,0,5,9,6,0,11,7,12,8,2] [] Required := by
  refine collision 3 6 9 11 20 ?_
  decide +kernel

theorem step196481 : Forces 13 101 12 [1,3,0,5,9,6,0,11,7,0,8,2] [] Required := by
  refine splitGap ?_ step285758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285759⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285760⟩, True.intro⟩, True.intro⟩, step285761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285762 : Forces 13 101 13 [1,3,0,5,9,6,0,0,7,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step285763 : Forces 13 101 13 [1,3,12,5,9,6,0,0,7,11,8,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step285764 : Forces 13 101 13 [1,3,0,5,9,6,12,0,7,11,8,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step285765 : Forces 13 101 13 [1,3,0,5,9,6,0,12,7,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step196482 : Forces 13 101 12 [1,3,0,5,9,6,0,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step285762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285763⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285764⟩, step285765⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122920 : Forces 13 101 11 [1,3,0,5,9,6,0,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step196478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196479⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196480⟩, step196481⟩, True.intro⟩, step196482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67200 : Forces 13 101 10 [1,3,0,5,9,6,0,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step122920
  decide +kernel

theorem step196483 : Forces 13 101 12 [1,3,0,5,0,6,9,0,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step196484 : Forces 13 101 12 [1,3,11,5,0,6,9,0,7,0,8,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step285766 : Forces 13 101 13 [1,3,0,5,11,6,9,0,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step285767 : Forces 13 101 13 [1,3,12,5,11,6,9,0,7,0,8,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step366790 : Forces 13 101 14 [1,3,0,5,11,6,9,12,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step366791 : Forces 13 101 14 [1,3,13,5,11,6,9,12,7,0,8,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step366792 : Forces 13 101 14 [1,3,0,5,11,6,9,12,7,13,8,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step285768 : Forces 13 101 13 [1,3,0,5,11,6,9,12,7,0,8,2] [] Required := by
  refine splitGap ?_ step366790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step366792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285769 : Forces 13 101 13 [1,3,0,5,11,6,9,0,7,12,8,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step196485 : Forces 13 101 12 [1,3,0,5,11,6,9,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step285766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285767⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285768⟩, True.intro⟩, step285769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285770 : Forces 13 101 13 [1,3,0,5,0,6,9,11,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step285771 : Forces 13 101 13 [1,3,12,5,0,6,9,11,7,0,8,2] [] Required := by
  refine collision 1 4 6 8 20 ?_
  decide +kernel

theorem step285772 : Forces 13 101 13 [1,3,0,5,12,6,9,11,7,0,8,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step285773 : Forces 13 101 13 [1,3,0,5,0,6,9,11,7,12,8,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step196486 : Forces 13 101 12 [1,3,0,5,0,6,9,11,7,0,8,2] [] Required := by
  refine splitGap ?_ step285770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285771⟩, True.intro⟩, step285772⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285774 : Forces 13 101 13 [1,3,0,5,0,6,9,0,7,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step285775 : Forces 13 101 13 [1,3,12,5,0,6,9,0,7,11,8,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step285776 : Forces 13 101 13 [1,3,0,5,12,6,9,0,7,11,8,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step285777 : Forces 13 101 13 [1,3,0,5,0,6,9,12,7,11,8,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step196487 : Forces 13 101 12 [1,3,0,5,0,6,9,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step285774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285775⟩, True.intro⟩, step285776⟩, True.intro⟩, True.intro⟩, step285777⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122921 : Forces 13 101 11 [1,3,0,5,0,6,9,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step196483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196484⟩, True.intro⟩, step196485⟩, True.intro⟩, True.intro⟩, step196486⟩, True.intro⟩, step196487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67201 : Forces 13 101 10 [1,3,0,5,0,6,9,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step122921
  decide +kernel

theorem step196488 : Forces 13 101 12 [1,3,0,5,0,6,0,9,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step196489 : Forces 13 101 12 [1,3,11,5,0,6,0,9,7,0,8,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step196490 : Forces 13 101 12 [1,3,0,5,11,6,0,9,7,0,8,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step285778 : Forces 13 101 13 [1,3,0,5,0,6,11,9,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step285779 : Forces 13 101 13 [1,3,12,5,0,6,11,9,7,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step285780 : Forces 13 101 13 [1,3,0,5,12,6,11,9,7,0,8,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step285781 : Forces 13 101 13 [1,3,0,5,0,6,11,9,7,12,8,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step196491 : Forces 13 101 12 [1,3,0,5,0,6,11,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step285778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285779⟩, True.intro⟩, step285780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285782 : Forces 13 101 13 [1,3,0,5,0,6,0,9,7,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step285783 : Forces 13 101 13 [1,3,12,5,0,6,0,9,7,11,8,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step285784 : Forces 13 101 13 [1,3,0,5,12,6,0,9,7,11,8,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step285785 : Forces 13 101 13 [1,3,0,5,0,6,12,9,7,11,8,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step196492 : Forces 13 101 12 [1,3,0,5,0,6,0,9,7,11,8,2] [] Required := by
  refine splitGap ?_ step285782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285783⟩, True.intro⟩, step285784⟩, True.intro⟩, step285785⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122922 : Forces 13 101 11 [1,3,0,5,0,6,0,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step196488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196489⟩, True.intro⟩, step196490⟩, True.intro⟩, step196491⟩, True.intro⟩, True.intro⟩, step196492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67202 : Forces 13 101 10 [1,3,0,5,0,6,0,9,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step122922
  decide +kernel

theorem step196493 : Forces 13 101 12 [1,3,0,5,0,6,0,0,7,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step196494 : Forces 13 101 12 [1,3,11,5,0,6,0,0,7,9,8,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step196495 : Forces 13 101 12 [1,3,0,5,11,6,0,0,7,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step196496 : Forces 13 101 12 [1,3,0,5,0,6,11,0,7,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step285786 : Forces 13 101 13 [1,3,0,5,0,6,0,11,7,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step285787 : Forces 13 101 13 [1,3,12,5,0,6,0,11,7,9,8,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step285788 : Forces 13 101 13 [1,3,0,5,12,6,0,11,7,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step285789 : Forces 13 101 13 [1,3,0,5,0,6,12,11,7,9,8,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step196497 : Forces 13 101 12 [1,3,0,5,0,6,0,11,7,9,8,2] [] Required := by
  refine splitGap ?_ step285786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285787⟩, True.intro⟩, step285788⟩, True.intro⟩, step285789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122923 : Forces 13 101 11 [1,3,0,5,0,6,0,0,7,9,8,2] [] Required := by
  refine splitGap ?_ step196493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196494⟩, True.intro⟩, step196495⟩, True.intro⟩, step196496⟩, step196497⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67203 : Forces 13 101 10 [1,3,0,5,0,6,0,0,7,9,8,2] [] Required := by
  refine advance 10 12 ?_ step122923
  decide +kernel

theorem step31722 : Forces 13 101 9 [1,3,0,5,0,6,0,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step67198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67199⟩, True.intro⟩, step67200⟩, True.intro⟩, step67201⟩, step67202⟩, True.intro⟩, step67203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14344 : Forces 13 101 8 [1,3,0,5,0,6,0,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step31716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31717⟩, True.intro⟩, step31718⟩, True.intro⟩, step31719⟩, step31720⟩, True.intro⟩, step31721⟩, step31722⟩, True.intro⟩
  decide +kernel

theorem step31723 : Forces 13 101 9 [1,3,0,5,0,6,0,0,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step31724 : Forces 13 101 9 [1,3,8,5,0,6,0,0,0,7,0,2] [] Required := by
  refine priced 10000 [(588,p 0x64c5a8caaa92730f18a40c51852882942),(294,p 0xc98b5154d11ce61a2948),(1177,p 0xc98b5134d11ce61a2948),(294,p 0x62d64d3447398294a)] ?_
  decide +kernel

theorem step67204 : Forces 13 101 10 [1,3,0,5,8,6,0,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb2992730839439c82c518828c2),(1,p 0x3262d46534c839839ca24418820c2),(1,p 0x19316a269a239cc1c318818c2)] ?_
  decide +kernel

theorem step67205 : Forces 13 101 10 [1,3,9,5,8,6,0,0,0,7,0,2] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step122924 : Forces 13 101 11 [1,3,0,5,8,6,9,0,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step122925 : Forces 13 101 11 [1,3,10,5,8,6,9,0,0,7,0,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step122926 : Forces 13 101 11 [1,3,0,5,8,6,9,10,0,7,0,2] [] Required := by
  refine collision 3 6 6 8 19 ?_
  decide +kernel

theorem step196498 : Forces 13 101 12 [1,3,0,5,8,6,9,0,10,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step196499 : Forces 13 101 12 [1,3,11,5,8,6,9,0,10,7,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step196500 : Forces 13 101 12 [1,3,0,5,8,6,9,11,10,7,0,2] [] Required := by
  refine collision 3 7 7 10 28 ?_
  decide +kernel

theorem step196501 : Forces 13 101 12 [1,3,0,5,8,6,9,0,10,7,11,2] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step122927 : Forces 13 101 11 [1,3,0,5,8,6,9,0,10,7,0,2] [] Required := by
  refine splitGap ?_ step196498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196500⟩, True.intro⟩, True.intro⟩, step196501⟩, True.intro⟩
  decide +kernel

theorem step122928 : Forces 13 101 11 [1,3,0,5,8,6,9,0,0,7,10,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step67206 : Forces 13 101 10 [1,3,0,5,8,6,9,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step122924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122926⟩, step122927⟩, True.intro⟩, step122928⟩, True.intro⟩
  decide +kernel

theorem step67207 : Forces 13 101 10 [1,3,0,5,8,6,0,9,0,7,0,2] [] Required := by
  refine priced 9997 [(833,p 0x3262d464c4a0a92730839441c834618830c2),(834,p 0x18b5894a439ce)] ?_
  decide +kernel

theorem step122929 : Forces 13 101 11 [1,3,0,5,8,6,0,0,9,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316932992730839439c82c518828c2),(1,p 0x19316a18b4934c839839ca24418820c2),(1,p 0x64c5a89a239cc1c318818c2)] ?_
  decide +kernel

theorem step122930 : Forces 13 101 11 [1,3,10,5,8,6,0,0,9,7,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step122931 : Forces 13 101 11 [1,3,0,5,8,6,10,0,9,7,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step122932 : Forces 13 101 11 [1,3,0,5,8,6,0,10,9,7,0,2] [] Required := by
  refine collision 3 6 7 9 19 ?_
  decide +kernel

theorem step122933 : Forces 13 101 11 [1,3,0,5,8,6,0,0,9,7,10,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step67208 : Forces 13 101 10 [1,3,0,5,8,6,0,0,9,7,0,2] [] Required := by
  refine splitGap ?_ step122929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122930⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122931⟩, step122932⟩, True.intro⟩, True.intro⟩, step122933⟩, True.intro⟩
  decide +kernel

theorem step122934 : Forces 13 101 11 [1,3,0,5,8,6,0,0,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb2992730839439c82c518828c2),(1,p 0x6534c839839ca24418820c2),(1,p 0x269a239cc1c318818c2)] ?_
  decide +kernel

theorem step122935 : Forces 13 101 11 [1,3,10,5,8,6,0,0,0,7,9,2] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step122936 : Forces 13 101 11 [1,3,0,5,8,6,10,0,0,7,9,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step285790 : Forces 13 101 13 [1,3,0,5,8,6,0,10,0,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step285791 : Forces 13 101 13 [1,3,12,5,8,6,0,10,0,7,9,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step285792 : Forces 13 101 13 [1,3,0,5,8,6,12,10,0,7,9,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step285793 : Forces 13 101 13 [1,3,0,5,8,6,0,10,12,7,9,2] [] Required := by
  refine collision 3 6 8 10 19 ?_
  decide +kernel

theorem step196502 : Forces 13 101 12 [1,3,0,5,8,6,0,10,0,7,9,2] [] Required := by
  refine splitGap ?_ step285790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285791⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285792⟩, True.intro⟩, step285793⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122937 : Forces 13 101 11 [1,3,0,5,8,6,0,10,0,7,9,2] [] Required := by
  refine advance 10 12 ?_ step196502
  decide +kernel

theorem step285794 : Forces 13 101 13 [1,3,0,5,8,6,0,0,10,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step285795 : Forces 13 101 13 [1,3,12,5,8,6,0,0,10,7,9,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step285796 : Forces 13 101 13 [1,3,0,5,8,6,12,0,10,7,9,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step436135 : Forces 13 101 16 [1,3,0,5,8,6,0,12,10,7,9,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step436136 : Forces 13 101 16 [1,3,15,5,8,6,0,12,10,7,9,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step436137 : Forces 13 101 16 [1,3,0,5,8,6,15,12,10,7,9,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step413045 : Forces 13 101 15 [1,3,0,5,8,6,0,12,10,7,9,2] [] Required := by
  refine splitGap ?_ step436135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436136⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step366793 : Forces 13 101 14 [1,3,0,5,8,6,0,12,10,7,9,2] [] Required := by
  refine advance 4 6 ?_ step413045
  decide +kernel

theorem step285797 : Forces 13 101 13 [1,3,0,5,8,6,0,12,10,7,9,2] [] Required := by
  refine advance 3 5 ?_ step366793
  decide +kernel

theorem step196503 : Forces 13 101 12 [1,3,0,5,8,6,0,0,10,7,9,2] [] Required := by
  refine splitGap ?_ step285794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285795⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285796⟩, step285797⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122938 : Forces 13 101 11 [1,3,0,5,8,6,0,0,10,7,9,2] [] Required := by
  refine advance 10 12 ?_ step196503
  decide +kernel

theorem step67209 : Forces 13 101 10 [1,3,0,5,8,6,0,0,0,7,9,2] [] Required := by
  refine splitGap ?_ step122934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122935⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122936⟩, step122937⟩, step122938⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31725 : Forces 13 101 9 [1,3,0,5,8,6,0,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step67204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67205⟩, True.intro⟩, True.intro⟩, True.intro⟩, step67206⟩, step67207⟩, step67208⟩, True.intro⟩, step67209⟩, True.intro⟩
  decide +kernel

theorem step67210 : Forces 13 101 10 [1,3,0,5,0,6,8,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step67211 : Forces 13 101 10 [1,3,9,5,0,6,8,0,0,7,0,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step67212 : Forces 13 101 10 [1,3,0,5,9,6,8,0,0,7,0,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step122939 : Forces 13 101 11 [1,3,0,5,0,6,8,9,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step122940 : Forces 13 101 11 [1,3,10,5,0,6,8,9,0,7,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step122941 : Forces 13 101 11 [1,3,0,5,10,6,8,9,0,7,0,2] [] Required := by
  refine priced 25 [(1,p 0xc98b519312814938a4984a4a3c618830c2),(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step122942 : Forces 13 101 11 [1,3,0,5,0,6,8,9,10,7,0,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step122943 : Forces 13 101 11 [1,3,0,5,0,6,8,9,0,7,10,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step67213 : Forces 13 101 10 [1,3,0,5,0,6,8,9,0,7,0,2] [] Required := by
  refine splitGap ?_ step122939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122940⟩, True.intro⟩, step122941⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122942⟩, True.intro⟩, step122943⟩, True.intro⟩
  decide +kernel

theorem step67214 : Forces 13 101 10 [1,3,0,5,0,6,8,0,9,7,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step122944 : Forces 13 101 11 [1,3,0,5,0,6,8,0,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step122945 : Forces 13 101 11 [1,3,10,5,0,6,8,0,0,7,9,2] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step122946 : Forces 13 101 11 [1,3,0,5,10,6,8,0,0,7,9,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step122947 : Forces 13 101 11 [1,3,0,5,0,6,8,10,0,7,9,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step285798 : Forces 13 101 13 [1,3,0,5,0,6,8,0,10,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step285799 : Forces 13 101 13 [1,3,12,5,0,6,8,0,10,7,9,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step285800 : Forces 13 101 13 [1,3,0,5,12,6,8,0,10,7,9,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step285801 : Forces 13 101 13 [1,3,0,5,0,6,8,12,10,7,9,2] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step196504 : Forces 13 101 12 [1,3,0,5,0,6,8,0,10,7,9,2] [] Required := by
  refine splitGap ?_ step285798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285799⟩, True.intro⟩, step285800⟩, True.intro⟩, True.intro⟩, step285801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122948 : Forces 13 101 11 [1,3,0,5,0,6,8,0,10,7,9,2] [] Required := by
  refine advance 10 12 ?_ step196504
  decide +kernel

theorem step67215 : Forces 13 101 10 [1,3,0,5,0,6,8,0,0,7,9,2] [] Required := by
  refine splitGap ?_ step122944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122945⟩, True.intro⟩, step122946⟩, True.intro⟩, True.intro⟩, step122947⟩, step122948⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31726 : Forces 13 101 9 [1,3,0,5,0,6,8,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step67210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67211⟩, True.intro⟩, step67212⟩, True.intro⟩, True.intro⟩, step67213⟩, step67214⟩, True.intro⟩, step67215⟩, True.intro⟩
  decide +kernel

theorem step67216 : Forces 13 101 10 [1,3,0,5,0,6,0,8,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step67217 : Forces 13 101 10 [1,3,9,5,0,6,0,8,0,7,0,2] [] Required := by
  refine priced 10000 [(357,p 0x3262d464c4a0a9473111ca40c51862883142),(357,p 0x64c5a8a94941320e61a2948),(1429,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step67218 : Forces 13 101 10 [1,3,0,5,9,6,0,8,0,7,0,2] [] Required := by
  refine priced 12 [(1,p 0x3262d464c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step122949 : Forces 13 101 11 [1,3,0,5,0,6,9,8,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step122950 : Forces 13 101 11 [1,3,10,5,0,6,9,8,0,7,0,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step122951 : Forces 13 101 11 [1,3,0,5,10,6,9,8,0,7,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step122952 : Forces 13 101 11 [1,3,0,5,0,6,9,8,10,7,0,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step122953 : Forces 13 101 11 [1,3,0,5,0,6,9,8,0,7,10,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step67219 : Forces 13 101 10 [1,3,0,5,0,6,9,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step122949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122950⟩, True.intro⟩, step122951⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122952⟩, True.intro⟩, step122953⟩, True.intro⟩
  decide +kernel

theorem step122954 : Forces 13 101 11 [1,3,0,5,0,6,0,8,9,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step122955 : Forces 13 101 11 [1,3,10,5,0,6,0,8,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a099273111ca40a51852882942),(1,p 0x19316a18b49320e61e3148),(1,p 0xc98b5111ce61a2948)] ?_
  decide +kernel

theorem step122956 : Forces 13 101 11 [1,3,0,5,10,6,0,8,9,7,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step122957 : Forces 13 101 11 [1,3,0,5,0,6,10,8,9,7,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step122958 : Forces 13 101 11 [1,3,0,5,0,6,0,8,9,7,10,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step67220 : Forces 13 101 10 [1,3,0,5,0,6,0,8,9,7,0,2] [] Required := by
  refine splitGap ?_ step122954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122955⟩, True.intro⟩, step122956⟩, True.intro⟩, step122957⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122958⟩, True.intro⟩
  decide +kernel

theorem step122959 : Forces 13 101 11 [1,3,0,5,0,6,0,8,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step122960 : Forces 13 101 11 [1,3,10,5,0,6,0,8,0,7,9,2] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step122961 : Forces 13 101 11 [1,3,0,5,10,6,0,8,0,7,9,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step122962 : Forces 13 101 11 [1,3,0,5,0,6,10,8,0,7,9,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step122963 : Forces 13 101 11 [1,3,0,5,0,6,0,8,10,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step67221 : Forces 13 101 10 [1,3,0,5,0,6,0,8,0,7,9,2] [] Required := by
  refine splitGap ?_ step122959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122960⟩, True.intro⟩, step122961⟩, True.intro⟩, step122962⟩, True.intro⟩, step122963⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31727 : Forces 13 101 9 [1,3,0,5,0,6,0,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step67216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67217⟩, True.intro⟩, step67218⟩, True.intro⟩, step67219⟩, True.intro⟩, step67220⟩, True.intro⟩, step67221⟩, True.intro⟩
  decide +kernel

theorem step67222 : Forces 13 101 10 [1,3,0,5,0,6,0,0,8,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62239482c518828c2),(1,p 0x64c5a862d24d320e61e314824418820c2),(1,p 0x3262d44d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step67223 : Forces 13 101 10 [1,3,9,5,0,6,0,0,8,7,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d431693299273111ca40a51852882942),(2,p 0x3262d44d11ce61a2948)] ?_
  decide +kernel

theorem step67224 : Forces 13 101 10 [1,3,0,5,9,6,0,0,8,7,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step67225 : Forces 13 101 10 [1,3,0,5,0,6,9,0,8,7,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step122964 : Forces 13 101 11 [1,3,0,5,0,6,0,9,8,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step122965 : Forces 13 101 11 [1,3,10,5,0,6,0,9,8,7,0,2] [] Required := by
  refine collision 2 4 8 10 15 ?_
  decide +kernel

theorem step122966 : Forces 13 101 11 [1,3,0,5,10,6,0,9,8,7,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step122967 : Forces 13 101 11 [1,3,0,5,0,6,10,9,8,7,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d231682239482c518828c2),(666,p 0x3262d431691e314824418820c2)] ?_
  decide +kernel

theorem step122968 : Forces 13 101 11 [1,3,0,5,0,6,0,9,8,7,10,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step67226 : Forces 13 101 10 [1,3,0,5,0,6,0,9,8,7,0,2] [] Required := by
  refine splitGap ?_ step122964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122965⟩, True.intro⟩, step122966⟩, True.intro⟩, step122967⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122968⟩, True.intro⟩
  decide +kernel

theorem step122969 : Forces 13 101 11 [1,3,0,5,0,6,0,0,8,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step122970 : Forces 13 101 11 [1,3,10,5,0,6,0,0,8,7,9,2] [] Required := by
  refine collision 1 4 9 12 18 ?_
  decide +kernel

theorem step122971 : Forces 13 101 11 [1,3,0,5,10,6,0,0,8,7,9,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step122972 : Forces 13 101 11 [1,3,0,5,0,6,10,0,8,7,9,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step122973 : Forces 13 101 11 [1,3,0,5,0,6,0,10,8,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step67227 : Forces 13 101 10 [1,3,0,5,0,6,0,0,8,7,9,2] [] Required := by
  refine splitGap ?_ step122969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122970⟩, True.intro⟩, step122971⟩, True.intro⟩, step122972⟩, step122973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31728 : Forces 13 101 9 [1,3,0,5,0,6,0,0,8,7,0,2] [] Required := by
  refine splitGap ?_ step67222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67223⟩, True.intro⟩, step67224⟩, True.intro⟩, step67225⟩, step67226⟩, True.intro⟩, True.intro⟩, step67227⟩, True.intro⟩
  decide +kernel

theorem step67228 : Forces 13 101 10 [1,3,0,5,0,6,0,0,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step67229 : Forces 13 101 10 [1,3,9,5,0,6,0,0,0,7,8,2] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step67230 : Forces 13 101 10 [1,3,0,5,9,6,0,0,0,7,8,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step67231 : Forces 13 101 10 [1,3,0,5,0,6,9,0,0,7,8,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step196505 : Forces 13 101 12 [1,3,0,5,0,6,0,9,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step196506 : Forces 13 101 12 [1,3,11,5,0,6,0,9,0,7,8,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step196507 : Forces 13 101 12 [1,3,0,5,11,6,0,9,0,7,8,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step196508 : Forces 13 101 12 [1,3,0,5,0,6,11,9,0,7,8,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step285802 : Forces 13 101 13 [1,3,0,5,0,6,0,9,11,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step285803 : Forces 13 101 13 [1,3,12,5,0,6,0,9,11,7,8,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step285804 : Forces 13 101 13 [1,3,0,5,12,6,0,9,11,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step285805 : Forces 13 101 13 [1,3,0,5,0,6,12,9,11,7,8,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step196509 : Forces 13 101 12 [1,3,0,5,0,6,0,9,11,7,8,2] [] Required := by
  refine splitGap ?_ step285802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285803⟩, True.intro⟩, step285804⟩, True.intro⟩, step285805⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122974 : Forces 13 101 11 [1,3,0,5,0,6,0,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step196505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196506⟩, True.intro⟩, step196507⟩, True.intro⟩, step196508⟩, True.intro⟩, step196509⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67232 : Forces 13 101 10 [1,3,0,5,0,6,0,9,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step122974
  decide +kernel

theorem step196510 : Forces 13 101 12 [1,3,0,5,0,6,0,0,9,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step196511 : Forces 13 101 12 [1,3,11,5,0,6,0,0,9,7,8,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step196512 : Forces 13 101 12 [1,3,0,5,11,6,0,0,9,7,8,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step196513 : Forces 13 101 12 [1,3,0,5,0,6,11,0,9,7,8,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step285806 : Forces 13 101 13 [1,3,0,5,0,6,0,11,9,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step285807 : Forces 13 101 13 [1,3,12,5,0,6,0,11,9,7,8,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step285808 : Forces 13 101 13 [1,3,0,5,12,6,0,11,9,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step366794 : Forces 13 101 14 [1,3,0,5,0,6,12,11,9,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step366795 : Forces 13 101 14 [1,3,13,5,0,6,12,11,9,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step366796 : Forces 13 101 14 [1,3,0,5,13,6,12,11,9,7,8,2] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step285809 : Forces 13 101 13 [1,3,0,5,0,6,12,11,9,7,8,2] [] Required := by
  refine splitGap ?_ step366794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step366795⟩, True.intro⟩, step366796⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196514 : Forces 13 101 12 [1,3,0,5,0,6,0,11,9,7,8,2] [] Required := by
  refine splitGap ?_ step285806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285807⟩, True.intro⟩, step285808⟩, True.intro⟩, step285809⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122975 : Forces 13 101 11 [1,3,0,5,0,6,0,0,9,7,8,2] [] Required := by
  refine splitGap ?_ step196510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196511⟩, True.intro⟩, step196512⟩, True.intro⟩, step196513⟩, step196514⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67233 : Forces 13 101 10 [1,3,0,5,0,6,0,0,9,7,8,2] [] Required := by
  refine advance 10 12 ?_ step122975
  decide +kernel

theorem step31729 : Forces 13 101 9 [1,3,0,5,0,6,0,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step67228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67229⟩, True.intro⟩, step67230⟩, True.intro⟩, step67231⟩, step67232⟩, step67233⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14345 : Forces 13 101 8 [1,3,0,5,0,6,0,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step31723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31724⟩, True.intro⟩, step31725⟩, True.intro⟩, step31726⟩, step31727⟩, step31728⟩, True.intro⟩, step31729⟩, True.intro⟩
  decide +kernel

end Pure13L101
