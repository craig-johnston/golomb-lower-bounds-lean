import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7596 : Forces 13 101 7 [1,0,0,4,0,3,0,5,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965931282649cc4472905962882),(1,p 0x1965925282641cc3c62904922082),(1,p 0x1965325282239cc34529038e1882)] ?_
  decide +kernel

theorem step37015 : Forces 13 101 9 [1,6,0,4,0,3,0,5,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step37016 : Forces 13 101 9 [1,6,8,4,0,3,0,5,0,0,0,2] [] Required := by
  refine priced 10000 [(370,p 0x65964c4a0992730f18a40c51862883142),(556,p 0xcb2a94941120e61a3148),(741,p 0xcb2a92941120e61a2948),(740,p 0x32aa64a50447398314a),(186,p 0x32aa64a50)] ?_
  decide +kernel

theorem step37017 : Forces 13 101 9 [1,6,0,4,8,3,0,5,0,0,0,2] [] Required := by
  refine priced 10003 [(270,p 0x65964c4a0a94730939441c83c618830c2),(271,p 0x65964c4a0a94730939441c834618830c2),(270,p 0x65964a4a0992730839441c834618830c2),(2027,p 0x325294)] ?_
  decide +kernel

theorem step37018 : Forces 13 101 9 [1,6,0,4,0,3,8,5,0,0,0,2] [] Required := by
  refine priced 10002 [(833,p 0x6595ca4a04a4e252622394824418820c2),(417,p 0x65954a4a04a4e25261e314824418820c2),(417,p 0x32caa4a5025271e314824418820c2),(1250,p 0x325294)] ?_
  decide +kernel

theorem step37019 : Forces 13 101 9 [1,6,0,4,0,3,0,5,8,0,0,2] [] Required := by
  refine priced 10003 [(50,p 0x659314918a41930e626494834618830c2),(472,p 0x659314918a41528e622414834618830c2),(299,p 0x659314918a41324e61a31482c418820c2),(274,p 0x659294914a41324e61a314824418820c2)] ?_
  decide +kernel

theorem step78091 : Forces 13 101 10 [1,6,0,4,0,3,0,5,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step78092 : Forces 13 101 10 [1,6,9,4,0,3,0,5,0,8,0,2] [] Required := by
  refine priced 10001 [(49,p 0x3262d464c4a0a94731120a40e51862883142),(392,p 0xc98b51529282641cc3462902946),(883,p 0x64c5a8a94941320e61a3148),(392,p 0x64c5a8a9494111ce61a3148),(343,p 0x64c5a899294111ce61a2948),(392,p 0x64c5a8992940f1ce61a2948)] ?_
  decide +kernel

theorem step78093 : Forces 13 101 10 [1,6,0,4,9,3,0,5,0,8,0,2] [] Required := by
  refine priced 9998 [(556,p 0x3262d464c4a0a94730939441c834618830c2),(277,p 0x3262d464c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step78094 : Forces 13 101 10 [1,6,0,4,0,3,9,5,0,8,0,2] [] Required := by
  refine priced 10005 [(455,p 0x3262d464c4a0524e292622414834518828c2),(909,p 0x19316a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step78095 : Forces 13 101 10 [1,6,0,4,0,3,0,5,9,8,0,2] [] Required := by
  refine priced 10002 [(208,p 0x3262d4316918b41528e626414834618830c2),(209,p 0x3262d4316918b41528e622394834618830c2),(833,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step138417 : Forces 13 101 11 [1,6,0,4,0,3,0,5,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step138418 : Forces 13 101 11 [1,6,10,4,0,3,0,5,0,8,9,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step138419 : Forces 13 101 11 [1,6,0,4,10,3,0,5,0,8,9,2] [] Required := by
  refine collision 3 6 9 11 17 ?_
  decide +kernel

theorem step308345 : Forces 13 101 13 [1,6,0,4,0,3,10,5,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step308346 : Forces 13 101 13 [1,6,12,4,0,3,10,5,0,8,9,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step308347 : Forces 13 101 13 [1,6,0,4,12,3,10,5,0,8,9,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step308348 : Forces 13 101 13 [1,6,0,4,0,3,10,5,12,8,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step215536 : Forces 13 101 12 [1,6,0,4,0,3,10,5,0,8,9,2] [] Required := by
  refine splitGap ?_ step308345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308346⟩, True.intro⟩, step308347⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308348⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138420 : Forces 13 101 11 [1,6,0,4,0,3,10,5,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step215536
  decide +kernel

theorem step138421 : Forces 13 101 11 [1,6,0,4,0,3,0,5,10,8,9,2] [] Required := by
  refine priced 10004 [(385,p 0x1528e622414834618830c2),(769,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step78096 : Forces 13 101 10 [1,6,0,4,0,3,0,5,0,8,9,2] [] Required := by
  refine splitGap ?_ step138417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138418⟩, True.intro⟩, step138419⟩, True.intro⟩, step138420⟩, True.intro⟩, step138421⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37020 : Forces 13 101 9 [1,6,0,4,0,3,0,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step78091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78092⟩, True.intro⟩, step78093⟩, True.intro⟩, step78094⟩, True.intro⟩, step78095⟩, True.intro⟩, step78096⟩, True.intro⟩
  decide +kernel

theorem step78097 : Forces 13 101 10 [1,6,0,4,0,3,0,5,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step78098 : Forces 13 101 10 [1,6,9,4,0,3,0,5,0,0,8,2] [] Required := by
  refine priced 10001 [(213,p 0x1964c4a0992730f18a40c51862883142),(425,p 0x65525282241cc3462903146),(1277,p 0x32a92941120e61a2948),(425,p 0x32992941120e61a2948),(1915,p 0x4a52)] ?_
  decide +kernel

theorem step78099 : Forces 13 101 10 [1,6,0,4,9,3,0,5,0,0,8,2] [] Required := by
  refine priced 25 [(1,p 0x1964c4a0a94730939441c83c618830c2),(1,p 0x1964c4a0a92730839441c834618830c2),(1,p 0x2a4a52),(3,p 0x5294)] ?_
  decide +kernel

theorem step215537 : Forces 13 101 12 [1,6,0,4,0,3,9,5,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step215538 : Forces 13 101 12 [1,6,11,4,0,3,9,5,0,0,8,2] [] Required := by
  refine collision 1 3 5 8 17 ?_
  decide +kernel

theorem step215539 : Forces 13 101 12 [1,6,0,4,11,3,9,5,0,0,8,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step215540 : Forces 13 101 12 [1,6,0,4,0,3,9,5,11,0,8,2] [] Required := by
  refine priced 10000 [(263,p 0xc98a48c520628e31462649483c618830c2),(263,p 0xc98a48c520528e29462241482c418820c2),(790,p 0x1929491a314824418820c2)] ?_
  decide +kernel

theorem step380585 : Forces 13 101 14 [1,6,0,4,0,3,9,5,0,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step380586 : Forces 13 101 14 [1,6,13,4,0,3,9,5,0,11,8,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step380587 : Forces 13 101 14 [1,6,0,4,13,3,9,5,0,11,8,2] [] Required := by
  refine collision 3 5 5 8 17 ?_
  decide +kernel

theorem step380588 : Forces 13 101 14 [1,6,0,4,0,3,9,5,13,11,8,2] [] Required := by
  refine priced 10003 [(556,p 0x22414824418820c2),(1111,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step308349 : Forces 13 101 13 [1,6,0,4,0,3,9,5,0,11,8,2] [] Required := by
  refine splitGap ?_ step380585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step380586⟩, True.intro⟩, step380587⟩, True.intro⟩, True.intro⟩, True.intro⟩, step380588⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215541 : Forces 13 101 12 [1,6,0,4,0,3,9,5,0,11,8,2] [] Required := by
  refine advance 5 7 ?_ step308349
  decide +kernel

theorem step138422 : Forces 13 101 11 [1,6,0,4,0,3,9,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step215537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215538⟩, True.intro⟩, step215539⟩, True.intro⟩, True.intro⟩, True.intro⟩, step215540⟩, step215541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78100 : Forces 13 101 10 [1,6,0,4,0,3,9,5,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step138422
  decide +kernel

theorem step215542 : Forces 13 101 12 [1,6,0,4,0,3,0,5,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step215543 : Forces 13 101 12 [1,6,11,4,0,3,0,5,9,0,8,2] [] Required := by
  refine priced 10001 [(345,p 0xc98a48c52099273111ca40c51862883142),(689,p 0x19294914a41324e61a3148),(690,p 0x19294914a41120e61a3148)] ?_
  decide +kernel

theorem step215544 : Forces 13 101 12 [1,6,0,4,11,3,0,5,9,0,8,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step215545 : Forces 13 101 12 [1,6,0,4,0,3,11,5,9,0,8,2] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step215546 : Forces 13 101 12 [1,6,0,4,0,3,0,5,9,11,8,2] [] Required := by
  refine priced 10003 [(385,p 0x1528e622414834618830c2),(384,p 0x1324e61e314834418820c2),(385,p 0x1324e61e314824418820c2)] ?_
  decide +kernel

theorem step138423 : Forces 13 101 11 [1,6,0,4,0,3,0,5,9,0,8,2] [] Required := by
  refine splitGap ?_ step215542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215543⟩, True.intro⟩, step215544⟩, True.intro⟩, step215545⟩, True.intro⟩, True.intro⟩, step215546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78101 : Forces 13 101 10 [1,6,0,4,0,3,0,5,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step138423
  decide +kernel

theorem step215547 : Forces 13 101 12 [1,6,0,4,0,3,0,5,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step215548 : Forces 13 101 12 [1,6,11,4,0,3,0,5,0,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step215549 : Forces 13 101 12 [1,6,0,4,11,3,0,5,0,9,8,2] [] Required := by
  refine priced 9997 [(625,p 0x64c4a0a94730939441c834618830c2),(208,p 0x64a4a0990730839441c834618830c2)] ?_
  decide +kernel

theorem step215550 : Forces 13 101 12 [1,6,0,4,0,3,11,5,0,9,8,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step308350 : Forces 13 101 13 [1,6,0,4,0,3,0,5,11,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step308351 : Forces 13 101 13 [1,6,12,4,0,3,0,5,11,9,8,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step308352 : Forces 13 101 13 [1,6,0,4,12,3,0,5,11,9,8,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step308353 : Forces 13 101 13 [1,6,0,4,0,3,12,5,11,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step215551 : Forces 13 101 12 [1,6,0,4,0,3,0,5,11,9,8,2] [] Required := by
  refine splitGap ?_ step308350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308351⟩, True.intro⟩, step308352⟩, True.intro⟩, step308353⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138424 : Forces 13 101 11 [1,6,0,4,0,3,0,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step215547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215548⟩, True.intro⟩, step215549⟩, True.intro⟩, step215550⟩, True.intro⟩, step215551⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78102 : Forces 13 101 10 [1,6,0,4,0,3,0,5,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step138424
  decide +kernel

theorem step37021 : Forces 13 101 9 [1,6,0,4,0,3,0,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step78097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78098⟩, True.intro⟩, step78099⟩, True.intro⟩, step78100⟩, True.intro⟩, step78101⟩, step78102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16583 : Forces 13 101 8 [1,6,0,4,0,3,0,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step37015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37016⟩, True.intro⟩, step37017⟩, True.intro⟩, step37018⟩, True.intro⟩, step37019⟩, step37020⟩, step37021⟩, True.intro⟩
  decide +kernel

theorem step7597 : Forces 13 101 7 [1,6,0,4,0,3,0,5,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step16583
  decide +kernel

theorem step7598 : Forces 13 101 7 [1,0,6,4,0,3,0,5,0,0,0,2] [] Required := by
  refine priced 10001 [(110,p 0xcb2c98941930e626414820a31a3082),(206,p 0xcb2c98941324e61e314818a3122082),(137,p 0xcb2c98941320e61e314818a3122082),(206,p 0xcb2c94941320e61e314818a3122082),(165,p 0xcb2a94941320e61e314818a3122082),(138,p 0xcb2a94941320e61a314818a3122082),(206,p 0xcb2a94941320e61a314814a3122082),(425,p 0x6594c94a0890730d14a4122082)] ?_
  decide +kernel

theorem step7599 : Forces 13 101 7 [1,0,0,4,6,3,0,5,0,0,0,2] [] Required := by
  refine priced 5000 [(17,p 0xcb2c98941930e614728a39089e3882),(394,p 0xcb2c98941524e610728839069a3082),(257,p 0x3262941ce70a1082)] ?_
  decide +kernel

theorem step7600 : Forces 13 101 7 [1,0,0,4,0,3,6,5,0,0,0,2] [] Required := by
  refine priced 9999 [(200,p 0xcb2c98940c49c624c4c92908a24082),(400,p 0xcb2c98940a49c524c4482906922082),(533,p 0x6594c94a04a4e3452904922082),(800,p 0x19294a0a1082)] ?_
  decide +kernel

theorem step7601 : Forces 13 101 7 [1,0,0,4,0,3,0,5,6,0,0,2] [] Required := by
  refine priced 10002 [(286,p 0xcb2629231482a51cc4c829069a3082),(571,p 0xcb2629231482649cc3c72906922082),(286,p 0xcb25a9229482649cc3462904922082),(857,p 0x316b0a1082)] ?_
  decide +kernel

theorem step16584 : Forces 13 101 8 [1,0,0,4,0,3,0,5,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc4472905962882),(1,p 0xc98b51925282641cc3c62904922082),(1,p 0xc98b51325282239cc34529038e1882)] ?_
  decide +kernel

theorem step78103 : Forces 13 101 10 [1,7,0,4,0,3,0,5,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step78104 : Forces 13 101 10 [1,7,9,4,0,3,0,5,0,6,0,2] [] Required := by
  refine priced 10001 [(49,p 0x3262d464c4a0a94731120a40e51862883142),(392,p 0xc98b51529282641cc3462902946),(883,p 0x64c5a8a94941320e61a3148),(392,p 0x64c5a8a9494111ce61a3148),(343,p 0x64c5a899294111ce61a2948),(392,p 0x64c5a8992940f1ce61a2948)] ?_
  decide +kernel

theorem step78105 : Forces 13 101 10 [1,7,0,4,9,3,0,5,0,6,0,2] [] Required := by
  refine priced 9998 [(556,p 0x3262d464c4a0a94730939441c834618830c2),(277,p 0x3262d464c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step78106 : Forces 13 101 10 [1,7,0,4,0,3,9,5,0,6,0,2] [] Required := by
  refine priced 10005 [(455,p 0x3262d464c4a0524e292622414834518828c2),(909,p 0x19316a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step78107 : Forces 13 101 10 [1,7,0,4,0,3,0,5,9,6,0,2] [] Required := by
  refine priced 10002 [(208,p 0x3262d4316918b41528e626414834618830c2),(209,p 0x3262d4316918b41528e622394834618830c2),(833,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step138425 : Forces 13 101 11 [1,7,0,4,0,3,0,5,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step138426 : Forces 13 101 11 [1,7,10,4,0,3,0,5,0,6,9,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step138427 : Forces 13 101 11 [1,7,0,4,10,3,0,5,0,6,9,2] [] Required := by
  refine collision 3 6 9 12 17 ?_
  decide +kernel

theorem step138428 : Forces 13 101 11 [1,7,0,4,0,3,10,5,0,6,9,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step138429 : Forces 13 101 11 [1,7,0,4,0,3,0,5,10,6,9,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step78108 : Forces 13 101 10 [1,7,0,4,0,3,0,5,0,6,9,2] [] Required := by
  refine splitGap ?_ step138425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138426⟩, True.intro⟩, step138427⟩, True.intro⟩, step138428⟩, True.intro⟩, step138429⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37022 : Forces 13 101 9 [1,7,0,4,0,3,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step78103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78104⟩, True.intro⟩, step78105⟩, True.intro⟩, step78106⟩, True.intro⟩, step78107⟩, True.intro⟩, step78108⟩, True.intro⟩
  decide +kernel

theorem step16585 : Forces 13 101 8 [1,7,0,4,0,3,0,5,0,6,0,2] [] Required := by
  refine advance 0 2 ?_ step37022
  decide +kernel

theorem step16586 : Forces 13 101 8 [1,0,7,4,0,3,0,5,0,6,0,2] [] Required := by
  refine priced 10002 [(476,p 0x64c5a8c98941528e622394818a3122082),(147,p 0x64c5a8c96941120e61a314818a3122082),(128,p 0x64c5a8a94941120e61a314814a3122082),(787,p 0x64c5a8a92941120e61a314814a3122082),(129,p 0xc98b51525282241cc18a5122082)] ?_
  decide +kernel

theorem step16587 : Forces 13 101 8 [1,0,0,4,7,3,0,5,0,6,0,2] [] Required := by
  refine priced 10000 [(833,p 0x64c5a8c98941524e610728839069a3082),(834,p 0x3262d41ce70a1082)] ?_
  decide +kernel

theorem step16588 : Forces 13 101 8 [1,0,0,4,0,3,7,5,0,6,0,2] [] Required := by
  refine priced 10002 [(450,p 0x64c5a8c98940c49c5a4c44829079a3082),(181,p 0x64c5a8c98940a49c524c4482906922082),(360,p 0x19316a2a4a503462904922082),(541,p 0x64c5a838a1082)] ?_
  decide +kernel

theorem step16589 : Forces 13 101 8 [1,0,0,4,0,3,0,5,7,6,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d231682649cc4472905962882),(666,p 0x3262d431692641cc3c62904922082)] ?_
  decide +kernel

theorem step37023 : Forces 13 101 9 [1,0,0,4,0,3,0,5,0,6,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step37024 : Forces 13 101 9 [1,8,0,4,0,3,0,5,0,6,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step37025 : Forces 13 101 9 [1,0,8,4,0,3,0,5,0,6,7,2] [] Required := by
  refine priced 9999 [(238,p 0xc98941930e626414820a31a3082),(1072,p 0xb94941120e61a314814a3122082),(148,p 0x5494a0890730d18a4122082),(149,p 0x12949120e60a1082)] ?_
  decide +kernel

theorem step37026 : Forces 13 101 9 [1,0,0,4,8,3,0,5,0,6,7,2] [] Required := by
  refine collision 3 6 9 12 15 ?_
  decide +kernel

theorem step37027 : Forces 13 101 9 [1,0,0,4,0,3,8,5,0,6,7,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step37028 : Forces 13 101 9 [1,0,0,4,0,3,0,5,8,6,7,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step16590 : Forces 13 101 8 [1,0,0,4,0,3,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step37023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step37024⟩, step37025⟩, True.intro⟩, step37026⟩, True.intro⟩, step37027⟩, True.intro⟩, step37028⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7602 : Forces 13 101 7 [1,0,0,4,0,3,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step16584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16585⟩, step16586⟩, True.intro⟩, step16587⟩, True.intro⟩, step16588⟩, True.intro⟩, step16589⟩, True.intro⟩, step16590⟩, True.intro⟩
  decide +kernel

theorem step16591 : Forces 13 101 8 [1,0,0,4,0,3,0,5,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step16592 : Forces 13 101 8 [1,7,0,4,0,3,0,5,0,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step16593 : Forces 13 101 8 [1,0,7,4,0,3,0,5,0,0,6,2] [] Required := by
  refine priced 9999 [(91,p 0x32c98941930e626414820a31a3082),(91,p 0x32c98941528e62241481ca31a3082),(545,p 0x32c96941324e61e314818a3122082),(818,p 0x195494a0890730d18a4122082)] ?_
  decide +kernel

theorem step16594 : Forces 13 101 8 [1,0,0,4,7,3,0,5,0,0,6,2] [] Required := by
  refine priced 9999 [(112,p 0x32c98941924e61272883906962882),(113,p 0x32c98941920e61072883906962882),(674,p 0x32c98941320e61072883906962882),(112,p 0x1964c4a099073083945962882),(225,p 0x52941ce70a1082)] ?_
  decide +kernel

theorem step16595 : Forces 13 101 8 [1,0,0,4,0,3,7,5,0,0,6,2] [] Required := by
  refine priced 10003 [(435,p 0x32c98940c49c624c4c829089a3082),(652,p 0x195494a04a4e3462904922082),(870,p 0x294a0a1082)] ?_
  decide +kernel

theorem step16596 : Forces 13 101 8 [1,0,0,4,0,3,0,5,7,0,6,2] [] Required := by
  refine priced 10001 [(223,p 0x32629231482e51cc4c929079a3082),(179,p 0x32629231482a49cc4c829069a3082),(669,p 0x3262922d482649cc3462905922082),(45,p 0x1929492649cc3462904922082),(848,p 0xa1082)] ?_
  decide +kernel

theorem step78109 : Forces 13 101 10 [1,0,0,4,0,3,0,5,0,7,6,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step215552 : Forces 13 101 12 [1,9,0,4,0,3,0,5,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step215553 : Forces 13 101 12 [1,9,11,4,0,3,0,5,0,7,6,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step215554 : Forces 13 101 12 [1,9,0,4,11,3,0,5,0,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step308354 : Forces 13 101 13 [1,9,0,4,0,3,11,5,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step308355 : Forces 13 101 13 [1,9,12,4,0,3,11,5,0,7,6,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step308356 : Forces 13 101 13 [1,9,0,4,12,3,11,5,0,7,6,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step308357 : Forces 13 101 13 [1,9,0,4,0,3,11,5,12,7,6,2] [] Required := by
  refine collision 5 8 8 10 19 ?_
  decide +kernel

theorem step215555 : Forces 13 101 12 [1,9,0,4,0,3,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step308354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step308355⟩, True.intro⟩, step308356⟩, True.intro⟩, True.intro⟩, True.intro⟩, step308357⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step215556 : Forces 13 101 12 [1,9,0,4,0,3,0,5,11,7,6,2] [] Required := by
  refine priced 10003 [(385,p 0x1528e622414834618830c2),(384,p 0x1324e61e314834418820c2),(385,p 0x1324e61e314824418820c2)] ?_
  decide +kernel

theorem step138430 : Forces 13 101 11 [1,9,0,4,0,3,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step215552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step215553⟩, True.intro⟩, step215554⟩, True.intro⟩, step215555⟩, True.intro⟩, step215556⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step78110 : Forces 13 101 10 [1,9,0,4,0,3,0,5,0,7,6,2] [] Required := by
  refine advance 0 2 ?_ step138430
  decide +kernel

theorem step78111 : Forces 13 101 10 [1,0,9,4,0,3,0,5,0,7,6,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step78112 : Forces 13 101 10 [1,0,0,4,9,3,0,5,0,7,6,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step78113 : Forces 13 101 10 [1,0,0,4,0,3,9,5,0,7,6,2] [] Required := by
  refine priced 9998 [(833,p 0xc98940a49c524c4482906922082),(556,p 0x34529048a1082),(1111,p 0x48a1082)] ?_
  decide +kernel

theorem step78114 : Forces 13 101 10 [1,0,0,4,0,3,0,5,9,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step37029 : Forces 13 101 9 [1,0,0,4,0,3,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step78109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step78110⟩, step78111⟩, True.intro⟩, step78112⟩, True.intro⟩, step78113⟩, True.intro⟩, step78114⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16597 : Forces 13 101 8 [1,0,0,4,0,3,0,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step37029
  decide +kernel

theorem step7603 : Forces 13 101 7 [1,0,0,4,0,3,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step16591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step16592⟩, step16593⟩, True.intro⟩, step16594⟩, True.intro⟩, step16595⟩, True.intro⟩, step16596⟩, step16597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2994 : Forces 13 101 6 [1,0,0,4,0,3,0,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step7596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7597⟩, step7598⟩, True.intro⟩, step7599⟩, True.intro⟩, step7600⟩, True.intro⟩, step7601⟩, step7602⟩, step7603⟩, True.intro⟩
  decide +kernel

theorem step7604 : Forces 13 101 7 [1,0,0,4,0,3,0,0,5,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1964c524ca649cc4472905962882),(1,p 0x1964c5249a641cc3c62904922082),(1,p 0x64c5289a239cc34529038e1882)] ?_
  decide +kernel

theorem step37030 : Forces 13 101 9 [1,6,0,4,0,3,0,0,5,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e62239482c518828c2),(1,p 0xcb262924d320e61e314824418820c2),(1,p 0x3262944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step37031 : Forces 13 101 9 [1,6,8,4,0,3,0,0,5,0,0,2] [] Required := by
  refine priced 2 [(1,p 0x32a94a4933c7398314a)] ?_
  decide +kernel

theorem step37032 : Forces 13 101 9 [1,6,0,4,8,3,0,0,5,0,0,2] [] Required := by
  refine priced 9999 [(417,p 0x659314932a94730939441c834618830c2),(416,p 0x659314932992730839439c834618830c2),(834,p 0x64a52839ce),(833,p 0x325294)] ?_
  decide +kernel

theorem step37033 : Forces 13 101 9 [1,6,0,4,0,3,8,0,5,0,0,2] [] Required := by
  refine priced 13 [(1,p 0x65931492a4a0e25061e39482c418820c2),(1,p 0x6593149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step37034 : Forces 13 101 9 [1,6,0,4,0,3,0,8,5,0,0,2] [] Required := by
  refine priced 9996 [(354,p 0x659314918a41728e626414834618830c2),(118,p 0x659314918a41524e622394834618830c2),(79,p 0x659314918a41324e61e31482c418820c2),(473,p 0x659314914a41324e61a31482c418820c2),(78,p 0x659314914a41324e61a314824418820c2)] ?_
  decide +kernel

theorem step37035 : Forces 13 101 9 [1,6,0,4,0,3,0,0,5,8,0,2] [] Required := by
  refine priced 16 [(1,p 0x64c5a862d265524e61e394834518828c2),(1,p 0x64c5a862d255320e61e394824418820c2)] ?_
  decide +kernel

theorem step78115 : Forces 13 101 10 [1,6,0,4,0,3,0,0,5,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step78116 : Forces 13 101 10 [1,6,9,4,0,3,0,0,5,0,8,2] [] Required := by
  refine priced 4 [(1,p 0x3252924d120e61a3148)] ?_
  decide +kernel

theorem step78117 : Forces 13 101 10 [1,6,0,4,9,3,0,0,5,0,8,2] [] Required := by
  refine priced 25 [(1,p 0x19314932a94730939449c83c618830c2),(1,p 0x19314932992730739439c834618830c2),(1,p 0x54a52489e39cc),(3,p 0x5294)] ?_
  decide +kernel

theorem step78118 : Forces 13 101 10 [1,6,0,4,0,3,9,0,5,0,8,2] [] Required := by
  refine priced 20 [(1,p 0x1931492a4a0e25061e394834418820c2),(1,p 0x1931492a4a0e25061e394824418820c2),(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step78119 : Forces 13 101 10 [1,6,0,4,0,3,0,9,5,0,8,2] [] Required := by
  refine priced 10002 [(171,p 0x19314918a41528e626414834618830c2),(85,p 0x19314918a41524e622394834618830c2),(342,p 0x19314918a41324e61e394834418820c2),(599,p 0x19314914a41324e61e31482c418820c2)] ?_
  decide +kernel

theorem step78120 : Forces 13 101 10 [1,6,0,4,0,3,0,0,5,9,8,2] [] Required := by
  refine priced 10002 [(625,p 0x65324e61e394834418820c2),(625,p 0x55320e61e394824418820c2),(313,p 0x4cf1ce61a314824318818c2)] ?_
  decide +kernel

theorem step37036 : Forces 13 101 9 [1,6,0,4,0,3,0,0,5,0,8,2] [] Required := by
  refine splitGap ?_ step78115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step78116⟩, True.intro⟩, step78117⟩, True.intro⟩, step78118⟩, step78119⟩, True.intro⟩, step78120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16598 : Forces 13 101 8 [1,6,0,4,0,3,0,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step37030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37031⟩, True.intro⟩, step37032⟩, True.intro⟩, step37033⟩, step37034⟩, True.intro⟩, step37035⟩, step37036⟩, True.intro⟩
  decide +kernel

theorem step7605 : Forces 13 101 7 [1,6,0,4,0,3,0,0,5,0,0,2] [] Required := by
  refine advance 0 2 ?_ step16598
  decide +kernel

theorem step7606 : Forces 13 101 7 [1,0,6,4,0,3,0,0,5,0,0,2] [] Required := by
  refine priced 10002 [(96,p 0xcb2629255324e61e394818a3162882),(1173,p 0xcb2629255324e61e314818a3122082),(116,p 0x659314926990730f18a4122082),(38,p 0x1954a5249a239cc14a5122082),(173,p 0x65529492639ce14a5122082),(39,p 0x316b2639ce14a5122082)] ?_
  decide +kernel

theorem step7607 : Forces 13 101 7 [1,0,0,4,6,3,0,0,5,0,0,2] [] Required := by
  refine priced 10005 [(139,p 0xcb2629265528e612728939079e3882),(417,p 0xcb2629265524e612728939069a3082),(364,p 0xcb2629254f1ce60e72873906922082),(764,p 0x32a94a4911ce70a1082),(226,p 0x32529421080a1082)] ?_
  decide +kernel

theorem step7608 : Forces 13 101 7 [1,0,0,4,0,3,6,0,5,0,0,2] [] Required := by
  refine priced 9998 [(164,p 0xcb2629254941c4a0c44729079a3082),(984,p 0xcb2629254941c4a0c3c72904922082),(163,p 0xcb262924c941c4a0c3c72904922082),(164,p 0xcb262924c941c420c3c62904922082)] ?_
  decide +kernel

theorem step7609 : Forces 13 101 7 [1,0,0,4,0,3,0,6,5,0,0,2] [] Required := by
  refine priced 10002 [(286,p 0xcb2629231482a51cc4c829069a3082),(571,p 0xcb2629231482649cc3c72906922082),(286,p 0xcb25a9229482649cc3462904922082),(857,p 0x316b0a1082)] ?_
  decide +kernel

theorem step7610 : Forces 13 101 7 [1,0,0,4,0,3,0,0,5,6,0,2] [] Required := by
  refine priced 10003 [(147,p 0xc98b50c5a4ca649cc3c729069a3082),(453,p 0xc98b50c5a4ca649cc3c72905922082),(133,p 0xc98b50c5a4aa641cc3c72905922082),(534,p 0xc98b50c5a4aa641cc3c72904922082),(133,p 0xc98b50c5a4a9e39cc3c62904922082),(67,p 0xc98b50c5a4a9e39cc34629048a1082)] ?_
  decide +kernel

theorem step7611 : Forces 13 101 7 [1,0,0,4,0,3,0,0,5,0,6,2] [] Required := by
  refine priced 8 [(1,p 0x64c524ba649cc3c72906922082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step2995 : Forces 13 101 6 [1,0,0,4,0,3,0,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step7604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7605⟩, step7606⟩, True.intro⟩, step7607⟩, True.intro⟩, step7608⟩, step7609⟩, True.intro⟩, step7610⟩, step7611⟩, True.intro⟩
  decide +kernel

end Pure13L101
