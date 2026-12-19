import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8220 : Forces 13 101 7 [1,0,0,5,0,4,0,3,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965931282649cc4472905962882),(1,p 0x1965925282641cc3c62904922082),(1,p 0x1965325282239cc34529038e1882)] ?_
  decide +kernel

theorem step39454 : Forces 13 101 9 [1,6,0,5,0,4,0,3,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step39455 : Forces 13 101 9 [1,6,8,5,0,4,0,3,0,0,0,2] [] Required := by
  refine priced 5 [(1,p 0x1965529282641cc3462902946)] ?_
  decide +kernel

theorem step39456 : Forces 13 101 9 [1,6,0,5,8,4,0,3,0,0,0,2] [] Required := by
  refine priced 9997 [(294,p 0x65964c4a0a92730939441c834618830c2),(294,p 0x65964c4a0a92730839441c834618830c2),(294,p 0x65964c4a0a92730839441c834518828c2),(1177,p 0x2e5294)] ?_
  decide +kernel

theorem step39457 : Forces 13 101 9 [1,6,0,5,0,4,8,3,0,0,0,2] [] Required := by
  refine priced 10005 [(455,p 0x65964c4a0524e292622414834518828c2),(909,p 0x32caa525025271e314824418820c2),(454,p 0x325294)] ?_
  decide +kernel

theorem step39458 : Forces 13 101 9 [1,6,0,5,0,4,0,3,8,0,0,2] [] Required := by
  refine priced 9997 [(420,p 0x659314918a41528e626414834618830c2),(504,p 0x659314918a41324e61e31482c418820c2),(168,p 0x659294914a41324e61a314824418820c2),(421,p 0xc5ac18c6)] ?_
  decide +kernel

theorem step82272 : Forces 13 101 10 [1,6,0,5,0,4,0,3,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step82273 : Forces 13 101 10 [1,6,9,5,0,4,0,3,0,8,0,2] [] Required := by
  refine priced 10001 [(476,p 0xc98b51529282641cc3462902946),(1429,p 0xc98b51529282241cc3462902946),(476,p 0x19316a2a5250448398294a)] ?_
  decide +kernel

theorem step82274 : Forces 13 101 10 [1,6,0,5,9,4,0,3,0,8,0,2] [] Required := by
  refine priced 10000 [(455,p 0x3262d464c4a0a92730839441c834618830c2),(454,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step82275 : Forces 13 101 10 [1,6,0,5,0,4,9,3,0,8,0,2] [] Required := by
  refine priced 10001 [(625,p 0x3262d464c4a0524e292622414834518828c2),(417,p 0x19316a2a525025271a314824418820c2),(208,p 0xc98b51325281a314824418820c2)] ?_
  decide +kernel

theorem step82276 : Forces 13 101 10 [1,6,0,5,0,4,0,3,9,8,0,2] [] Required := by
  refine priced 84 [(1,p 0x3262d4316918b41930e62a494834518828c2),(5,p 0x3262d4316918b41524e622314834518828c2),(4,p 0x3262d4316918b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step143084 : Forces 13 101 11 [1,6,0,5,0,4,0,3,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step143085 : Forces 13 101 11 [1,6,10,5,0,4,0,3,0,8,9,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step143086 : Forces 13 101 11 [1,6,0,5,10,4,0,3,0,8,9,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step143087 : Forces 13 101 11 [1,6,0,5,0,4,10,3,0,8,9,2] [] Required := by
  refine collision 5 8 9 11 17 ?_
  decide +kernel

theorem step143088 : Forces 13 101 11 [1,6,0,5,0,4,0,3,10,8,9,2] [] Required := by
  refine priced 10002 [(471,p 0x1724e622414834518828c2),(117,p 0x1320e61e39482c518820c2),(118,p 0x1320e61e39482c418820c2),(118,p 0x1320e61e314824418820c2),(117,p 0x1120e61e314824418820c2),(353,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step82277 : Forces 13 101 10 [1,6,0,5,0,4,0,3,0,8,9,2] [] Required := by
  refine splitGap ?_ step143084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143085⟩, True.intro⟩, step143086⟩, True.intro⟩, step143087⟩, True.intro⟩, step143088⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39459 : Forces 13 101 9 [1,6,0,5,0,4,0,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step82272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82273⟩, True.intro⟩, step82274⟩, True.intro⟩, step82275⟩, True.intro⟩, step82276⟩, True.intro⟩, step82277⟩, True.intro⟩
  decide +kernel

theorem step82278 : Forces 13 101 10 [1,6,0,5,0,4,0,3,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step82279 : Forces 13 101 10 [1,6,9,5,0,4,0,3,0,0,8,2] [] Required := by
  refine priced 10 [(1,p 0x65729282641cc3462902946),(1,p 0x65525282641cc3462902946)] ?_
  decide +kernel

theorem step82280 : Forces 13 101 10 [1,6,0,5,9,4,0,3,0,0,8,2] [] Required := by
  refine priced 10004 [(122,p 0x1964c4a0c94730939449c834618830c2),(610,p 0x1964c4a0a92730839441c834618830c2),(122,p 0x1964c4a0a92730839441c834518828c2),(1097,p 0x5294)] ?_
  decide +kernel

theorem step221061 : Forces 13 101 12 [1,6,0,5,0,4,9,3,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step221062 : Forces 13 101 12 [1,6,11,5,0,4,9,3,0,0,8,2] [] Required := by
  refine collision 2 4 5 8 16 ?_
  decide +kernel

theorem step221063 : Forces 13 101 12 [1,6,0,5,11,4,9,3,0,0,8,2] [] Required := by
  refine collision 3 5 5 8 16 ?_
  decide +kernel

theorem step221064 : Forces 13 101 12 [1,6,0,5,0,4,9,3,11,0,8,2] [] Required := by
  refine priced 10006 [(273,p 0xc98a48c520628e294626494834618830c2),(182,p 0xc98a48c520628e294626414834518828c2),(818,p 0x32529229481a314824418820c2)] ?_
  decide +kernel

theorem step422458 : Forces 13 101 15 [1,6,0,5,0,4,9,3,0,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step422459 : Forces 13 101 15 [1,6,14,5,0,4,9,3,0,11,8,2] [] Required := by
  refine collision 0 3 9 12 21 ?_
  decide +kernel

theorem step422460 : Forces 13 101 15 [1,6,0,5,14,4,9,3,0,11,8,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step422461 : Forces 13 101 15 [1,6,0,5,0,4,9,3,14,11,8,2] [] Required := by
  refine priced 8 [(1,p 0x2239482c418820c2)] ?_
  decide +kernel

theorem step384814 : Forces 13 101 14 [1,6,0,5,0,4,9,3,0,11,8,2] [] Required := by
  refine splitGap ?_ step422458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step422459⟩, True.intro⟩, step422460⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422461⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step314349 : Forces 13 101 13 [1,6,0,5,0,4,9,3,0,11,8,2] [] Required := by
  refine advance 5 7 ?_ step384814
  decide +kernel

theorem step221065 : Forces 13 101 12 [1,6,0,5,0,4,9,3,0,11,8,2] [] Required := by
  refine advance 6 8 ?_ step314349
  decide +kernel

theorem step143089 : Forces 13 101 11 [1,6,0,5,0,4,9,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step221061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221062⟩, True.intro⟩, step221063⟩, True.intro⟩, True.intro⟩, True.intro⟩, step221064⟩, step221065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82281 : Forces 13 101 10 [1,6,0,5,0,4,9,3,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step143089
  decide +kernel

theorem step221066 : Forces 13 101 12 [1,6,0,5,0,4,0,3,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step221067 : Forces 13 101 12 [1,6,11,5,0,4,0,3,9,0,8,2] [] Required := by
  refine priced 25 [(1,p 0xc98a48c520a9273111ca40c51862883142),(3,p 0x19294914a41320e61a3148)] ?_
  decide +kernel

theorem step221068 : Forces 13 101 12 [1,6,0,5,11,4,0,3,9,0,8,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520a92730939441c834618830c2),(454,p 0xc98a48c520992730839441c834518828c2)] ?_
  decide +kernel

theorem step221069 : Forces 13 101 12 [1,6,0,5,0,4,11,3,9,0,8,2] [] Required := by
  refine priced 10006 [(273,p 0xc98a48c520628e294626494834618830c2),(182,p 0xc98a48c520628e294626414834518828c2),(818,p 0x32529229481a314824418820c2)] ?_
  decide +kernel

theorem step221070 : Forces 13 101 12 [1,6,0,5,0,4,0,3,9,11,8,2] [] Required := by
  refine priced 17 [(1,p 0x1528e622414834518828c2),(1,p 0x1320e61a31482c418820c2)] ?_
  decide +kernel

theorem step143090 : Forces 13 101 11 [1,6,0,5,0,4,0,3,9,0,8,2] [] Required := by
  refine splitGap ?_ step221066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221067⟩, True.intro⟩, step221068⟩, True.intro⟩, step221069⟩, True.intro⟩, True.intro⟩, step221070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82282 : Forces 13 101 10 [1,6,0,5,0,4,0,3,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step143090
  decide +kernel

theorem step221071 : Forces 13 101 12 [1,6,0,5,0,4,0,3,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step221072 : Forces 13 101 12 [1,6,11,5,0,4,0,3,0,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step221073 : Forces 13 101 12 [1,6,0,5,11,4,0,3,0,9,8,2] [] Required := by
  refine priced 10000 [(455,p 0x64c4a0a92730939441c834618830c2),(454,p 0x64c4a0992730839441c834518828c2)] ?_
  decide +kernel

theorem step314350 : Forces 13 101 13 [1,6,0,5,0,4,11,3,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step314351 : Forces 13 101 13 [1,6,12,5,0,4,11,3,0,9,8,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step314352 : Forces 13 101 13 [1,6,0,5,12,4,11,3,0,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step314353 : Forces 13 101 13 [1,6,0,5,0,4,11,3,12,9,8,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step221074 : Forces 13 101 12 [1,6,0,5,0,4,11,3,0,9,8,2] [] Required := by
  refine splitGap ?_ step314350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step314351⟩, True.intro⟩, step314352⟩, True.intro⟩, True.intro⟩, True.intro⟩, step314353⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step221075 : Forces 13 101 12 [1,6,0,5,0,4,0,3,11,9,8,2] [] Required := by
  refine priced 17 [(1,p 0x1528e622414834518828c2),(1,p 0x1320e61a31482c418820c2)] ?_
  decide +kernel

theorem step143091 : Forces 13 101 11 [1,6,0,5,0,4,0,3,0,9,8,2] [] Required := by
  refine splitGap ?_ step221071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221072⟩, True.intro⟩, step221073⟩, True.intro⟩, step221074⟩, True.intro⟩, step221075⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82283 : Forces 13 101 10 [1,6,0,5,0,4,0,3,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step143091
  decide +kernel

theorem step39460 : Forces 13 101 9 [1,6,0,5,0,4,0,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step82278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82279⟩, True.intro⟩, step82280⟩, True.intro⟩, step82281⟩, True.intro⟩, step82282⟩, step82283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17744 : Forces 13 101 8 [1,6,0,5,0,4,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step39454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39455⟩, True.intro⟩, step39456⟩, True.intro⟩, step39457⟩, True.intro⟩, step39458⟩, step39459⟩, step39460⟩, True.intro⟩
  decide +kernel

theorem step8221 : Forces 13 101 7 [1,6,0,5,0,4,0,3,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step17744
  decide +kernel

theorem step8222 : Forces 13 101 7 [1,0,6,5,0,4,0,3,0,0,0,2] [] Required := by
  refine priced 10001 [(110,p 0xcb2c98941930e626414820a31a3082),(206,p 0xcb2c98941324e61e314818a3122082),(137,p 0xcb2c98941320e61e314818a3122082),(206,p 0xcb2c94941320e61e314818a3122082),(165,p 0xcb2a94941320e61e314818a3122082),(138,p 0xcb2a94941320e61a314818a3122082),(206,p 0xcb2a94941320e61a314814a3122082),(425,p 0x6594c94a0890730d14a4122082)] ?_
  decide +kernel

theorem step8223 : Forces 13 101 7 [1,0,0,5,6,4,0,3,0,0,0,2] [] Required := by
  refine priced 5000 [(17,p 0xcb2c98941930e614728a39089e3882),(394,p 0xcb2c98941524e610728839069a3082),(257,p 0x3262941ce70a1082)] ?_
  decide +kernel

theorem step8224 : Forces 13 101 7 [1,0,0,5,0,4,6,3,0,0,0,2] [] Required := by
  refine priced 9999 [(200,p 0xcb2c98940c49c624c4c92908a24082),(400,p 0xcb2c98940a49c524c4482906922082),(533,p 0x6594c94a04a4e3452904922082),(800,p 0x19294a0a1082)] ?_
  decide +kernel

theorem step8225 : Forces 13 101 7 [1,0,0,5,0,4,0,3,6,0,0,2] [] Required := by
  refine priced 10002 [(286,p 0xcb2629231482a51cc4c829069a3082),(571,p 0xcb2629231482649cc3c72906922082),(286,p 0xcb25a9229482649cc3462904922082),(857,p 0x316b0a1082)] ?_
  decide +kernel

theorem step17745 : Forces 13 101 8 [1,0,0,5,0,4,0,3,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc4472905962882),(1,p 0xc98b51925282641cc3c62904922082),(1,p 0xc98b51325282239cc34529038e1882)] ?_
  decide +kernel

theorem step82284 : Forces 13 101 10 [1,7,0,5,0,4,0,3,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step82285 : Forces 13 101 10 [1,7,9,5,0,4,0,3,0,6,0,2] [] Required := by
  refine priced 10001 [(476,p 0xc98b51529282641cc3462902946),(1429,p 0xc98b51529282241cc3462902946),(476,p 0x19316a2a5250448398294a)] ?_
  decide +kernel

theorem step82286 : Forces 13 101 10 [1,7,0,5,9,4,0,3,0,6,0,2] [] Required := by
  refine priced 10000 [(455,p 0x3262d464c4a0a92730839441c834618830c2),(454,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step82287 : Forces 13 101 10 [1,7,0,5,0,4,9,3,0,6,0,2] [] Required := by
  refine priced 10001 [(625,p 0x3262d464c4a0524e292622414834518828c2),(417,p 0x19316a2a525025271a314824418820c2),(208,p 0xc98b51325281a314824418820c2)] ?_
  decide +kernel

theorem step82288 : Forces 13 101 10 [1,7,0,5,0,4,0,3,9,6,0,2] [] Required := by
  refine priced 84 [(1,p 0x3262d4316918b41930e62a494834518828c2),(5,p 0x3262d4316918b41524e622314834518828c2),(4,p 0x3262d4316918b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step143092 : Forces 13 101 11 [1,7,0,5,0,4,0,3,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step143093 : Forces 13 101 11 [1,7,10,5,0,4,0,3,0,6,9,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step143094 : Forces 13 101 11 [1,7,0,5,10,4,0,3,0,6,9,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step143095 : Forces 13 101 11 [1,7,0,5,0,4,10,3,0,6,9,2] [] Required := by
  refine collision 5 8 9 12 17 ?_
  decide +kernel

theorem step143096 : Forces 13 101 11 [1,7,0,5,0,4,0,3,10,6,9,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step82289 : Forces 13 101 10 [1,7,0,5,0,4,0,3,0,6,9,2] [] Required := by
  refine splitGap ?_ step143092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step143093⟩, True.intro⟩, step143094⟩, True.intro⟩, step143095⟩, True.intro⟩, step143096⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39461 : Forces 13 101 9 [1,7,0,5,0,4,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step82284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step82285⟩, True.intro⟩, step82286⟩, True.intro⟩, step82287⟩, True.intro⟩, step82288⟩, True.intro⟩, step82289⟩, True.intro⟩
  decide +kernel

theorem step17746 : Forces 13 101 8 [1,7,0,5,0,4,0,3,0,6,0,2] [] Required := by
  refine advance 0 2 ?_ step39461
  decide +kernel

theorem step17747 : Forces 13 101 8 [1,0,7,5,0,4,0,3,0,6,0,2] [] Required := by
  refine priced 10002 [(204,p 0x64c5a8c98941930e622414820a31a3082),(102,p 0x64c5a8c98941524e622314818a3122082),(510,p 0x64c5a8b94941120e61e314814a3122082),(204,p 0x3262d45ca4a0890730d18a4122082),(511,p 0x3262d454a4a0890730d18a4122082)] ?_
  decide +kernel

theorem step17748 : Forces 13 101 8 [1,0,0,5,7,4,0,3,0,6,0,2] [] Required := by
  refine priced 10000 [(833,p 0x64c5a8c98941524e610728839069a3082),(834,p 0x3262d41ce70a1082)] ?_
  decide +kernel

theorem step17749 : Forces 13 101 8 [1,0,0,5,0,4,7,3,0,6,0,2] [] Required := by
  refine priced 10002 [(450,p 0x64c5a8c98940c49c5a4c44829079a3082),(181,p 0x64c5a8c98940a49c524c4482906922082),(360,p 0x19316a2a4a503462904922082),(541,p 0x64c5a838a1082)] ?_
  decide +kernel

theorem step17750 : Forces 13 101 8 [1,0,0,5,0,4,0,3,7,6,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d231682649cc4472905962882),(666,p 0x3262d431692641cc3c62904922082)] ?_
  decide +kernel

theorem step39462 : Forces 13 101 9 [1,0,0,5,0,4,0,3,0,6,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step39463 : Forces 13 101 9 [1,8,0,5,0,4,0,3,0,6,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step39464 : Forces 13 101 9 [1,0,8,5,0,4,0,3,0,6,7,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step39465 : Forces 13 101 9 [1,0,0,5,8,4,0,3,0,6,7,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step39466 : Forces 13 101 9 [1,0,0,5,0,4,8,3,0,6,7,2] [] Required := by
  refine collision 5 8 9 12 15 ?_
  decide +kernel

theorem step39467 : Forces 13 101 9 [1,0,0,5,0,4,0,3,8,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step17751 : Forces 13 101 8 [1,0,0,5,0,4,0,3,0,6,7,2] [] Required := by
  refine splitGap ?_ step39462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step39463⟩, step39464⟩, True.intro⟩, step39465⟩, True.intro⟩, step39466⟩, True.intro⟩, step39467⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8226 : Forces 13 101 7 [1,0,0,5,0,4,0,3,0,6,0,2] [] Required := by
  refine splitGap ?_ step17745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17746⟩, step17747⟩, True.intro⟩, step17748⟩, True.intro⟩, step17749⟩, True.intro⟩, step17750⟩, True.intro⟩, step17751⟩, True.intro⟩
  decide +kernel

theorem step17752 : Forces 13 101 8 [1,0,0,5,0,4,0,3,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step17753 : Forces 13 101 8 [1,7,0,5,0,4,0,3,0,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step17754 : Forces 13 101 8 [1,0,7,5,0,4,0,3,0,0,6,2] [] Required := by
  refine priced 10003 [(556,p 0x32c98941324e622394818a3122082),(555,p 0x32a94941320e61a314814a3122082),(556,p 0x195494a0890730d18a4122082)] ?_
  decide +kernel

theorem step17755 : Forces 13 101 8 [1,0,0,5,7,4,0,3,0,0,6,2] [] Required := by
  refine priced 9999 [(112,p 0x32c98941924e61272883906962882),(113,p 0x32c98941920e61072883906962882),(674,p 0x32c98941320e61072883906962882),(112,p 0x1964c4a099073083945962882),(225,p 0x52941ce70a1082)] ?_
  decide +kernel

theorem step17756 : Forces 13 101 8 [1,0,0,5,0,4,7,3,0,0,6,2] [] Required := by
  refine priced 10007 [(455,p 0x32c98940c49c624c4c829089a3082),(757,p 0x32992940629448e1882),(152,p 0x32992940629438a1082),(454,p 0xa92948529438a1082),(606,p 0xa1082)] ?_
  decide +kernel

theorem step17757 : Forces 13 101 8 [1,0,0,5,0,4,0,3,7,0,6,2] [] Required := by
  refine priced 10001 [(223,p 0x32629231482e51cc4c929079a3082),(179,p 0x32629231482a49cc4c829069a3082),(669,p 0x3262922d482649cc3462905922082),(45,p 0x1929492649cc3462904922082),(848,p 0xa1082)] ?_
  decide +kernel

theorem step82290 : Forces 13 101 10 [1,0,0,5,0,4,0,3,0,7,6,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step221076 : Forces 13 101 12 [1,9,0,5,0,4,0,3,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step221077 : Forces 13 101 12 [1,9,11,5,0,4,0,3,0,7,6,2] [] Required := by
  refine priced 16 [(1,p 0xc96941120e61a3148),(3,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step221078 : Forces 13 101 12 [1,9,0,5,11,4,0,3,0,7,6,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step221079 : Forces 13 101 12 [1,9,0,5,0,4,11,3,0,7,6,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step221080 : Forces 13 101 12 [1,9,0,5,0,4,0,3,11,7,6,2] [] Required := by
  refine priced 17 [(1,p 0x1528e622414834518828c2),(1,p 0x1320e61a31482c418820c2)] ?_
  decide +kernel

theorem step143097 : Forces 13 101 11 [1,9,0,5,0,4,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step221076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step221077⟩, True.intro⟩, step221078⟩, True.intro⟩, step221079⟩, True.intro⟩, step221080⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82291 : Forces 13 101 10 [1,9,0,5,0,4,0,3,0,7,6,2] [] Required := by
  refine advance 0 2 ?_ step143097
  decide +kernel

theorem step143098 : Forces 13 101 11 [1,0,9,5,0,4,0,3,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e622394814a3162882),(1,p 0x6494a0990730f18a4122082),(1,p 0x4c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step143099 : Forces 13 101 11 [1,10,9,5,0,4,0,3,0,7,6,2] [] Required := by
  refine priced 4 [(1,p 0xa94941120e61a3148)] ?_
  decide +kernel

theorem step143100 : Forces 13 101 11 [1,0,9,5,10,4,0,3,0,7,6,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step143101 : Forces 13 101 11 [1,0,9,5,0,4,10,3,0,7,6,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step143102 : Forces 13 101 11 [1,0,9,5,0,4,0,3,10,7,6,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step82292 : Forces 13 101 10 [1,0,9,5,0,4,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step143098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step143099⟩, True.intro⟩, True.intro⟩, step143100⟩, True.intro⟩, step143101⟩, True.intro⟩, step143102⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step82293 : Forces 13 101 10 [1,0,0,5,9,4,0,3,0,7,6,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step82294 : Forces 13 101 10 [1,0,0,5,0,4,9,3,0,7,6,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step82295 : Forces 13 101 10 [1,0,0,5,0,4,0,3,9,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step39468 : Forces 13 101 9 [1,0,0,5,0,4,0,3,0,7,6,2] [] Required := by
  refine splitGap ?_ step82290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step82291⟩, step82292⟩, True.intro⟩, step82293⟩, True.intro⟩, step82294⟩, True.intro⟩, step82295⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17758 : Forces 13 101 8 [1,0,0,5,0,4,0,3,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step39468
  decide +kernel

theorem step8227 : Forces 13 101 7 [1,0,0,5,0,4,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step17752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17753⟩, step17754⟩, True.intro⟩, step17755⟩, True.intro⟩, step17756⟩, True.intro⟩, step17757⟩, step17758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3156 : Forces 13 101 6 [1,0,0,5,0,4,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step8220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8221⟩, step8222⟩, True.intro⟩, step8223⟩, True.intro⟩, step8224⟩, True.intro⟩, step8225⟩, step8226⟩, step8227⟩, True.intro⟩
  decide +kernel

end Pure13L101
