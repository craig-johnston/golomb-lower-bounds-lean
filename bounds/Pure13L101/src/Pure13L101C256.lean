import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4775 : Forces 13 101 7 [1,0,0,2,0,5,0,0,0,0,4,3] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc4472905962882),(1,p 0xcb29a641cc3c62904922082),(1,p 0xca69a239cc34529038e1882)] ?_
  decide +kernel

theorem step4776 : Forces 13 101 7 [1,6,0,2,0,5,0,0,0,0,4,3] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step4777 : Forces 13 101 7 [1,0,6,2,0,5,0,0,0,0,4,3] [] Required := by
  refine priced 10002 [(1111,p 0x65955320e61e314818a3122082),(556,p 0x6554d120e61a294814a3122082),(1111,p 0x2239ce)] ?_
  decide +kernel

theorem step4778 : Forces 13 101 7 [1,0,0,2,6,5,0,0,0,0,4,3] [] Required := by
  refine priced 10001 [(203,p 0x65965324e610728839079a3082),(564,p 0x65965324e61072873905962882),(204,p 0x6595d320e61072873905962882),(158,p 0x65744f1ce60e728739048a1082),(67,p 0x65344f1ce60e728739048a1082),(158,p 0x194d11ce70a1082)] ?_
  decide +kernel

theorem step25489 : Forces 13 101 9 [1,0,0,2,0,5,6,0,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c4472905962882),(1,p 0x6594c941c420c3c62904922082),(1,p 0x329a6420e34529038e1882)] ?_
  decide +kernel

theorem step108415 : Forces 13 101 11 [1,8,0,2,0,5,6,0,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step108416 : Forces 13 101 11 [1,8,10,2,0,5,6,0,0,0,4,3] [] Required := by
  refine priced 10002 [(312,p 0x6594c941c4a0c3c72903146),(626,p 0x32ca64a0e21061e3148),(312,p 0x32ba64a0e21061e3148),(938,p 0x194d321071a2948),(625,p 0x264210)] ?_
  decide +kernel

theorem step108417 : Forces 13 101 11 [1,8,0,2,10,5,6,0,0,0,4,3] [] Required := by
  refine priced 10002 [(417,p 0x196572507128308414420834518828c2),(833,p 0x6594c941c420c2c418820c2),(1250,p 0xaa64210),(417,p 0xa5284210)] ?_
  decide +kernel

theorem step263094 : Forces 13 101 13 [1,8,0,2,0,5,6,10,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step263095 : Forces 13 101 13 [1,8,12,2,0,5,6,10,0,0,4,3] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step263096 : Forces 13 101 13 [1,8,0,2,12,5,6,10,0,0,4,3] [] Required := by
  refine priced 10000 [(263,p 0x659312814938a4984a4a34618830c2),(395,p 0x32c98940949c4a4c34618830c2),(263,p 0x32c98940949c4a4c34418820c2)] ?_
  decide +kernel

theorem step263097 : Forces 13 101 13 [1,8,0,2,0,5,6,10,12,0,4,3] [] Required := by
  refine priced 6 [(1,p 0x1931491e394824418820c2)] ?_
  decide +kernel

theorem step263098 : Forces 13 101 13 [1,8,0,2,0,5,6,10,0,12,4,3] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step175006 : Forces 13 101 12 [1,8,0,2,0,5,6,10,0,0,4,3] [] Required := by
  refine splitGap ?_ step263094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263095⟩, True.intro⟩, step263096⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263097⟩, step263098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108418 : Forces 13 101 11 [1,8,0,2,0,5,6,10,0,0,4,3] [] Required := by
  refine advance 5 7 ?_ step175006
  decide +kernel

theorem step108419 : Forces 13 101 11 [1,8,0,2,0,5,6,0,10,0,4,3] [] Required := by
  refine priced 10003 [(1429,p 0x193149264a0e25061e39482c418820c2),(1428,p 0xa5284210)] ?_
  decide +kernel

theorem step108420 : Forces 13 101 11 [1,8,0,2,0,5,6,0,0,10,4,3] [] Required := by
  refine priced 10002 [(1667,p 0xca64a0e21061e394824418820c2),(1666,p 0x4210)] ?_
  decide +kernel

theorem step56388 : Forces 13 101 10 [1,8,0,2,0,5,6,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step108415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108416⟩, True.intro⟩, step108417⟩, True.intro⟩, True.intro⟩, step108418⟩, step108419⟩, step108420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25490 : Forces 13 101 9 [1,8,0,2,0,5,6,0,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step56388
  decide +kernel

theorem step25491 : Forces 13 101 9 [1,0,8,2,0,5,6,0,0,0,4,3] [] Required := by
  refine priced 40 [(1,p 0x32caa4a0e25062239481ca3122082),(3,p 0x32caa4a0e25061e314818a3122082),(1,p 0x32ca64a0e21061e314814a3122082),(1,p 0x65344841c420c18a5122082),(1,p 0x65344841c420c14a50e1882)] ?_
  decide +kernel

theorem step25492 : Forces 13 101 9 [1,0,0,2,8,5,6,0,0,0,4,3] [] Required := by
  refine priced 9999 [(86,p 0x32cb2620e31061882894108a24082),(29,p 0x32cb2620e31061282894108a24082),(86,p 0x19659310718830941479e3882),(891,p 0xcb299283884184922082),(431,p 0x6534c841c38e1882)] ?_
  decide +kernel

theorem step56389 : Forces 13 101 10 [1,0,0,2,0,5,6,8,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step263099 : Forces 13 101 13 [1,9,0,2,0,5,6,8,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step263100 : Forces 13 101 13 [1,9,12,2,0,5,6,8,0,0,4,3] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step263101 : Forces 13 101 13 [1,9,0,2,12,5,6,8,0,0,4,3] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step263102 : Forces 13 101 13 [1,9,0,2,0,5,6,8,12,0,4,3] [] Required := by
  refine priced 6 [(1,p 0x1931491e394824418820c2)] ?_
  decide +kernel

theorem step263103 : Forces 13 101 13 [1,9,0,2,0,5,6,8,0,12,4,3] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step175007 : Forces 13 101 12 [1,9,0,2,0,5,6,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step263099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263100⟩, True.intro⟩, step263101⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263102⟩, step263103⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108421 : Forces 13 101 11 [1,9,0,2,0,5,6,8,0,0,4,3] [] Required := by
  refine advance 5 7 ?_ step175007
  decide +kernel

theorem step56390 : Forces 13 101 10 [1,9,0,2,0,5,6,8,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step108421
  decide +kernel

theorem step56391 : Forces 13 101 10 [1,0,9,2,0,5,6,8,0,0,4,3] [] Required := by
  refine collision 2 4 5 7 11 ?_
  decide +kernel

theorem step56392 : Forces 13 101 10 [1,0,0,2,9,5,6,8,0,0,4,3] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step56393 : Forces 13 101 10 [1,0,0,2,0,5,6,8,9,0,4,3] [] Required := by
  refine priced 10001 [(471,p 0xc98a48c5205a8e4482906962882),(117,p 0x64c5245a903c72905962082),(118,p 0x3262923c72905922082),(235,p 0x3262923c62904922082),(353,p 0x325a923462904922082),(1177,p 0x1084)] ?_
  decide +kernel

theorem step56394 : Forces 13 101 10 [1,0,0,2,0,5,6,8,0,9,4,3] [] Required := by
  refine priced 9998 [(612,p 0xc98940c49c624c44829079a3082),(204,p 0x4a5234629048a1082),(817,p 0x48a1082)] ?_
  decide +kernel

theorem step25493 : Forces 13 101 9 [1,0,0,2,0,5,6,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step56389 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step56390⟩, step56391⟩, True.intro⟩, step56392⟩, True.intro⟩, True.intro⟩, True.intro⟩, step56393⟩, step56394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25494 : Forces 13 101 9 [1,0,0,2,0,5,6,0,8,0,4,3] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step25495 : Forces 13 101 9 [1,0,0,2,0,5,6,0,0,8,4,3] [] Required := by
  refine priced 10003 [(66,p 0x1964c41c5a0c4482907962882),(1250,p 0x1954941c420c3c72905922082),(197,p 0x1344841c420c2c529048a1082),(66,p 0x1344841c48a1082),(724,p 0x21080a1082)] ?_
  decide +kernel

theorem step11558 : Forces 13 101 8 [1,0,0,2,0,5,6,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step25489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step25490⟩, step25491⟩, True.intro⟩, step25492⟩, True.intro⟩, True.intro⟩, step25493⟩, step25494⟩, step25495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4779 : Forces 13 101 7 [1,0,0,2,0,5,6,0,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step11558
  decide +kernel

theorem step25496 : Forces 13 101 9 [1,0,0,2,0,5,0,6,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step108422 : Forces 13 101 11 [1,8,0,2,0,5,0,6,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step108423 : Forces 13 101 11 [1,8,10,2,0,5,0,6,0,0,4,3] [] Required := by
  refine priced 10004 [(313,p 0x6592d282641cc3462902946),(937,p 0x65525282641cc3462902946),(938,p 0x32a92941120e61a3148)] ?_
  decide +kernel

theorem step108424 : Forces 13 101 11 [1,8,0,2,10,5,0,6,0,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x1964c4a0990730839441c834518828c2),(1,p 0x5494a439ce)] ?_
  decide +kernel

theorem step175008 : Forces 13 101 12 [1,8,0,2,0,5,10,6,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step175009 : Forces 13 101 12 [1,8,11,2,0,5,10,6,0,0,4,3] [] Required := by
  refine collision 1 4 5 8 21 ?_
  decide +kernel

theorem step175010 : Forces 13 101 12 [1,8,0,2,11,5,10,6,0,0,4,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step263104 : Forces 13 101 13 [1,8,0,2,0,5,10,6,11,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step263105 : Forces 13 101 13 [1,8,12,2,0,5,10,6,11,0,4,3] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step263106 : Forces 13 101 13 [1,8,0,2,12,5,10,6,11,0,4,3] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step263107 : Forces 13 101 13 [1,8,0,2,0,5,10,6,11,12,4,3] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step175011 : Forces 13 101 12 [1,8,0,2,0,5,10,6,11,0,4,3] [] Required := by
  refine splitGap ?_ step263104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263105⟩, True.intro⟩, step263106⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175012 : Forces 13 101 12 [1,8,0,2,0,5,10,6,0,11,4,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step108425 : Forces 13 101 11 [1,8,0,2,0,5,10,6,0,0,4,3] [] Required := by
  refine splitGap ?_ step175008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175009⟩, True.intro⟩, step175010⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175011⟩, step175012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175013 : Forces 13 101 12 [1,8,0,2,0,5,0,6,10,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step175014 : Forces 13 101 12 [1,8,11,2,0,5,0,6,10,0,4,3] [] Required := by
  refine priced 10004 [(323,p 0xc98a48c520992731120a40c51862883142),(322,p 0x32629229482649cc3462902946),(968,p 0xc96a49320e61a3148)] ?_
  decide +kernel

theorem step175015 : Forces 13 101 12 [1,8,0,2,11,5,0,6,10,0,4,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step175016 : Forces 13 101 12 [1,8,0,2,0,5,11,6,10,0,4,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step175017 : Forces 13 101 12 [1,8,0,2,0,5,0,6,10,11,4,3] [] Required := by
  refine priced 25 [(1,p 0x1528e622414834618830c2),(1,p 0x1324e61e39482c418820c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step108426 : Forces 13 101 11 [1,8,0,2,0,5,0,6,10,0,4,3] [] Required := by
  refine splitGap ?_ step175013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175014⟩, True.intro⟩, step175015⟩, True.intro⟩, step175016⟩, True.intro⟩, True.intro⟩, step175017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175018 : Forces 13 101 12 [1,8,0,2,0,5,0,6,0,10,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step175019 : Forces 13 101 12 [1,8,11,2,0,5,0,6,0,10,4,3] [] Required := by
  refine priced 11 [(1,p 0x192d282241cc3462902946),(2,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step175020 : Forces 13 101 12 [1,8,0,2,11,5,0,6,0,10,4,3] [] Required := by
  refine priced 10000 [(455,p 0x64c4a0a92730839441c834618830c2),(454,p 0x64c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step175021 : Forces 13 101 12 [1,8,0,2,0,5,11,6,0,10,4,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step175022 : Forces 13 101 12 [1,8,0,2,0,5,0,6,11,10,4,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step108427 : Forces 13 101 11 [1,8,0,2,0,5,0,6,0,10,4,3] [] Required := by
  refine splitGap ?_ step175018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175019⟩, True.intro⟩, step175020⟩, True.intro⟩, step175021⟩, True.intro⟩, step175022⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56395 : Forces 13 101 10 [1,8,0,2,0,5,0,6,0,0,4,3] [] Required := by
  refine splitGap ?_ step108422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108423⟩, True.intro⟩, step108424⟩, True.intro⟩, step108425⟩, True.intro⟩, step108426⟩, step108427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25497 : Forces 13 101 9 [1,8,0,2,0,5,0,6,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step56395
  decide +kernel

theorem step25498 : Forces 13 101 9 [1,0,8,2,0,5,0,6,0,0,4,3] [] Required := by
  refine priced 10002 [(833,p 0x32c94941324e61e314818a3122082),(834,p 0x32b92941120e61a314814a3122082)] ?_
  decide +kernel

theorem step25499 : Forces 13 101 9 [1,0,0,2,8,5,0,6,0,0,4,3] [] Required := by
  refine priced 61 [(1,p 0x32c98941524e610728839069a3082),(3,p 0x32c98941524e61072883906962882),(1,p 0x32c98941324e61072883906962882),(1,p 0x32c96941120e61072873905962882)] ?_
  decide +kernel

theorem step56396 : Forces 13 101 10 [1,0,0,2,0,5,8,6,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step175023 : Forces 13 101 12 [1,9,0,2,0,5,8,6,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step175024 : Forces 13 101 12 [1,9,11,2,0,5,8,6,0,0,4,3] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step175025 : Forces 13 101 12 [1,9,0,2,11,5,8,6,0,0,4,3] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step175026 : Forces 13 101 12 [1,9,0,2,0,5,8,6,11,0,4,3] [] Required := by
  refine priced 7 [(1,p 0x32629229481e39482c418820c2)] ?_
  decide +kernel

theorem step263108 : Forces 13 101 13 [1,9,0,2,0,5,8,6,0,11,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step263109 : Forces 13 101 13 [1,9,12,2,0,5,8,6,0,11,4,3] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step263110 : Forces 13 101 13 [1,9,0,2,12,5,8,6,0,11,4,3] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step263111 : Forces 13 101 13 [1,9,0,2,0,5,8,6,12,11,4,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step175027 : Forces 13 101 12 [1,9,0,2,0,5,8,6,0,11,4,3] [] Required := by
  refine splitGap ?_ step263108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263109⟩, True.intro⟩, step263110⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263111⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108428 : Forces 13 101 11 [1,9,0,2,0,5,8,6,0,0,4,3] [] Required := by
  refine splitGap ?_ step175023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175024⟩, True.intro⟩, step175025⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175026⟩, step175027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56397 : Forces 13 101 10 [1,9,0,2,0,5,8,6,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step108428
  decide +kernel

theorem step56398 : Forces 13 101 10 [1,0,9,2,0,5,8,6,0,0,4,3] [] Required := by
  refine priced 10000 [(133,p 0x1964c4a0624e312626494820a31a3082),(267,p 0x1964c4a0624e312622414820a31a3082),(333,p 0x655252812938d18a4122082),(334,p 0x32a92940d18a4122082),(333,p 0x32a92940b14a4122082)] ?_
  decide +kernel

theorem step56399 : Forces 13 101 10 [1,0,0,2,9,5,8,6,0,0,4,3] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step56400 : Forces 13 101 10 [1,0,0,2,0,5,8,6,9,0,4,3] [] Required := by
  refine priced 10001 [(471,p 0xc98a48c5205a8e4482906962882),(117,p 0x64c5245a903c72905962082),(118,p 0x3262923c72905922082),(235,p 0x3262923c62904922082),(353,p 0x325a923462904922082),(1177,p 0x1084)] ?_
  decide +kernel

theorem step56401 : Forces 13 101 10 [1,0,0,2,0,5,8,6,0,9,4,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step25500 : Forces 13 101 9 [1,0,0,2,0,5,8,6,0,0,4,3] [] Required := by
  refine splitGap ?_ step56396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step56397⟩, step56398⟩, True.intro⟩, step56399⟩, True.intro⟩, True.intro⟩, True.intro⟩, step56400⟩, step56401⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25501 : Forces 13 101 9 [1,0,0,2,0,5,0,6,8,0,4,3] [] Required := by
  refine priced 8 [(1,p 0x3262922d482649cc3c72906922082)] ?_
  decide +kernel

theorem step56402 : Forces 13 101 10 [1,0,0,2,0,5,0,6,0,8,4,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step175028 : Forces 13 101 12 [1,9,0,2,0,5,0,6,0,8,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step175029 : Forces 13 101 12 [1,9,11,2,0,5,0,6,0,8,4,3] [] Required := by
  refine priced 11 [(1,p 0x192d282241cc3462902946),(2,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step175030 : Forces 13 101 12 [1,9,0,2,11,5,0,6,0,8,4,3] [] Required := by
  refine priced 10000 [(455,p 0x64c4a0a92730839441c834618830c2),(454,p 0x64c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step353493 : Forces 13 101 14 [1,9,0,2,0,5,11,6,0,8,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step353494 : Forces 13 101 14 [1,9,13,2,0,5,11,6,0,8,4,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step353495 : Forces 13 101 14 [1,9,0,2,13,5,11,6,0,8,4,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step353496 : Forces 13 101 14 [1,9,0,2,0,5,11,6,13,8,4,3] [] Required := by
  refine priced 10002 [(556,p 0x22394824418820c2),(555,p 0x1e394824418820c2),(556,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step263112 : Forces 13 101 13 [1,9,0,2,0,5,11,6,0,8,4,3] [] Required := by
  refine splitGap ?_ step353493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353494⟩, True.intro⟩, step353495⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353496⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175031 : Forces 13 101 12 [1,9,0,2,0,5,11,6,0,8,4,3] [] Required := by
  refine advance 9 11 ?_ step263112
  decide +kernel

theorem step175032 : Forces 13 101 12 [1,9,0,2,0,5,0,6,11,8,4,3] [] Required := by
  refine priced 9999 [(769,p 0x1320e61e31482c418820c2),(769,p 0x1320e61e314824418820c2),(770,p 0x1ce7162948)] ?_
  decide +kernel

theorem step108429 : Forces 13 101 11 [1,9,0,2,0,5,0,6,0,8,4,3] [] Required := by
  refine splitGap ?_ step175028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175029⟩, True.intro⟩, step175030⟩, True.intro⟩, step175031⟩, True.intro⟩, step175032⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56403 : Forces 13 101 10 [1,9,0,2,0,5,0,6,0,8,4,3] [] Required := by
  refine advance 0 2 ?_ step108429
  decide +kernel

theorem step56404 : Forces 13 101 10 [1,0,9,2,0,5,0,6,0,8,4,3] [] Required := by
  refine priced 10003 [(333,p 0xc98941524e61e394818a3122082),(334,p 0xc98941324e61e314818a3122082),(1000,p 0xa92941120e61a314814a3122082)] ?_
  decide +kernel

theorem step56405 : Forces 13 101 10 [1,0,0,2,9,5,0,6,0,8,4,3] [] Required := by
  refine priced 10001 [(141,p 0xc98941524e610728839079a3082),(422,p 0xc98941524e61072883906962882),(141,p 0xc98941324e61072883906962882),(141,p 0xc98941324e61072873905962882),(141,p 0xc96941120e61072873905962882)] ?_
  decide +kernel

theorem step56406 : Forces 13 101 10 [1,0,0,2,0,5,9,6,0,8,4,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step56407 : Forces 13 101 10 [1,0,0,2,0,5,0,6,9,8,4,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step25502 : Forces 13 101 9 [1,0,0,2,0,5,0,6,0,8,4,3] [] Required := by
  refine splitGap ?_ step56402 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step56403⟩, step56404⟩, True.intro⟩, step56405⟩, True.intro⟩, step56406⟩, True.intro⟩, step56407⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11559 : Forces 13 101 8 [1,0,0,2,0,5,0,6,0,0,4,3] [] Required := by
  refine splitGap ?_ step25496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step25497⟩, step25498⟩, True.intro⟩, step25499⟩, True.intro⟩, step25500⟩, True.intro⟩, step25501⟩, step25502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4780 : Forces 13 101 7 [1,0,0,2,0,5,0,6,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step11559
  decide +kernel

theorem step4781 : Forces 13 101 7 [1,0,0,2,0,5,0,0,6,0,4,3] [] Required := by
  refine priced 8 [(1,p 0x64c524ba649cc3c72906922082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step25503 : Forces 13 101 9 [1,0,0,2,0,5,0,0,0,6,4,3] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc4472905962882),(1,p 0x329a641cc3c62904922082),(1,p 0x269a239cc34529038e1882)] ?_
  decide +kernel

theorem step25504 : Forces 13 101 9 [1,8,0,2,0,5,0,0,0,6,4,3] [] Required := by
  refine priced 10002 [(1667,p 0x1955120e61e394824418820c2),(1666,p 0x4210)] ?_
  decide +kernel

theorem step25505 : Forces 13 101 9 [1,0,8,2,0,5,0,0,0,6,4,3] [] Required := by
  refine collision 2 4 9 11 10 ?_
  decide +kernel

theorem step25506 : Forces 13 101 9 [1,0,0,2,8,5,0,0,0,6,4,3] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step25507 : Forces 13 101 9 [1,0,0,2,0,5,8,0,0,6,4,3] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step56408 : Forces 13 101 10 [1,0,0,2,0,5,0,8,0,6,4,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step56409 : Forces 13 101 10 [1,9,0,2,0,5,0,8,0,6,4,3] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step56410 : Forces 13 101 10 [1,0,9,2,0,5,0,8,0,6,4,3] [] Required := by
  refine priced 10003 [(333,p 0xc98941524e61e394818a3122082),(334,p 0xc98941324e61e314818a3122082),(1000,p 0xa92941120e61a314814a3122082)] ?_
  decide +kernel

theorem step56411 : Forces 13 101 10 [1,0,0,2,9,5,0,8,0,6,4,3] [] Required := by
  refine priced 10001 [(141,p 0xc98941524e610728839079a3082),(422,p 0xc98941524e61072883906962882),(141,p 0xc98941324e61072883906962882),(141,p 0xc98941324e61072873905962882),(141,p 0xc96941120e61072873905962882)] ?_
  decide +kernel

theorem step56412 : Forces 13 101 10 [1,0,0,2,0,5,9,8,0,6,4,3] [] Required := by
  refine priced 9998 [(833,p 0xc98940a49c4a4c4482906922082),(834,p 0x4a522c529048a1082),(1666,p 0x38a1082)] ?_
  decide +kernel

theorem step56413 : Forces 13 101 10 [1,0,0,2,0,5,0,8,9,6,4,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step25508 : Forces 13 101 9 [1,0,0,2,0,5,0,8,0,6,4,3] [] Required := by
  refine splitGap ?_ step56408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step56409⟩, step56410⟩, True.intro⟩, step56411⟩, True.intro⟩, step56412⟩, True.intro⟩, step56413⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25509 : Forces 13 101 9 [1,0,0,2,0,5,0,0,8,6,4,3] [] Required := by
  refine priced 7 [(1,p 0xba641cc3c72905922082)] ?_
  decide +kernel

theorem step11560 : Forces 13 101 8 [1,0,0,2,0,5,0,0,0,6,4,3] [] Required := by
  refine splitGap ?_ step25503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step25504⟩, step25505⟩, True.intro⟩, step25506⟩, True.intro⟩, step25507⟩, step25508⟩, step25509⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4782 : Forces 13 101 7 [1,0,0,2,0,5,0,0,0,6,4,3] [] Required := by
  refine advance 10 12 ?_ step11560
  decide +kernel

theorem step1716 : Forces 13 101 6 [1,0,0,2,0,5,0,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step4775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4776⟩, step4777⟩, True.intro⟩, step4778⟩, True.intro⟩, step4779⟩, step4780⟩, step4781⟩, step4782⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
