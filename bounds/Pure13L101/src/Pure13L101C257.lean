import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4783 : Forces 13 101 7 [1,0,0,2,0,0,5,0,0,0,4,3] [6] Required := by
  refine priced 18 [(1,p 0xcb2c9283934472905962882),(1,p 0xcb299283913c62904922082),(1,p 0xca6990838f34529038e1882)] ?_
  decide +kernel

theorem step4784 : Forces 13 101 7 [1,6,0,2,0,0,5,0,0,0,4,3] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step4785 : Forces 13 101 7 [1,0,6,2,0,0,5,0,0,0,4,3] [] Required := by
  refine priced 6 [(1,p 0x6594c941c89e314814a3122082)] ?_
  decide +kernel

theorem step4786 : Forces 13 101 7 [1,0,0,2,6,0,5,0,0,0,4,3] [] Required := by
  refine priced 9998 [(238,p 0x65964c41ca92628931079e3882),(476,p 0x6595ca41c89062873105962882),(238,p 0x65954a41c88e62873105962882),(715,p 0x294a0a1082)] ?_
  decide +kernel

theorem step25510 : Forces 13 101 9 [1,0,0,2,0,6,5,0,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c4472905962882),(1,p 0x6594c941c420c3c62904922082),(1,p 0x329a6420e34529038e1882)] ?_
  decide +kernel

theorem step108430 : Forces 13 101 11 [1,8,0,2,0,6,5,0,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step108431 : Forces 13 101 11 [1,8,10,2,0,6,5,0,0,0,4,3] [] Required := by
  refine priced 10002 [(312,p 0x6594c941c4a0c3c72903146),(626,p 0x32ca64a0e21061e3148),(312,p 0x32ba64a0e21061e3148),(938,p 0x194d321071a2948),(625,p 0x264210)] ?_
  decide +kernel

theorem step108432 : Forces 13 101 11 [1,8,0,2,10,6,5,0,0,0,4,3] [] Required := by
  refine priced 10002 [(417,p 0x196572507128308414420834518828c2),(833,p 0x6594c941c420c2c418820c2),(1250,p 0xaa64210),(417,p 0xa5284210)] ?_
  decide +kernel

theorem step263113 : Forces 13 101 13 [1,8,0,2,0,6,5,10,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step263114 : Forces 13 101 13 [1,8,12,2,0,6,5,10,0,0,4,3] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step263115 : Forces 13 101 13 [1,8,0,2,12,6,5,10,0,0,4,3] [] Required := by
  refine priced 9999 [(86,p 0xcb26250312718930c4944a4844818840c2),(29,p 0xcb2625031271893094944a4844818840c2),(86,p 0x659312818938c4984a4a3c718838c2),(891,p 0x196494a04a4e24418820c2),(431,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step263116 : Forces 13 101 13 [1,8,0,2,0,6,5,10,12,0,4,3] [] Required := by
  refine priced 6 [(1,p 0x1931491e394824418820c2)] ?_
  decide +kernel

theorem step353497 : Forces 13 101 14 [1,8,0,2,0,6,5,10,0,12,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step353498 : Forces 13 101 14 [1,8,13,2,0,6,5,10,0,12,4,3] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step353499 : Forces 13 101 14 [1,8,0,2,13,6,5,10,0,12,4,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step353500 : Forces 13 101 14 [1,8,0,2,0,6,5,10,13,12,4,3] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step263117 : Forces 13 101 13 [1,8,0,2,0,6,5,10,0,12,4,3] [] Required := by
  refine splitGap ?_ step353497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353498⟩, True.intro⟩, step353499⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353500⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175033 : Forces 13 101 12 [1,8,0,2,0,6,5,10,0,0,4,3] [] Required := by
  refine splitGap ?_ step263113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263114⟩, True.intro⟩, step263115⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263116⟩, step263117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108433 : Forces 13 101 11 [1,8,0,2,0,6,5,10,0,0,4,3] [] Required := by
  refine advance 5 7 ?_ step175033
  decide +kernel

theorem step108434 : Forces 13 101 11 [1,8,0,2,0,6,5,0,10,0,4,3] [] Required := by
  refine priced 10003 [(1429,p 0x193149264a0e25061e39482c418820c2),(1428,p 0xa5284210)] ?_
  decide +kernel

theorem step108435 : Forces 13 101 11 [1,8,0,2,0,6,5,0,0,10,4,3] [] Required := by
  refine priced 10002 [(1667,p 0xca64a0e21061e394824418820c2),(1666,p 0x4210)] ?_
  decide +kernel

theorem step56414 : Forces 13 101 10 [1,8,0,2,0,6,5,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step108430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108431⟩, True.intro⟩, step108432⟩, True.intro⟩, True.intro⟩, step108433⟩, step108434⟩, step108435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25511 : Forces 13 101 9 [1,8,0,2,0,6,5,0,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step56414
  decide +kernel

theorem step25512 : Forces 13 101 9 [1,0,8,2,0,6,5,0,0,0,4,3] [] Required := by
  refine priced 10002 [(714,p 0x32caa4a0e25061e394818a3122082),(715,p 0x32ba64a0e21061e314814a3122082),(714,p 0x174d121070a1082)] ?_
  decide +kernel

theorem step25513 : Forces 13 101 9 [1,0,0,2,8,6,5,0,0,0,4,3] [] Required := by
  refine priced 9999 [(86,p 0x32cb2620e31061882894108a24082),(29,p 0x32cb2620e31061282894108a24082),(86,p 0x19659310718830941479e3882),(891,p 0xcb299283884184922082),(431,p 0x6534c841c38e1882)] ?_
  decide +kernel

theorem step56415 : Forces 13 101 10 [1,0,0,2,0,6,5,8,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step263118 : Forces 13 101 13 [1,9,0,2,0,6,5,8,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step263119 : Forces 13 101 13 [1,9,12,2,0,6,5,8,0,0,4,3] [] Required := by
  refine priced 10000 [(3333,p 0x65325281a2948),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step263120 : Forces 13 101 13 [1,9,0,2,12,6,5,8,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step263121 : Forces 13 101 13 [1,9,0,2,0,6,5,8,12,0,4,3] [] Required := by
  refine priced 6 [(1,p 0x1931491e394824418820c2)] ?_
  decide +kernel

theorem step263122 : Forces 13 101 13 [1,9,0,2,0,6,5,8,0,12,4,3] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step175034 : Forces 13 101 12 [1,9,0,2,0,6,5,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step263118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263119⟩, True.intro⟩, step263120⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263121⟩, step263122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108436 : Forces 13 101 11 [1,9,0,2,0,6,5,8,0,0,4,3] [] Required := by
  refine advance 5 7 ?_ step175034
  decide +kernel

theorem step56416 : Forces 13 101 10 [1,9,0,2,0,6,5,8,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step108436
  decide +kernel

theorem step56417 : Forces 13 101 10 [1,0,9,2,0,6,5,8,0,0,4,3] [] Required := by
  refine collision 2 4 5 7 11 ?_
  decide +kernel

theorem step56418 : Forces 13 101 10 [1,0,0,2,9,6,5,8,0,0,4,3] [] Required := by
  refine collision 3 5 5 7 11 ?_
  decide +kernel

theorem step56419 : Forces 13 101 10 [1,0,0,2,0,6,5,8,9,0,4,3] [] Required := by
  refine priced 10001 [(471,p 0xc98a48c5205a8e4482906962882),(117,p 0x64c5245a903c72905962082),(118,p 0x3262923c72905922082),(235,p 0x3262923c62904922082),(353,p 0x325a923462904922082),(1177,p 0x1084)] ?_
  decide +kernel

theorem step56420 : Forces 13 101 10 [1,0,0,2,0,6,5,8,0,9,4,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step25514 : Forces 13 101 9 [1,0,0,2,0,6,5,8,0,0,4,3] [] Required := by
  refine splitGap ?_ step56415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step56416⟩, step56417⟩, True.intro⟩, step56418⟩, True.intro⟩, True.intro⟩, True.intro⟩, step56419⟩, step56420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25515 : Forces 13 101 9 [1,0,0,2,0,6,5,0,8,0,4,3] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step25516 : Forces 13 101 9 [1,0,0,2,0,6,5,0,0,8,4,3] [] Required := by
  refine priced 10003 [(66,p 0x1964c41c5a0c4482907962882),(1250,p 0x1954941c420c3c72905922082),(197,p 0x1344841c420c2c529048a1082),(66,p 0x1344841c48a1082),(724,p 0x21080a1082)] ?_
  decide +kernel

theorem step11561 : Forces 13 101 8 [1,0,0,2,0,6,5,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step25510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step25511⟩, step25512⟩, True.intro⟩, step25513⟩, True.intro⟩, True.intro⟩, step25514⟩, step25515⟩, step25516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4787 : Forces 13 101 7 [1,0,0,2,0,6,5,0,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step11561
  decide +kernel

theorem step25517 : Forces 13 101 9 [1,0,0,2,0,0,5,6,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x65931281293934472905962882),(1,p 0x65925281293913c62904922082),(1,p 0x32992940f34529038e1882)] ?_
  decide +kernel

theorem step108437 : Forces 13 101 11 [1,8,0,2,0,0,5,6,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step108438 : Forces 13 101 11 [1,8,10,2,0,0,5,6,0,0,4,3] [] Required := by
  refine priced 10000 [(3333,p 0x194c94a079a2948),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step108439 : Forces 13 101 11 [1,8,0,2,10,0,5,6,0,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x1964c4a0524e448314418834518828c2)] ?_
  decide +kernel

theorem step263123 : Forces 13 101 13 [1,8,0,2,0,10,5,6,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step263124 : Forces 13 101 13 [1,8,12,2,0,10,5,6,0,0,4,3] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step263125 : Forces 13 101 13 [1,8,0,2,12,10,5,6,0,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x32c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step263126 : Forces 13 101 13 [1,8,0,2,0,10,5,6,12,0,4,3] [] Required := by
  refine priced 84 [(3,p 0xc98a48c520628e294622414834518828c2),(3,p 0x64c52462902d4722414834518828c2),(4,p 0x314a1a294824418820c2)] ?_
  decide +kernel

theorem step353501 : Forces 13 101 14 [1,8,0,2,0,10,5,6,0,12,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step353502 : Forces 13 101 14 [1,8,13,2,0,10,5,6,0,12,4,3] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step353503 : Forces 13 101 14 [1,8,0,2,13,10,5,6,0,12,4,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step353504 : Forces 13 101 14 [1,8,0,2,0,10,5,6,13,12,4,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step263127 : Forces 13 101 13 [1,8,0,2,0,10,5,6,0,12,4,3] [] Required := by
  refine splitGap ?_ step353501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353502⟩, True.intro⟩, step353503⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353504⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175035 : Forces 13 101 12 [1,8,0,2,0,10,5,6,0,0,4,3] [] Required := by
  refine splitGap ?_ step263123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263124⟩, True.intro⟩, step263125⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263126⟩, step263127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108440 : Forces 13 101 11 [1,8,0,2,0,10,5,6,0,0,4,3] [] Required := by
  refine advance 6 8 ?_ step175035
  decide +kernel

theorem step108441 : Forces 13 101 11 [1,8,0,2,0,0,5,6,10,0,4,3] [] Required := by
  refine priced 101 [(7,p 0x19314918a40b51c9a2414834518828c2),(1,p 0xc98a48b52099a31482c418820c2),(4,p 0x64a52489a294824418820c2)] ?_
  decide +kernel

theorem step263128 : Forces 13 101 13 [1,8,0,2,0,0,5,6,0,10,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step263129 : Forces 13 101 13 [1,8,12,2,0,0,5,6,0,10,4,3] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step263130 : Forces 13 101 13 [1,8,0,2,12,0,5,6,0,10,4,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step263131 : Forces 13 101 13 [1,8,0,2,0,12,5,6,0,10,4,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step263132 : Forces 13 101 13 [1,8,0,2,0,0,5,6,12,10,4,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step175036 : Forces 13 101 12 [1,8,0,2,0,0,5,6,0,10,4,3] [] Required := by
  refine splitGap ?_ step263128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263129⟩, True.intro⟩, step263130⟩, step263131⟩, True.intro⟩, True.intro⟩, step263132⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108442 : Forces 13 101 11 [1,8,0,2,0,0,5,6,0,10,4,3] [] Required := by
  refine advance 6 8 ?_ step175036
  decide +kernel

theorem step56421 : Forces 13 101 10 [1,8,0,2,0,0,5,6,0,0,4,3] [] Required := by
  refine splitGap ?_ step108437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108438⟩, True.intro⟩, step108439⟩, step108440⟩, True.intro⟩, True.intro⟩, step108441⟩, step108442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25518 : Forces 13 101 9 [1,8,0,2,0,0,5,6,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step56421
  decide +kernel

theorem step25519 : Forces 13 101 9 [1,0,8,2,0,0,5,6,0,0,4,3] [] Required := by
  refine priced 10002 [(312,p 0x32c98940c49caa2414820a3162882),(782,p 0x32b92940949c89e294814a3122082),(156,p 0x32b92940949c89a294814a3122082),(156,p 0x195494a089a294814a3122082),(157,p 0x195494a0896294814a3122082)] ?_
  decide +kernel

theorem step25520 : Forces 13 101 9 [1,0,0,2,8,0,5,6,0,0,4,3] [] Required := by
  refine priced 50 [(3,p 0x32c98940c49c89062883106962882),(2,p 0x32c94940949c89062883106962882)] ?_
  decide +kernel

theorem step56422 : Forces 13 101 10 [1,0,0,2,0,8,5,6,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step263133 : Forces 13 101 13 [1,9,0,2,0,8,5,6,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step263134 : Forces 13 101 13 [1,9,12,2,0,8,5,6,0,0,4,3] [] Required := by
  refine priced 10000 [(3333,p 0x65325281a2948),(3334,p 0x4a52)] ?_
  decide +kernel

theorem step263135 : Forces 13 101 13 [1,9,0,2,12,8,5,6,0,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x32c96940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step263136 : Forces 13 101 13 [1,9,0,2,0,8,5,6,12,0,4,3] [] Required := by
  refine priced 84 [(3,p 0xc98a48c520628e294622414834518828c2),(3,p 0x64c52462902d4722414834518828c2),(4,p 0x314a1a294824418820c2)] ?_
  decide +kernel

theorem step263137 : Forces 13 101 13 [1,9,0,2,0,8,5,6,0,12,4,3] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step175037 : Forces 13 101 12 [1,9,0,2,0,8,5,6,0,0,4,3] [] Required := by
  refine splitGap ?_ step263133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263134⟩, True.intro⟩, step263135⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263136⟩, step263137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108443 : Forces 13 101 11 [1,9,0,2,0,8,5,6,0,0,4,3] [] Required := by
  refine advance 6 8 ?_ step175037
  decide +kernel

theorem step56423 : Forces 13 101 10 [1,9,0,2,0,8,5,6,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step108443
  decide +kernel

theorem step56424 : Forces 13 101 10 [1,0,9,2,0,8,5,6,0,0,4,3] [] Required := by
  refine collision 2 4 6 8 11 ?_
  decide +kernel

theorem step56425 : Forces 13 101 10 [1,0,0,2,9,8,5,6,0,0,4,3] [] Required := by
  refine collision 3 5 6 8 11 ?_
  decide +kernel

theorem step56426 : Forces 13 101 10 [1,0,0,2,0,8,5,6,9,0,4,3] [] Required := by
  refine priced 10001 [(471,p 0xc98a48c5205a8e4482906962882),(117,p 0x64c5245a903c72905962082),(118,p 0x3262923c72905922082),(235,p 0x3262923c62904922082),(353,p 0x325a923462904922082),(1177,p 0x1084)] ?_
  decide +kernel

theorem step56427 : Forces 13 101 10 [1,0,0,2,0,8,5,6,0,9,4,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step25521 : Forces 13 101 9 [1,0,0,2,0,8,5,6,0,0,4,3] [] Required := by
  refine splitGap ?_ step56422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step56423⟩, step56424⟩, True.intro⟩, step56425⟩, True.intro⟩, True.intro⟩, True.intro⟩, step56426⟩, step56427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25522 : Forces 13 101 9 [1,0,0,2,0,0,5,6,8,0,4,3] [] Required := by
  refine priced 10002 [(667,p 0x326292314816a3934482906962882),(222,p 0x326292314814a3933c72905922082),(222,p 0x16a5112c52904922082),(222,p 0x631848a1082)] ?_
  decide +kernel

theorem step25523 : Forces 13 101 9 [1,0,0,2,0,0,5,6,0,8,4,3] [] Required := by
  refine priced 9998 [(714,p 0x1931281893934482906962882),(715,p 0x12948f2c529048a1082),(714,p 0x631848a1082)] ?_
  decide +kernel

theorem step11562 : Forces 13 101 8 [1,0,0,2,0,0,5,6,0,0,4,3] [] Required := by
  refine splitGap ?_ step25517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step25518⟩, step25519⟩, True.intro⟩, step25520⟩, step25521⟩, True.intro⟩, True.intro⟩, step25522⟩, step25523⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4788 : Forces 13 101 7 [1,0,0,2,0,0,5,6,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step11562
  decide +kernel

theorem step4789 : Forces 13 101 7 [1,0,0,2,0,0,5,0,6,0,4,3] [] Required := by
  refine priced 16 [(1,p 0x64c524b9483933c72905962882),(1,p 0x64c524a9283933c72905922082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step4790 : Forces 13 101 7 [1,0,0,2,0,0,5,0,0,6,4,3] [] Required := by
  refine priced 10000 [(556,p 0x32b9483913c72905922082),(555,p 0x32a9283913c72905922082),(1111,p 0x26890838f2c529048a1082),(556,p 0xa1082)] ?_
  decide +kernel

theorem step1717 : Forces 13 101 6 [1,0,0,2,0,0,5,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step4783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4784⟩, step4785⟩, True.intro⟩, step4786⟩, step4787⟩, True.intro⟩, step4788⟩, step4789⟩, step4790⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
