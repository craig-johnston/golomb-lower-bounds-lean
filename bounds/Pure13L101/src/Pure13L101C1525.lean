import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8741 : Forces 13 101 7 [1,0,0,0,0,0,5,4,0,3,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32625025272689e5962882),(1,p 0x19316a324a5025272279a4922082),(1,p 0xc98b51325281e69638e1882)] ?_
  decide +kernel

theorem step41786 : Forces 13 101 9 [1,6,0,0,0,0,5,4,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step41787 : Forces 13 101 9 [1,6,8,0,0,0,5,4,0,3,0,2] [] Required := by
  refine priced 10002 [(1111,p 0x64c5a8b94940a49c8a258a41842082102),(445,p 0x64c5a8a94940949c89e58a41842082102),(444,p 0x64c5a87962108),(222,p 0x64c5a86962108),(445,p 0x294a)] ?_
  decide +kernel

theorem step147564 : Forces 13 101 11 [1,6,0,8,0,0,5,4,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step147565 : Forces 13 101 11 [1,6,10,8,0,0,5,4,0,3,0,2] [] Required := by
  refine priced 10001 [(1429,p 0xc98b51529281293913c52902946),(476,p 0x64c5a8a94940949c89a2948),(476,p 0xc98b5094a47962948),(476,p 0xb5ac294a)] ?_
  decide +kernel

theorem step225432 : Forces 13 101 12 [1,6,0,8,10,0,5,4,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step225433 : Forces 13 101 12 [1,6,11,8,10,0,5,4,0,3,0,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step225434 : Forces 13 101 12 [1,6,0,8,10,11,5,4,0,3,0,2] [] Required := by
  refine priced 10003 [(417,p 0x64c5a8c98940c49c524c34518828c2),(833,p 0x3262d454a4a04a4e2c418820c2)] ?_
  decide +kernel

theorem step225435 : Forces 13 101 12 [1,6,0,8,10,0,5,4,11,3,0,2] [] Required := by
  refine collision 3 5 7 10 18 ?_
  decide +kernel

theorem step318612 : Forces 13 101 13 [1,6,0,8,10,0,5,4,0,3,11,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step318613 : Forces 13 101 13 [1,6,12,8,10,0,5,4,0,3,11,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step441430 : Forces 13 101 16 [1,6,0,8,10,12,5,4,0,3,11,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441431 : Forces 13 101 16 [1,6,15,8,10,12,5,4,0,3,11,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step441432 : Forces 13 101 16 [1,6,0,8,10,12,5,4,15,3,11,2] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step424406 : Forces 13 101 15 [1,6,0,8,10,12,5,4,0,3,11,2] [] Required := by
  refine splitGap ?_ step441430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441431⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441432⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387573 : Forces 13 101 14 [1,6,0,8,10,12,5,4,0,3,11,2] [] Required := by
  refine advance 9 11 ?_ step424406
  decide +kernel

theorem step318614 : Forces 13 101 13 [1,6,0,8,10,12,5,4,0,3,11,2] [] Required := by
  refine advance 10 12 ?_ step387573
  decide +kernel

theorem step318615 : Forces 13 101 13 [1,6,0,8,10,0,5,4,12,3,11,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step225436 : Forces 13 101 12 [1,6,0,8,10,0,5,4,0,3,11,2] [] Required := by
  refine splitGap ?_ step318612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318613⟩, True.intro⟩, True.intro⟩, step318614⟩, True.intro⟩, True.intro⟩, step318615⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147566 : Forces 13 101 11 [1,6,0,8,10,0,5,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step225432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step225433⟩, True.intro⟩, True.intro⟩, step225434⟩, True.intro⟩, True.intro⟩, step225435⟩, True.intro⟩, step225436⟩, True.intro⟩
  decide +kernel

theorem step225437 : Forces 13 101 12 [1,6,0,8,0,10,5,4,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step225438 : Forces 13 101 12 [1,6,11,8,0,10,5,4,0,3,0,2] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step225439 : Forces 13 101 12 [1,6,0,8,11,10,5,4,0,3,0,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step225440 : Forces 13 101 12 [1,6,0,8,0,10,5,4,11,3,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step318616 : Forces 13 101 13 [1,6,0,8,0,10,5,4,0,3,11,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step318617 : Forces 13 101 13 [1,6,12,8,0,10,5,4,0,3,11,2] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step318618 : Forces 13 101 13 [1,6,0,8,12,10,5,4,0,3,11,2] [] Required := by
  refine priced 9998 [(769,p 0xc98940b49c524c34518828c2),(2308,p 0x18c6)] ?_
  decide +kernel

theorem step318619 : Forces 13 101 13 [1,6,0,8,0,10,5,4,12,3,11,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step225441 : Forces 13 101 12 [1,6,0,8,0,10,5,4,0,3,11,2] [] Required := by
  refine splitGap ?_ step318616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318617⟩, True.intro⟩, step318618⟩, True.intro⟩, True.intro⟩, True.intro⟩, step318619⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147567 : Forces 13 101 11 [1,6,0,8,0,10,5,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step225437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step225438⟩, True.intro⟩, step225439⟩, True.intro⟩, True.intro⟩, True.intro⟩, step225440⟩, True.intro⟩, step225441⟩, True.intro⟩
  decide +kernel

theorem step147568 : Forces 13 101 11 [1,6,0,8,0,0,5,4,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step225442 : Forces 13 101 12 [1,6,0,8,0,0,5,4,0,3,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step225443 : Forces 13 101 12 [1,6,11,8,0,0,5,4,0,3,10,2] [] Required := by
  refine priced 4 [(1,p 0x54a4a089a2948),(1,p 0x294a)] ?_
  decide +kernel

theorem step225444 : Forces 13 101 12 [1,6,0,8,11,0,5,4,0,3,10,2] [] Required := by
  refine priced 9998 [(769,p 0x64c4a0624e4c831441882c518828c2),(2308,p 0x631818c6)] ?_
  decide +kernel

theorem step225445 : Forces 13 101 12 [1,6,0,8,0,11,5,4,0,3,10,2] [] Required := by
  refine priced 10002 [(625,p 0x64c4a0624e292622414834518828c2),(417,p 0x1525281a294824418820c2),(1250,p 0x529418c6)] ?_
  decide +kernel

theorem step225446 : Forces 13 101 12 [1,6,0,8,0,0,5,4,11,3,10,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step147569 : Forces 13 101 11 [1,6,0,8,0,0,5,4,0,3,10,2] [] Required := by
  refine splitGap ?_ step225442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step225443⟩, True.intro⟩, step225444⟩, step225445⟩, True.intro⟩, True.intro⟩, step225446⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86271 : Forces 13 101 10 [1,6,0,8,0,0,5,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step147564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147565⟩, True.intro⟩, step147566⟩, step147567⟩, True.intro⟩, True.intro⟩, step147568⟩, True.intro⟩, step147569⟩, True.intro⟩
  decide +kernel

theorem step41788 : Forces 13 101 9 [1,6,0,8,0,0,5,4,0,3,0,2] [] Required := by
  refine advance 6 8 ?_ step86271
  decide +kernel

theorem step147570 : Forces 13 101 11 [1,6,0,0,8,0,5,4,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step225447 : Forces 13 101 12 [1,6,10,0,8,0,5,4,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step225448 : Forces 13 101 12 [1,6,10,11,8,0,5,4,0,3,0,2] [] Required := by
  refine priced 10000 [(833,p 0x3262d464b4a0524e4483143988),(417,p 0x3262d454a4a0524e4483143988)] ?_
  decide +kernel

theorem step225449 : Forces 13 101 12 [1,6,10,0,8,11,5,4,0,3,0,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step225450 : Forces 13 101 12 [1,6,10,0,8,0,5,4,11,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step225451 : Forces 13 101 12 [1,6,10,0,8,0,5,4,0,3,11,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step147571 : Forces 13 101 11 [1,6,10,0,8,0,5,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step225447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225448⟩, True.intro⟩, step225449⟩, True.intro⟩, True.intro⟩, step225450⟩, True.intro⟩, step225451⟩, True.intro⟩
  decide +kernel

theorem step225452 : Forces 13 101 12 [1,6,0,10,8,0,5,4,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step225453 : Forces 13 101 12 [1,6,11,10,8,0,5,4,0,3,0,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step225454 : Forces 13 101 12 [1,6,0,10,8,11,5,4,0,3,0,2] [] Required := by
  refine priced 10003 [(417,p 0x64c5a8c98940c49c524c34518828c2),(833,p 0x3262d454a4a04a4e2c418820c2)] ?_
  decide +kernel

theorem step225455 : Forces 13 101 12 [1,6,0,10,8,0,5,4,11,3,0,2] [] Required := by
  refine collision 3 5 7 10 18 ?_
  decide +kernel

theorem step318620 : Forces 13 101 13 [1,6,0,10,8,0,5,4,0,3,11,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step318621 : Forces 13 101 13 [1,6,12,10,8,0,5,4,0,3,11,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step441433 : Forces 13 101 16 [1,6,0,10,8,12,5,4,0,3,11,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441434 : Forces 13 101 16 [1,6,15,10,8,12,5,4,0,3,11,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step441435 : Forces 13 101 16 [1,6,0,10,8,12,5,4,15,3,11,2] [] Required := by
  refine collision 4 8 8 11 29 ?_
  decide +kernel

theorem step424407 : Forces 13 101 15 [1,6,0,10,8,12,5,4,0,3,11,2] [] Required := by
  refine splitGap ?_ step441433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441434⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441435⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387574 : Forces 13 101 14 [1,6,0,10,8,12,5,4,0,3,11,2] [] Required := by
  refine advance 9 11 ?_ step424407
  decide +kernel

theorem step318622 : Forces 13 101 13 [1,6,0,10,8,12,5,4,0,3,11,2] [] Required := by
  refine advance 10 12 ?_ step387574
  decide +kernel

theorem step318623 : Forces 13 101 13 [1,6,0,10,8,0,5,4,12,3,11,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step225456 : Forces 13 101 12 [1,6,0,10,8,0,5,4,0,3,11,2] [] Required := by
  refine splitGap ?_ step318620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318621⟩, True.intro⟩, True.intro⟩, step318622⟩, True.intro⟩, True.intro⟩, step318623⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147572 : Forces 13 101 11 [1,6,0,10,8,0,5,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step225452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step225453⟩, True.intro⟩, True.intro⟩, step225454⟩, True.intro⟩, True.intro⟩, step225455⟩, True.intro⟩, step225456⟩, True.intro⟩
  decide +kernel

theorem step147573 : Forces 13 101 11 [1,6,0,0,8,10,5,4,0,3,0,2] [] Required := by
  refine priced 10000 [(588,p 0x19316a3262502d2714931134518828c2),(588,p 0x64c5a8a92940b24318818c2),(589,p 0x19316a12948b1c318818c2)] ?_
  decide +kernel

theorem step147574 : Forces 13 101 11 [1,6,0,0,8,0,5,4,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step225457 : Forces 13 101 12 [1,6,0,0,8,0,5,4,0,3,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step424408 : Forces 13 101 15 [1,6,11,0,8,0,5,4,0,3,10,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step448320 : Forces 13 101 17 [1,6,11,14,8,0,5,4,0,3,10,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step448321 : Forces 13 101 17 [1,6,11,14,8,16,5,4,0,3,10,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step448322 : Forces 13 101 17 [1,6,11,14,8,0,5,4,16,3,10,2] [] Required := by
  refine collision 1 4 8 12 31 ?_
  decide +kernel

theorem step441436 : Forces 13 101 16 [1,6,11,14,8,0,5,4,0,3,10,2] [] Required := by
  refine splitGap ?_ step448320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448321⟩, True.intro⟩, True.intro⟩, step448322⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424409 : Forces 13 101 15 [1,6,11,14,8,0,5,4,0,3,10,2] [] Required := by
  refine advance 9 12 ?_ step441436
  decide +kernel

theorem step448323 : Forces 13 101 17 [1,6,11,0,8,14,5,4,0,3,10,2] [16] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step448324 : Forces 13 101 17 [1,6,11,16,8,14,5,4,0,3,10,2] [] Required := by
  refine collision 2 4 4 7 27 ?_
  decide +kernel

theorem step448325 : Forces 13 101 17 [1,6,11,0,8,14,5,4,16,3,10,2] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step441437 : Forces 13 101 16 [1,6,11,0,8,14,5,4,0,3,10,2] [] Required := by
  refine splitGap ?_ step448323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448324⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448325⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424410 : Forces 13 101 15 [1,6,11,0,8,14,5,4,0,3,10,2] [] Required := by
  refine advance 9 12 ?_ step441437
  decide +kernel

theorem step424411 : Forces 13 101 15 [1,6,11,0,8,0,5,4,14,3,10,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step387575 : Forces 13 101 14 [1,6,11,0,8,0,5,4,0,3,10,2] [] Required := by
  refine splitGap ?_ step424408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424409⟩, True.intro⟩, step424410⟩, True.intro⟩, True.intro⟩, step424411⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318624 : Forces 13 101 13 [1,6,11,0,8,0,5,4,0,3,10,2] [] Required := by
  refine advance 9 11 ?_ step387575
  decide +kernel

theorem step225458 : Forces 13 101 12 [1,6,11,0,8,0,5,4,0,3,10,2] [] Required := by
  refine advance 10 12 ?_ step318624
  decide +kernel

theorem step225459 : Forces 13 101 12 [1,6,0,11,8,0,5,4,0,3,10,2] [] Required := by
  refine priced 9998 [(769,p 0x64c4a0624e4c831441882c518828c2),(2308,p 0x631818c6)] ?_
  decide +kernel

theorem step225460 : Forces 13 101 12 [1,6,0,0,8,11,5,4,0,3,10,2] [] Required := by
  refine priced 10001 [(1429,p 0x15292812938b24318818c2),(1428,p 0x992940b1c318818c2),(2857,p 0x2108)] ?_
  decide +kernel

theorem step225461 : Forces 13 101 12 [1,6,0,0,8,0,5,4,11,3,10,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step147575 : Forces 13 101 11 [1,6,0,0,8,0,5,4,0,3,10,2] [] Required := by
  refine splitGap ?_ step225457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step225458⟩, step225459⟩, True.intro⟩, step225460⟩, True.intro⟩, True.intro⟩, step225461⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86272 : Forces 13 101 10 [1,6,0,0,8,0,5,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step147570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147571⟩, step147572⟩, True.intro⟩, step147573⟩, True.intro⟩, True.intro⟩, step147574⟩, True.intro⟩, step147575⟩, True.intro⟩
  decide +kernel

theorem step41789 : Forces 13 101 9 [1,6,0,0,8,0,5,4,0,3,0,2] [] Required := by
  refine advance 6 8 ?_ step86272
  decide +kernel

theorem step41790 : Forces 13 101 9 [1,6,0,0,0,8,5,4,0,3,0,2] [] Required := by
  refine priced 10004 [(610,p 0x64c5a8c98940c49c524c45134518828c2),(244,p 0x3262d454a4a04a4e44d24418820c2),(244,p 0x64c5a84a5234b24318818c2),(487,p 0x3262d42c91c318818c2)] ?_
  decide +kernel

theorem step41791 : Forces 13 101 9 [1,6,0,0,0,0,5,4,8,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step41792 : Forces 13 101 9 [1,6,0,0,0,0,5,4,0,3,8,2] [] Required := by
  refine priced 2 [(1,p 0x29291a59218c6),(1,p 0x1a59218c6)] ?_
  decide +kernel

theorem step18994 : Forces 13 101 8 [1,6,0,0,0,0,5,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step41786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41787⟩, step41788⟩, step41789⟩, step41790⟩, True.intro⟩, True.intro⟩, step41791⟩, True.intro⟩, step41792⟩, True.intro⟩
  decide +kernel

theorem step8742 : Forces 13 101 7 [1,6,0,0,0,0,5,4,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step18994
  decide +kernel

theorem step18995 : Forces 13 101 8 [1,0,6,0,0,0,5,4,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f1483162882),(1,p 0xc98b51925281293913cd1083122082),(1,p 0x19316a264a503cd14840e1882)] ?_
  decide +kernel

theorem step18996 : Forces 13 101 8 [1,7,6,0,0,0,5,4,0,3,0,2] [] Required := by
  refine priced 10000 [(333,p 0x64c5a8c94940a49c8a258a41842082102),(1111,p 0x64c5a8a94940949c89e58a41842082102),(223,p 0x19316a2a52502527227962106),(666,p 0xc98b5094a47962108)] ?_
  decide +kernel

theorem step18997 : Forces 13 101 8 [1,0,6,7,0,0,5,4,0,3,0,2] [] Required := by
  refine priced 9998 [(549,p 0x64c5a8c98940c49caa241481ca3162882),(55,p 0x64c5a8c94940a49c89a294814a3122082),(275,p 0x3262d45494a089a294814a3122082),(247,p 0x64c5a8525244d14a4122082),(275,p 0x64c5a852523cb14a4122082),(247,p 0x3262d414a50a1082)] ?_
  decide +kernel

theorem step41793 : Forces 13 101 9 [1,0,6,0,7,0,5,4,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step41794 : Forces 13 101 9 [1,8,6,0,7,0,5,4,0,3,0,2] [] Required := by
  refine collision 0 2 6 8 9 ?_
  decide +kernel

theorem step41795 : Forces 13 101 9 [1,0,6,8,7,0,5,4,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step41796 : Forces 13 101 9 [1,0,6,0,7,8,5,4,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step41797 : Forces 13 101 9 [1,0,6,0,7,0,5,4,8,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step41798 : Forces 13 101 9 [1,0,6,0,7,0,5,4,0,3,8,2] [] Required := by
  refine priced 200 [(1,p 0xc98940c49ca9262911c83162882),(5,p 0xc98940c49c990628f1883162882),(12,p 0xc98940a49c890628f1883162882),(28,p 0x18c60a1082)] ?_
  decide +kernel

theorem step18998 : Forces 13 101 8 [1,0,6,0,7,0,5,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step41793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41794⟩, True.intro⟩, step41795⟩, True.intro⟩, step41796⟩, True.intro⟩, True.intro⟩, step41797⟩, True.intro⟩, step41798⟩, True.intro⟩
  decide +kernel

theorem step18999 : Forces 13 101 8 [1,0,6,0,0,7,5,4,0,3,0,2] [] Required := by
  refine priced 10000 [(147,p 0x64c5a8c98940c49c624c45120831e3882),(147,p 0x64c5a8c98940c49c624c45120831a3082),(147,p 0x64c5a8c98940a49c524c45120831a3082),(735,p 0x19316a2a525034910830e1882),(589,p 0x64c5a84a5234910830e1882)] ?_
  decide +kernel

theorem step19000 : Forces 13 101 8 [1,0,6,0,0,0,5,4,7,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f1483162882),(1,p 0x19316a18b4913cd1083122082),(1,p 0x3262d43cd14840e1882)] ?_
  decide +kernel

theorem step19001 : Forces 13 101 8 [1,0,6,0,0,0,5,4,0,3,7,2] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step8743 : Forces 13 101 7 [1,0,6,0,0,0,5,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step18995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18996⟩, True.intro⟩, step18997⟩, step18998⟩, step18999⟩, True.intro⟩, True.intro⟩, step19000⟩, True.intro⟩, step19001⟩, True.intro⟩
  decide +kernel

theorem step19002 : Forces 13 101 8 [1,0,0,6,0,0,5,4,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931281293934472905962882),(1,p 0xc98b51925281293913c62904922082),(1,p 0x64c5a8992940f34529038e1882)] ?_
  decide +kernel

theorem step147576 : Forces 13 101 11 [1,7,0,6,0,0,5,4,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step147577 : Forces 13 101 11 [1,7,10,6,0,0,5,4,0,3,0,2] [] Required := by
  refine priced 10001 [(1429,p 0xc98b51529281293913c52902946),(476,p 0x64c5a8a94940949c89a2948),(476,p 0xc98b5094a47962948),(476,p 0xb5ac294a)] ?_
  decide +kernel

theorem step147578 : Forces 13 101 11 [1,7,0,6,10,0,5,4,0,3,0,2] [] Required := by
  refine priced 40 [(4,p 0x3262d464c4a0524e44831441882c518828c2),(1,p 0x19316a22318a24318818c2)] ?_
  decide +kernel

theorem step147579 : Forces 13 101 11 [1,7,0,6,0,10,5,4,0,3,0,2] [] Required := by
  refine priced 10000 [(714,p 0x3262d464c4a0624e292622414834518828c2),(715,p 0x19316a16294824318818c2)] ?_
  decide +kernel

theorem step147580 : Forces 13 101 11 [1,7,0,6,0,0,5,4,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step225462 : Forces 13 101 12 [1,7,0,6,0,0,5,4,0,3,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step225463 : Forces 13 101 12 [1,7,11,6,0,0,5,4,0,3,10,2] [] Required := by
  refine priced 4 [(1,p 0x54a4a089a2948),(1,p 0x294a)] ?_
  decide +kernel

theorem step225464 : Forces 13 101 12 [1,7,0,6,11,0,5,4,0,3,10,2] [] Required := by
  refine priced 9998 [(769,p 0x64c4a0624e4c831441882c518828c2),(2308,p 0x631818c6)] ?_
  decide +kernel

theorem step225465 : Forces 13 101 12 [1,7,0,6,0,11,5,4,0,3,10,2] [] Required := by
  refine priced 10002 [(625,p 0x64c4a0624e292622414834518828c2),(417,p 0x1525281a294824418820c2),(1250,p 0x529418c6)] ?_
  decide +kernel

theorem step225466 : Forces 13 101 12 [1,7,0,6,0,0,5,4,11,3,10,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step147581 : Forces 13 101 11 [1,7,0,6,0,0,5,4,0,3,10,2] [] Required := by
  refine splitGap ?_ step225462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step225463⟩, True.intro⟩, step225464⟩, step225465⟩, True.intro⟩, True.intro⟩, step225466⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86273 : Forces 13 101 10 [1,7,0,6,0,0,5,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step147576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147577⟩, True.intro⟩, step147578⟩, step147579⟩, True.intro⟩, True.intro⟩, step147580⟩, True.intro⟩, step147581⟩, True.intro⟩
  decide +kernel

theorem step41799 : Forces 13 101 9 [1,7,0,6,0,0,5,4,0,3,0,2] [] Required := by
  refine advance 6 8 ?_ step86273
  decide +kernel

theorem step19003 : Forces 13 101 8 [1,7,0,6,0,0,5,4,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step41799
  decide +kernel

theorem step19004 : Forces 13 101 8 [1,0,7,6,0,0,5,4,0,3,0,2] [] Required := by
  refine priced 9998 [(549,p 0x64c5a8c98940c49caa241481ca3162882),(55,p 0x64c5a8c94940a49c89a294814a3122082),(275,p 0x3262d45494a089a294814a3122082),(247,p 0x64c5a8525244d14a4122082),(275,p 0x64c5a852523cb14a4122082),(247,p 0x3262d414a50a1082)] ?_
  decide +kernel

theorem step19005 : Forces 13 101 8 [1,0,0,6,7,0,5,4,0,3,0,2] [] Required := by
  refine priced 10004 [(264,p 0x64c5a8c98940c49ca9062883107962882),(88,p 0x64c5a8c96940a49c89062883107962882),(264,p 0x64c5a8c96940a49c89062883106962882),(35,p 0x64c5a8c96940a49c88e62863105962882),(353,p 0x64c5a8c94940a49c88e62863105962882),(633,p 0x3262d418c60a1082)] ?_
  decide +kernel

theorem step19006 : Forces 13 101 8 [1,0,0,6,0,7,5,4,0,3,0,2] [] Required := by
  refine priced 10001 [(635,p 0x64c5a8c98940b49c524c4482906962882),(198,p 0x19316a2a52503c62904922082),(119,p 0x19316a2a4a503c62904922082),(199,p 0x19316a2a4a503462904922082),(555,p 0x64c5a838a1082)] ?_
  decide +kernel

theorem step19007 : Forces 13 101 8 [1,0,0,6,0,0,5,4,7,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b4134472905962882),(1,p 0x19316a18b4913c62904922082),(1,p 0xc98b50f34529038e1882)] ?_
  decide +kernel

theorem step19008 : Forces 13 101 8 [1,0,0,6,0,0,5,4,0,3,7,2] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step8744 : Forces 13 101 7 [1,0,0,6,0,0,5,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step19002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step19003⟩, step19004⟩, True.intro⟩, step19005⟩, step19006⟩, True.intro⟩, True.intro⟩, step19007⟩, True.intro⟩, step19008⟩, True.intro⟩
  decide +kernel

theorem step19009 : Forces 13 101 8 [1,0,0,0,6,0,5,4,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b519312812939320c51e5962882),(1,p 0xc98b51925281293911cc51a4922082),(1,p 0x64c5a8992940f18c51638e1882)] ?_
  decide +kernel

theorem step147582 : Forces 13 101 11 [1,7,0,0,6,0,5,4,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step225467 : Forces 13 101 12 [1,7,10,0,6,0,5,4,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step225468 : Forces 13 101 12 [1,7,10,11,6,0,5,4,0,3,0,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step225469 : Forces 13 101 12 [1,7,10,0,6,11,5,4,0,3,0,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step225470 : Forces 13 101 12 [1,7,10,0,6,0,5,4,11,3,0,2] [] Required := by
  refine collision 0 3 7 10 18 ?_
  decide +kernel

theorem step318625 : Forces 13 101 13 [1,7,10,0,6,0,5,4,0,3,11,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step318626 : Forces 13 101 13 [1,7,10,12,6,0,5,4,0,3,11,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step318627 : Forces 13 101 13 [1,7,10,0,6,12,5,4,0,3,11,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step318628 : Forces 13 101 13 [1,7,10,0,6,0,5,4,12,3,11,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step225471 : Forces 13 101 12 [1,7,10,0,6,0,5,4,0,3,11,2] [] Required := by
  refine splitGap ?_ step318625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step318626⟩, True.intro⟩, step318627⟩, True.intro⟩, True.intro⟩, step318628⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step147583 : Forces 13 101 11 [1,7,10,0,6,0,5,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step225467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step225468⟩, True.intro⟩, step225469⟩, True.intro⟩, True.intro⟩, step225470⟩, True.intro⟩, step225471⟩, True.intro⟩
  decide +kernel

theorem step147584 : Forces 13 101 11 [1,7,0,10,6,0,5,4,0,3,0,2] [] Required := by
  refine priced 40 [(4,p 0x3262d464c4a0524e44831441882c518828c2),(1,p 0x19316a22318a24318818c2)] ?_
  decide +kernel

theorem step147585 : Forces 13 101 11 [1,7,0,0,6,10,5,4,0,3,0,2] [] Required := by
  refine priced 10000 [(588,p 0x19316a3262502d2714931134518828c2),(588,p 0x64c5a8a92940b24318818c2),(589,p 0x19316a12948b1c318818c2)] ?_
  decide +kernel

theorem step147586 : Forces 13 101 11 [1,7,0,0,6,0,5,4,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step225472 : Forces 13 101 12 [1,7,0,0,6,0,5,4,0,3,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step424412 : Forces 13 101 15 [1,7,11,0,6,0,5,4,0,3,10,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step448326 : Forces 13 101 17 [1,7,11,14,6,0,5,4,0,3,10,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step448327 : Forces 13 101 17 [1,7,11,14,6,16,5,4,0,3,10,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step448328 : Forces 13 101 17 [1,7,11,14,6,0,5,4,16,3,10,2] [] Required := by
  refine collision 2 5 8 12 31 ?_
  decide +kernel

theorem step441438 : Forces 13 101 16 [1,7,11,14,6,0,5,4,0,3,10,2] [] Required := by
  refine splitGap ?_ step448326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448327⟩, True.intro⟩, True.intro⟩, step448328⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step424413 : Forces 13 101 15 [1,7,11,14,6,0,5,4,0,3,10,2] [] Required := by
  refine advance 9 12 ?_ step441438
  decide +kernel

theorem step424414 : Forces 13 101 15 [1,7,11,0,6,14,5,4,0,3,10,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step424415 : Forces 13 101 15 [1,7,11,0,6,0,5,4,14,3,10,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step387576 : Forces 13 101 14 [1,7,11,0,6,0,5,4,0,3,10,2] [] Required := by
  refine splitGap ?_ step424412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step424413⟩, True.intro⟩, step424414⟩, True.intro⟩, True.intro⟩, step424415⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318629 : Forces 13 101 13 [1,7,11,0,6,0,5,4,0,3,10,2] [] Required := by
  refine advance 9 11 ?_ step387576
  decide +kernel

theorem step225473 : Forces 13 101 12 [1,7,11,0,6,0,5,4,0,3,10,2] [] Required := by
  refine advance 10 12 ?_ step318629
  decide +kernel

theorem step225474 : Forces 13 101 12 [1,7,0,11,6,0,5,4,0,3,10,2] [] Required := by
  refine priced 9998 [(769,p 0x64c4a0624e4c831441882c518828c2),(2308,p 0x631818c6)] ?_
  decide +kernel

theorem step225475 : Forces 13 101 12 [1,7,0,0,6,11,5,4,0,3,10,2] [] Required := by
  refine priced 10001 [(1429,p 0x15292812938b24318818c2),(1428,p 0x992940b1c318818c2),(2857,p 0x2108)] ?_
  decide +kernel

theorem step225476 : Forces 13 101 12 [1,7,0,0,6,0,5,4,11,3,10,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step147587 : Forces 13 101 11 [1,7,0,0,6,0,5,4,0,3,10,2] [] Required := by
  refine splitGap ?_ step225472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step225473⟩, step225474⟩, True.intro⟩, step225475⟩, True.intro⟩, True.intro⟩, step225476⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step86274 : Forces 13 101 10 [1,7,0,0,6,0,5,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step147582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step147583⟩, step147584⟩, True.intro⟩, step147585⟩, True.intro⟩, True.intro⟩, step147586⟩, True.intro⟩, step147587⟩, True.intro⟩
  decide +kernel

theorem step41800 : Forces 13 101 9 [1,7,0,0,6,0,5,4,0,3,0,2] [] Required := by
  refine advance 6 8 ?_ step86274
  decide +kernel

theorem step19010 : Forces 13 101 8 [1,7,0,0,6,0,5,4,0,3,0,2] [] Required := by
  refine advance 0 2 ?_ step41800
  decide +kernel

theorem step41801 : Forces 13 101 9 [1,0,7,0,6,0,5,4,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f1483162882),(1,p 0x64c5a8c92940949c88e628d1083122082),(1,p 0xc98b51325281e318a14840e1882)] ?_
  decide +kernel

theorem step41802 : Forces 13 101 9 [1,8,7,0,6,0,5,4,0,3,0,2] [] Required := by
  refine collision 0 2 6 8 9 ?_
  decide +kernel

theorem step41803 : Forces 13 101 9 [1,0,7,8,6,0,5,4,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e549314418820c31a3082),(104,p 0x3262d464c4a05a4e54931439881cc31a3082),(48,p 0x3262d464c4a05a4e54831439881cc31a3082),(19,p 0x3262d464c4a05a4e44831439881cc3162882),(200,p 0x3262d464c4a05a4e448314318818c3162882),(200,p 0x3262d464c4a0524e448314318818c3162882),(19,p 0x3262d464b4a0524e448314318818c3162882),(19,p 0xc98b5192d2822398a18c4162882),(57,p 0x64c5a8c9694111cc5122082),(38,p 0x64c5a8c9494111cc5122082),(19,p 0x64c5a8a94941118c5122082),(915,p 0x19316a14948f18c50e1882)] ?_
  decide +kernel

theorem step41804 : Forces 13 101 9 [1,0,7,0,6,8,5,4,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e292612929120831a3082),(104,p 0x3262d464c4a05a4e292612928f1c831a3082),(48,p 0x19316a3262502d2714930f1c831a3082),(19,p 0xc98b519312816938f1c83162882),(200,p 0xc98b519312816938d1883162882),(200,p 0xc98b519312814938d1883162882),(19,p 0xc98b5192d2814938d1883162882),(19,p 0x64c5a8c96940d1483162882),(57,p 0x64c5a8c96940b1483122082),(38,p 0x64c5a8c94940b1483122082),(19,p 0x64c5a8a94940b1483122082),(915,p 0x19316a14948910830e1882)] ?_
  decide +kernel

theorem step41805 : Forces 13 101 9 [1,0,7,0,6,0,5,4,8,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f1483162882),(1,p 0xc98b50c5a488e628d1083122082),(1,p 0x19316a1e318a14840e1882)] ?_
  decide +kernel

theorem step41806 : Forces 13 101 9 [1,0,7,0,6,0,5,4,0,3,8,2] [] Required := by
  refine priced 200 [(1,p 0xc98940c49ca9262911c83162882),(5,p 0xc98940c49c990628f1883162882),(12,p 0xc98940a49c890628f1883162882),(28,p 0x18c60a1082)] ?_
  decide +kernel

theorem step19011 : Forces 13 101 8 [1,0,7,0,6,0,5,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step41801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step41802⟩, True.intro⟩, step41803⟩, True.intro⟩, step41804⟩, True.intro⟩, True.intro⟩, step41805⟩, True.intro⟩, step41806⟩, True.intro⟩
  decide +kernel

theorem step19012 : Forces 13 101 8 [1,0,0,7,6,0,5,4,0,3,0,2] [] Required := by
  refine priced 10004 [(264,p 0x64c5a8c98940c49ca9062883107962882),(88,p 0x64c5a8c96940a49c89062883107962882),(264,p 0x64c5a8c96940a49c89062883106962882),(35,p 0x64c5a8c96940a49c88e62863105962882),(353,p 0x64c5a8c94940a49c88e62863105962882),(633,p 0x3262d418c60a1082)] ?_
  decide +kernel

theorem step19013 : Forces 13 101 8 [1,0,0,0,6,7,5,4,0,3,0,2] [] Required := by
  refine priced 9998 [(333,p 0x64c5a8c98940c49c624c31252a89e3882),(1334,p 0xc98b51325281638e1882)] ?_
  decide +kernel

theorem step19014 : Forces 13 101 8 [1,0,0,0,6,0,5,4,7,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41320c51e5962882),(1,p 0x19316a18b4911cc51a4922082),(1,p 0xc98b50f18c51638e1882)] ?_
  decide +kernel

theorem step19015 : Forces 13 101 8 [1,0,0,0,6,0,5,4,0,3,7,2] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step8745 : Forces 13 101 7 [1,0,0,0,6,0,5,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step19009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step19010⟩, step19011⟩, step19012⟩, True.intro⟩, step19013⟩, True.intro⟩, True.intro⟩, step19014⟩, True.intro⟩, step19015⟩, True.intro⟩
  decide +kernel

theorem step8746 : Forces 13 101 7 [1,0,0,0,0,6,5,4,0,3,0,2] [] Required := by
  refine priced 10003 [(380,p 0xc98b519312818938c498aa289e3882),(316,p 0xc98b519292814938a49889a4922082),(380,p 0x64c5a859248e1882),(127,p 0x64c5a859238a1082),(379,p 0x19316a1238a1082)] ?_
  decide +kernel

theorem step8747 : Forces 13 101 7 [1,0,0,0,0,0,5,4,6,3,0,2] [] Required := by
  refine collision 6 8 8 10 9 ?_
  decide +kernel

theorem step8748 : Forces 13 101 7 [1,0,0,0,0,0,5,4,0,3,6,2] [] Required := by
  refine collision 6 8 9 11 9 ?_
  decide +kernel

theorem step3296 : Forces 13 101 6 [1,0,0,0,0,0,5,4,0,3,0,2] [] Required := by
  refine splitGap ?_ step8741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8742⟩, step8743⟩, step8744⟩, step8745⟩, step8746⟩, True.intro⟩, True.intro⟩, step8747⟩, True.intro⟩, step8748⟩, True.intro⟩
  decide +kernel

theorem step3297 : Forces 13 101 6 [1,0,0,0,0,0,0,4,5,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a689e5962882),(1,p 0xc98b50c5a49a279a4922082),(1,p 0x64c5a889e69638e1882)] ?_
  decide +kernel

theorem step3298 : Forces 13 101 6 [1,0,0,0,0,0,0,4,0,3,5,2] [] Required := by
  refine priced 10000 [(556,p 0x64c4a09a289a6922082),(555,p 0x64c4a09a289a5922082),(556,p 0x89a59238a1082),(1111,p 0x79a59238a1082)] ?_
  decide +kernel

theorem step987 : Forces 13 101 5 [1,0,0,0,0,0,0,0,4,3,0,2] [] Required := by
  refine priced 10000 [(312,p 0x3262d4316932caa99e79a3082),(147,p 0x3262d431692ea9e79a4922082),(607,p 0x3262d431692a99e79a4922082),(148,p 0x3262d431692a99e79a48e1882),(147,p 0x3262d431692a79e79648e1882),(74,p 0x3262d42d692279e69238e1882),(6,p 0x2d6b0e738529438e1882),(62,p 0xb5ac39ce14a50a1082),(6,p 0x39ce14a50a1082),(360,p 0xa1082)] ?_
  decide +kernel

end Pure13L101
