import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37880 : Forces 13 101 9 [1,4,0,0,7,0,3,0,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step79621 : Forces 13 101 10 [1,4,8,0,7,0,3,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831478a41852082902),(1,p 0x64c5a8ca64a0e44731468841842082102),(1,p 0x64c5a89a6420e3c63142908)] ?_
  decide +kernel

theorem step79622 : Forces 13 101 10 [1,4,8,9,7,0,3,0,0,6,0,2] [] Required := by
  refine priced 10 [(1,p 0x3262d4653250722398a),(1,p 0x3262d4553250722398a)] ?_
  decide +kernel

theorem step79623 : Forces 13 101 10 [1,4,8,0,7,9,3,0,0,6,0,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step79624 : Forces 13 101 10 [1,4,8,0,7,0,3,9,0,6,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step140116 : Forces 13 101 11 [1,4,8,0,7,0,3,0,9,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step140117 : Forces 13 101 11 [1,4,8,10,7,0,3,0,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step140118 : Forces 13 101 11 [1,4,8,0,7,10,3,0,9,6,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step140119 : Forces 13 101 11 [1,4,8,0,7,0,3,10,9,6,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step140120 : Forces 13 101 11 [1,4,8,0,7,0,3,0,9,6,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step79625 : Forces 13 101 10 [1,4,8,0,7,0,3,0,9,6,0,2] [] Required := by
  refine splitGap ?_ step140116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step140117⟩, True.intro⟩, step140118⟩, True.intro⟩, step140119⟩, True.intro⟩, True.intro⟩, step140120⟩, True.intro⟩
  decide +kernel

theorem step79626 : Forces 13 101 10 [1,4,8,0,7,0,3,0,0,6,9,2] [] Required := by
  refine priced 4 [(1,p 0xaa2420e1cc6162106),(1,p 0x2a89083873182108)] ?_
  decide +kernel

theorem step37881 : Forces 13 101 9 [1,4,8,0,7,0,3,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step79621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79622⟩, True.intro⟩, step79623⟩, True.intro⟩, step79624⟩, step79625⟩, True.intro⟩, step79626⟩, True.intro⟩
  decide +kernel

theorem step79627 : Forces 13 101 10 [1,4,0,8,7,0,3,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step79628 : Forces 13 101 10 [1,4,9,8,7,0,3,0,0,6,0,2] [] Required := by
  refine priced 10 [(1,p 0x3262d4653250722398a),(1,p 0x3262d4553250722398a)] ?_
  decide +kernel

theorem step140121 : Forces 13 101 11 [1,4,0,8,7,9,3,0,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step140122 : Forces 13 101 11 [1,4,10,8,7,9,3,0,0,6,0,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step140123 : Forces 13 101 11 [1,4,0,8,7,9,3,10,0,6,0,2] [] Required := by
  refine priced 10005 [(667,p 0xc98b519312818938a4984a4a3c718838c2),(1666,p 0x62d6)] ?_
  decide +kernel

theorem step140124 : Forces 13 101 11 [1,4,0,8,7,9,3,0,10,6,0,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step140125 : Forces 13 101 11 [1,4,0,8,7,9,3,0,0,6,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step79629 : Forces 13 101 10 [1,4,0,8,7,9,3,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step140121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140123⟩, step140124⟩, True.intro⟩, step140125⟩, True.intro⟩
  decide +kernel

theorem step140126 : Forces 13 101 11 [1,4,0,8,7,0,3,9,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step140127 : Forces 13 101 11 [1,4,10,8,7,0,3,9,0,6,0,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step140128 : Forces 13 101 11 [1,4,0,8,7,10,3,9,0,6,0,2] [] Required := by
  refine priced 10005 [(667,p 0xc98b519312818938a4984a4a3c718838c2),(1666,p 0x62d6)] ?_
  decide +kernel

theorem step140129 : Forces 13 101 11 [1,4,0,8,7,0,3,9,10,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step140130 : Forces 13 101 11 [1,4,0,8,7,0,3,9,0,6,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step79630 : Forces 13 101 10 [1,4,0,8,7,0,3,9,0,6,0,2] [] Required := by
  refine splitGap ?_ step140126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140127⟩, True.intro⟩, True.intro⟩, step140128⟩, True.intro⟩, True.intro⟩, step140129⟩, True.intro⟩, step140130⟩, True.intro⟩
  decide +kernel

theorem step79631 : Forces 13 101 10 [1,4,0,8,7,0,3,0,9,6,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step79632 : Forces 13 101 10 [1,4,0,8,7,0,3,0,0,6,9,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step37882 : Forces 13 101 9 [1,4,0,8,7,0,3,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step79627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79628⟩, True.intro⟩, True.intro⟩, step79629⟩, True.intro⟩, step79630⟩, step79631⟩, True.intro⟩, step79632⟩, True.intro⟩
  decide +kernel

theorem step79633 : Forces 13 101 10 [1,4,0,0,7,8,3,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e250610828f2c518828c2),(1,p 0x3262d4653250710830d24418820c2),(1,p 0x19316a26990838b1c318818c2)] ?_
  decide +kernel

theorem step79634 : Forces 13 101 10 [1,4,9,0,7,8,3,0,0,6,0,2] [] Required := by
  refine priced 10002 [(123,p 0x3262d4655290712830841478e41872083902),(494,p 0x3262d4655290712830841478a41852082902),(124,p 0x3262d4653250710830841478a41852082902),(1852,p 0xc96b51544841c2108)] ?_
  decide +kernel

theorem step79635 : Forces 13 101 10 [1,4,0,9,7,8,3,0,0,6,0,2] [] Required := by
  refine priced 40 [(2,p 0x3262d4659310714830941442083c718838c2),(3,p 0x64c5a8aa2420e1c318818c2),(1,p 0xc98b51544841c18c6),(2,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step79636 : Forces 13 101 10 [1,4,0,0,7,8,3,9,0,6,0,2] [] Required := by
  refine priced 10000 [(357,p 0x3262d464c4a0624e31261492913c718838c2),(238,p 0x64c5a8c94940f24318818c2),(238,p 0x19316a14948f24318818c2),(238,p 0x19316a14948d24318818c2),(596,p 0x19316a1494891c318818c2)] ?_
  decide +kernel

theorem step79637 : Forces 13 101 10 [1,4,0,0,7,8,3,0,9,6,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step79638 : Forces 13 101 10 [1,4,0,0,7,8,3,0,0,6,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step37883 : Forces 13 101 9 [1,4,0,0,7,8,3,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step79633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79634⟩, step79635⟩, True.intro⟩, True.intro⟩, True.intro⟩, step79636⟩, step79637⟩, True.intro⟩, step79638⟩, True.intro⟩
  decide +kernel

theorem step79639 : Forces 13 101 10 [1,4,0,0,7,0,3,8,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step140131 : Forces 13 101 11 [1,4,9,0,7,0,3,8,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step140132 : Forces 13 101 11 [1,4,9,10,7,0,3,8,0,6,0,2] [] Required := by
  refine priced 10002 [(556,p 0x3262d464a4a0524e4c83143988),(833,p 0x19316a2a4a50252722318a),(833,p 0x3262d44c94a0398c)] ?_
  decide +kernel

theorem step140133 : Forces 13 101 11 [1,4,9,0,7,10,3,8,0,6,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step140134 : Forces 13 101 11 [1,4,9,0,7,0,3,8,10,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step140135 : Forces 13 101 11 [1,4,9,0,7,0,3,8,0,6,10,2] [] Required := by
  refine priced 1 [(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step79640 : Forces 13 101 10 [1,4,9,0,7,0,3,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step140131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step140132⟩, True.intro⟩, step140133⟩, True.intro⟩, True.intro⟩, step140134⟩, True.intro⟩, step140135⟩, True.intro⟩
  decide +kernel

theorem step140136 : Forces 13 101 11 [1,4,0,9,7,0,3,8,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step140137 : Forces 13 101 11 [1,4,10,9,7,0,3,8,0,6,0,2] [] Required := by
  refine priced 10002 [(556,p 0x3262d464a4a0524e4c83143988),(833,p 0x19316a2a4a50252722318a),(833,p 0x3262d44c94a0398c)] ?_
  decide +kernel

theorem step140138 : Forces 13 101 11 [1,4,0,9,7,10,3,8,0,6,0,2] [] Required := by
  refine priced 10005 [(667,p 0xc98b519312818938a4984a4a3c718838c2),(1666,p 0x62d6)] ?_
  decide +kernel

theorem step140139 : Forces 13 101 11 [1,4,0,9,7,0,3,8,10,6,0,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step140140 : Forces 13 101 11 [1,4,0,9,7,0,3,8,0,6,10,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step79641 : Forces 13 101 10 [1,4,0,9,7,0,3,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step140136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140137⟩, True.intro⟩, True.intro⟩, step140138⟩, True.intro⟩, True.intro⟩, step140139⟩, True.intro⟩, step140140⟩, True.intro⟩
  decide +kernel

theorem step79642 : Forces 13 101 10 [1,4,0,0,7,9,3,8,0,6,0,2] [] Required := by
  refine priced 200 [(2,p 0x3262d464c4a0624e312618929544818840c2),(3,p 0x3262d464c4a0624e312614929544818840c2),(2,p 0x3262d464c4a0624e31261492953c618830c2),(28,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step79643 : Forces 13 101 10 [1,4,0,0,7,0,3,8,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step79644 : Forces 13 101 10 [1,4,0,0,7,0,3,8,0,6,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step37884 : Forces 13 101 9 [1,4,0,0,7,0,3,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step79639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79640⟩, step79641⟩, True.intro⟩, step79642⟩, True.intro⟩, True.intro⟩, step79643⟩, True.intro⟩, step79644⟩, True.intro⟩
  decide +kernel

theorem step79645 : Forces 13 101 10 [1,4,0,0,7,0,3,0,8,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step79646 : Forces 13 101 10 [1,4,9,0,7,0,3,0,8,6,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step140141 : Forces 13 101 11 [1,4,0,9,7,0,3,0,8,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step140142 : Forces 13 101 11 [1,4,10,9,7,0,3,0,8,6,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step140143 : Forces 13 101 11 [1,4,0,9,7,10,3,0,8,6,0,2] [] Required := by
  refine priced 7 [(1,p 0x64c5a862d254a41c420c2c418820c2)] ?_
  decide +kernel

theorem step140144 : Forces 13 101 11 [1,4,0,9,7,0,3,10,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step140145 : Forces 13 101 11 [1,4,0,9,7,0,3,0,8,6,10,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step79647 : Forces 13 101 10 [1,4,0,9,7,0,3,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step140141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140142⟩, True.intro⟩, True.intro⟩, step140143⟩, True.intro⟩, step140144⟩, True.intro⟩, True.intro⟩, step140145⟩, True.intro⟩
  decide +kernel

theorem step140146 : Forces 13 101 11 [1,4,0,0,7,9,3,0,8,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step140147 : Forces 13 101 11 [1,4,10,0,7,9,3,0,8,6,0,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step217546 : Forces 13 101 12 [1,4,0,10,7,9,3,0,8,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4c928389418420a2c518828c2),(1,p 0x64c5a862d24c941c420c24418820c2),(1,p 0x19316a26420e1c318818c2)] ?_
  decide +kernel

theorem step217547 : Forces 13 101 12 [1,4,11,10,7,9,3,0,8,6,0,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step217548 : Forces 13 101 12 [1,4,0,10,7,9,3,11,8,6,0,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step217549 : Forces 13 101 12 [1,4,0,10,7,9,3,0,8,6,11,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step140148 : Forces 13 101 11 [1,4,0,10,7,9,3,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step217546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217547⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217548⟩, True.intro⟩, True.intro⟩, step217549⟩, True.intro⟩
  decide +kernel

theorem step140149 : Forces 13 101 11 [1,4,0,0,7,9,3,10,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step140150 : Forces 13 101 11 [1,4,0,0,7,9,3,0,8,6,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step79648 : Forces 13 101 10 [1,4,0,0,7,9,3,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step140146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140147⟩, step140148⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140149⟩, True.intro⟩, True.intro⟩, step140150⟩, True.intro⟩
  decide +kernel

theorem step79649 : Forces 13 101 10 [1,4,0,0,7,0,3,9,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step140151 : Forces 13 101 11 [1,4,0,0,7,0,3,0,8,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step140152 : Forces 13 101 11 [1,4,10,0,7,0,3,0,8,6,9,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step140153 : Forces 13 101 11 [1,4,0,10,7,0,3,0,8,6,9,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step140154 : Forces 13 101 11 [1,4,0,0,7,10,3,0,8,6,9,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step140155 : Forces 13 101 11 [1,4,0,0,7,0,3,10,8,6,9,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step79650 : Forces 13 101 10 [1,4,0,0,7,0,3,0,8,6,9,2] [] Required := by
  refine splitGap ?_ step140151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140152⟩, step140153⟩, True.intro⟩, step140154⟩, True.intro⟩, step140155⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37885 : Forces 13 101 9 [1,4,0,0,7,0,3,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step79645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79646⟩, step79647⟩, True.intro⟩, step79648⟩, True.intro⟩, step79649⟩, True.intro⟩, True.intro⟩, step79650⟩, True.intro⟩
  decide +kernel

theorem step79651 : Forces 13 101 10 [1,4,0,0,7,0,3,0,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step79652 : Forces 13 101 10 [1,4,9,0,7,0,3,0,0,6,8,2] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step79653 : Forces 13 101 10 [1,4,0,9,7,0,3,0,0,6,8,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step79654 : Forces 13 101 10 [1,4,0,0,7,9,3,0,0,6,8,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step217550 : Forces 13 101 12 [1,4,0,0,7,0,3,9,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step217551 : Forces 13 101 12 [1,4,11,0,7,0,3,9,0,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step382036 : Forces 13 101 14 [1,4,0,11,7,0,3,9,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step382037 : Forces 13 101 14 [1,4,13,11,7,0,3,9,0,6,8,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step382038 : Forces 13 101 14 [1,4,0,11,7,13,3,9,0,6,8,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step382039 : Forces 13 101 14 [1,4,0,11,7,0,3,9,13,6,8,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step310532 : Forces 13 101 13 [1,4,0,11,7,0,3,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step382036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382037⟩, True.intro⟩, True.intro⟩, step382038⟩, True.intro⟩, True.intro⟩, step382039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217552 : Forces 13 101 12 [1,4,0,11,7,0,3,9,0,6,8,2] [] Required := by
  refine advance 6 8 ?_ step310532
  decide +kernel

theorem step217553 : Forces 13 101 12 [1,4,0,0,7,11,3,9,0,6,8,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step217554 : Forces 13 101 12 [1,4,0,0,7,0,3,9,11,6,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step140156 : Forces 13 101 11 [1,4,0,0,7,0,3,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step217550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217551⟩, step217552⟩, True.intro⟩, step217553⟩, True.intro⟩, True.intro⟩, step217554⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79655 : Forces 13 101 10 [1,4,0,0,7,0,3,9,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step140156
  decide +kernel

theorem step217555 : Forces 13 101 12 [1,4,0,0,7,0,3,0,9,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step217556 : Forces 13 101 12 [1,4,11,0,7,0,3,0,9,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step310533 : Forces 13 101 13 [1,4,0,11,7,0,3,0,9,6,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step310534 : Forces 13 101 13 [1,4,12,11,7,0,3,0,9,6,8,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step310535 : Forces 13 101 13 [1,4,0,11,7,12,3,0,9,6,8,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step310536 : Forces 13 101 13 [1,4,0,11,7,0,3,12,9,6,8,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step217557 : Forces 13 101 12 [1,4,0,11,7,0,3,0,9,6,8,2] [] Required := by
  refine splitGap ?_ step310533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310534⟩, True.intro⟩, True.intro⟩, step310535⟩, True.intro⟩, step310536⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217558 : Forces 13 101 12 [1,4,0,0,7,11,3,0,9,6,8,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step217559 : Forces 13 101 12 [1,4,0,0,7,0,3,11,9,6,8,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step140157 : Forces 13 101 11 [1,4,0,0,7,0,3,0,9,6,8,2] [] Required := by
  refine splitGap ?_ step217555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217556⟩, step217557⟩, True.intro⟩, step217558⟩, True.intro⟩, step217559⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79656 : Forces 13 101 10 [1,4,0,0,7,0,3,0,9,6,8,2] [] Required := by
  refine advance 10 12 ?_ step140157
  decide +kernel

theorem step37886 : Forces 13 101 9 [1,4,0,0,7,0,3,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step79651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79652⟩, step79653⟩, True.intro⟩, step79654⟩, True.intro⟩, step79655⟩, step79656⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16957 : Forces 13 101 8 [1,4,0,0,7,0,3,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step37880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37881⟩, step37882⟩, True.intro⟩, step37883⟩, True.intro⟩, step37884⟩, step37885⟩, True.intro⟩, step37886⟩, True.intro⟩
  decide +kernel

theorem step37887 : Forces 13 101 9 [1,4,0,0,0,7,3,0,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step79657 : Forces 13 101 10 [1,4,8,0,0,7,3,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062278a41852082902),(1,p 0x64c5a8ca64a0e21061e68841842082102),(1,p 0x3262d44d321071a2908)] ?_
  decide +kernel

theorem step79658 : Forces 13 101 10 [1,4,8,9,0,7,3,0,0,6,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a8ca64a0e21061e3148),(1,p 0x64c5a8aa64a0e21061e3148)] ?_
  decide +kernel

theorem step79659 : Forces 13 101 10 [1,4,8,0,9,7,3,0,0,6,0,2] [] Required := by
  refine priced 10002 [(123,p 0x3262d4655290712830841478e41872083902),(494,p 0x3262d4655290712830841478a41852082902),(124,p 0x3262d4653250710830841478a41852082902),(1852,p 0xc96b51544841c2108)] ?_
  decide +kernel

theorem step79660 : Forces 13 101 10 [1,4,8,0,0,7,3,9,0,6,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step217560 : Forces 13 101 12 [1,4,8,0,0,7,3,0,9,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e25062278a41852082902),(1,p 0x3262d43169264a0e21061e68841842082102),(1,p 0xc98b51321071a2908)] ?_
  decide +kernel

theorem step217561 : Forces 13 101 12 [1,4,8,11,0,7,3,0,9,6,0,2] [] Required := by
  refine priced 40 [(1,p 0x19316a18b49529071483111ca40c51852882942),(5,p 0x3262d43169264a0e21061e3148),(1,p 0x19316a264a0e21061e2948)] ?_
  decide +kernel

theorem step420992 : Forces 13 101 15 [1,4,8,0,11,7,3,0,9,6,0,2] [14] Required := by
  refine priced 18 [(1,p 0x19316a18b499250712830841478a41852082902),(1,p 0xc98b50c5a4992838841868841842082102),(1,p 0x3262d44c841c2908)] ?_
  decide +kernel

theorem step420993 : Forces 13 101 15 [1,4,8,14,11,7,3,0,9,6,0,2] [] Required := by
  refine priced 8 [(1,p 0x64c5a862d254a41c4a0c)] ?_
  decide +kernel

theorem step420994 : Forces 13 101 15 [1,4,8,0,11,7,3,14,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a078a41852082902),(1,p 0xc98b50c5a468841842082102),(1,p 0x64c5a82908)] ?_
  decide +kernel

theorem step420995 : Forces 13 101 15 [1,4,8,0,11,7,3,0,9,6,14,2] [] Required := by
  refine priced 4 [(1,p 0x112107162106),(1,p 0x44841c2108)] ?_
  decide +kernel

theorem step382040 : Forces 13 101 14 [1,4,8,0,11,7,3,0,9,6,0,2] [] Required := by
  refine splitGap ?_ step420992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step420993⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420994⟩, True.intro⟩, True.intro⟩, step420995⟩, True.intro⟩
  decide +kernel

theorem step310537 : Forces 13 101 13 [1,4,8,0,11,7,3,0,9,6,0,2] [] Required := by
  refine advance 0 3 ?_ step382040
  decide +kernel

theorem step217562 : Forces 13 101 12 [1,4,8,0,11,7,3,0,9,6,0,2] [] Required := by
  refine advance 1 3 ?_ step310537
  decide +kernel

theorem step217563 : Forces 13 101 12 [1,4,8,0,0,7,3,11,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682278a41852082902),(1,p 0x3262d431691e68841842082102),(1,p 0x19316a1a2908)] ?_
  decide +kernel

theorem step217564 : Forces 13 101 12 [1,4,8,0,0,7,3,0,9,6,11,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step140158 : Forces 13 101 11 [1,4,8,0,0,7,3,0,9,6,0,2] [] Required := by
  refine splitGap ?_ step217560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step217561⟩, step217562⟩, True.intro⟩, True.intro⟩, step217563⟩, True.intro⟩, True.intro⟩, step217564⟩, True.intro⟩
  decide +kernel

theorem step79661 : Forces 13 101 10 [1,4,8,0,0,7,3,0,9,6,0,2] [] Required := by
  refine advance 5 7 ?_ step140158
  decide +kernel

theorem step79662 : Forces 13 101 10 [1,4,8,0,0,7,3,0,0,6,9,2] [] Required := by
  refine priced 4 [(1,p 0x2a89083884186922106),(1,p 0x4c84206922106)] ?_
  decide +kernel

theorem step37888 : Forces 13 101 9 [1,4,8,0,0,7,3,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step79657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step79658⟩, step79659⟩, True.intro⟩, True.intro⟩, step79660⟩, step79661⟩, True.intro⟩, step79662⟩, True.intro⟩
  decide +kernel

theorem step79663 : Forces 13 101 10 [1,4,0,8,0,7,3,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step79664 : Forces 13 101 10 [1,4,9,8,0,7,3,0,0,6,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a8ca64a0e21061e3148),(1,p 0x64c5a8aa64a0e21061e3148)] ?_
  decide +kernel

theorem step217565 : Forces 13 101 12 [1,4,0,8,9,7,3,0,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step217566 : Forces 13 101 12 [1,4,11,8,9,7,3,0,0,6,0,2] [] Required := by
  refine collision 2 4 4 7 19 ?_
  decide +kernel

theorem step217567 : Forces 13 101 12 [1,4,0,8,9,7,3,11,0,6,0,2] [] Required := by
  refine priced 10002 [(417,p 0x19316a326250312718930a494524844818840c2),(277,p 0x3262d454a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step217568 : Forces 13 101 12 [1,4,0,8,9,7,3,0,11,6,0,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step217569 : Forces 13 101 12 [1,4,0,8,9,7,3,0,0,6,11,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step140159 : Forces 13 101 11 [1,4,0,8,9,7,3,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step217565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217566⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217567⟩, step217568⟩, True.intro⟩, step217569⟩, True.intro⟩
  decide +kernel

theorem step79665 : Forces 13 101 10 [1,4,0,8,9,7,3,0,0,6,0,2] [] Required := by
  refine advance 5 7 ?_ step140159
  decide +kernel

theorem step217570 : Forces 13 101 12 [1,4,0,8,0,7,3,9,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step217571 : Forces 13 101 12 [1,4,11,8,0,7,3,9,0,6,0,2] [] Required := by
  refine collision 2 4 5 8 19 ?_
  decide +kernel

theorem step217572 : Forces 13 101 12 [1,4,0,8,11,7,3,9,0,6,0,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step217573 : Forces 13 101 12 [1,4,0,8,0,7,3,9,11,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step217574 : Forces 13 101 12 [1,4,0,8,0,7,3,9,0,6,11,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step140160 : Forces 13 101 11 [1,4,0,8,0,7,3,9,0,6,0,2] [] Required := by
  refine splitGap ?_ step217570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217571⟩, True.intro⟩, step217572⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217573⟩, True.intro⟩, step217574⟩, True.intro⟩
  decide +kernel

theorem step79666 : Forces 13 101 10 [1,4,0,8,0,7,3,9,0,6,0,2] [] Required := by
  refine advance 5 7 ?_ step140160
  decide +kernel

theorem step79667 : Forces 13 101 10 [1,4,0,8,0,7,3,0,9,6,0,2] [] Required := by
  refine priced 10003 [(556,p 0x3262d431692a520e25061e394824418820c2),(1111,p 0x3262d43169264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step310538 : Forces 13 101 13 [1,4,0,8,0,7,3,0,0,6,9,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step310539 : Forces 13 101 13 [1,4,12,8,0,7,3,0,0,6,9,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step382041 : Forces 13 101 14 [1,4,0,8,12,7,3,0,0,6,9,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step382042 : Forces 13 101 14 [1,4,13,8,12,7,3,0,0,6,9,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step420996 : Forces 13 101 15 [1,4,0,8,12,7,3,13,0,6,9,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step420997 : Forces 13 101 15 [1,4,14,8,12,7,3,13,0,6,9,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step420998 : Forces 13 101 15 [1,4,0,8,12,7,3,13,14,6,9,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step382043 : Forces 13 101 14 [1,4,0,8,12,7,3,13,0,6,9,2] [] Required := by
  refine splitGap ?_ step420996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step420997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step420998⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382044 : Forces 13 101 14 [1,4,0,8,12,7,3,0,13,6,9,2] [] Required := by
  refine collision 3 7 8 12 30 ?_
  decide +kernel

theorem step310540 : Forces 13 101 13 [1,4,0,8,12,7,3,0,0,6,9,2] [] Required := by
  refine splitGap ?_ step382041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382042⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382043⟩, step382044⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310541 : Forces 13 101 13 [1,4,0,8,0,7,3,12,0,6,9,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step382045 : Forces 13 101 14 [1,4,0,8,0,7,3,0,12,6,9,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step382046 : Forces 13 101 14 [1,4,13,8,0,7,3,0,12,6,9,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step420999 : Forces 13 101 15 [1,4,0,8,13,7,3,0,12,6,9,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step421000 : Forces 13 101 15 [1,4,14,8,13,7,3,0,12,6,9,2] [] Required := by
  refine collision 0 4 8 11 27 ?_
  decide +kernel

theorem step421001 : Forces 13 101 15 [1,4,0,8,13,7,3,14,12,6,9,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step382047 : Forces 13 101 14 [1,4,0,8,13,7,3,0,12,6,9,2] [] Required := by
  refine splitGap ?_ step420999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421000⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421001⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382048 : Forces 13 101 14 [1,4,0,8,0,7,3,13,12,6,9,2] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step310542 : Forces 13 101 13 [1,4,0,8,0,7,3,0,12,6,9,2] [] Required := by
  refine splitGap ?_ step382045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382046⟩, True.intro⟩, step382047⟩, True.intro⟩, True.intro⟩, step382048⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step217575 : Forces 13 101 12 [1,4,0,8,0,7,3,0,0,6,9,2] [] Required := by
  refine splitGap ?_ step310538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310539⟩, True.intro⟩, step310540⟩, True.intro⟩, True.intro⟩, step310541⟩, step310542⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140161 : Forces 13 101 11 [1,4,0,8,0,7,3,0,0,6,9,2] [] Required := by
  refine advance 10 12 ?_ step217575
  decide +kernel

theorem step79668 : Forces 13 101 10 [1,4,0,8,0,7,3,0,0,6,9,2] [] Required := by
  refine advance 5 7 ?_ step140161
  decide +kernel

theorem step37889 : Forces 13 101 9 [1,4,0,8,0,7,3,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step79663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79664⟩, True.intro⟩, step79665⟩, True.intro⟩, True.intro⟩, step79666⟩, step79667⟩, True.intro⟩, step79668⟩, True.intro⟩
  decide +kernel

theorem step79669 : Forces 13 101 10 [1,4,0,0,8,7,3,0,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e250610828f2c518828c2),(1,p 0x3262d4653250710830d24418820c2),(1,p 0x19316a26990838b1c318818c2)] ?_
  decide +kernel

theorem step79670 : Forces 13 101 10 [1,4,9,0,8,7,3,0,0,6,0,2] [] Required := by
  refine priced 10002 [(123,p 0x3262d4655290712830841478e41872083902),(494,p 0x3262d4655290712830841478a41852082902),(124,p 0x3262d4653250710830841478a41852082902),(1852,p 0xc96b51544841c2108)] ?_
  decide +kernel

theorem step79671 : Forces 13 101 10 [1,4,0,9,8,7,3,0,0,6,0,2] [] Required := by
  refine priced 40 [(2,p 0x3262d4659310714830941442083c718838c2),(3,p 0x64c5a8aa2420e1c318818c2),(1,p 0xc98b51544841c18c6),(2,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step79672 : Forces 13 101 10 [1,4,0,0,8,7,3,9,0,6,0,2] [] Required := by
  refine priced 10000 [(357,p 0x3262d464c4a0624e31261492913c718838c2),(238,p 0x64c5a8c94940f24318818c2),(238,p 0x19316a14948f24318818c2),(238,p 0x19316a14948d24318818c2),(596,p 0x19316a1494891c318818c2)] ?_
  decide +kernel

theorem step79673 : Forces 13 101 10 [1,4,0,0,8,7,3,0,9,6,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step79674 : Forces 13 101 10 [1,4,0,0,8,7,3,0,0,6,9,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step37890 : Forces 13 101 9 [1,4,0,0,8,7,3,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step79669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79670⟩, step79671⟩, True.intro⟩, True.intro⟩, True.intro⟩, step79672⟩, step79673⟩, True.intro⟩, step79674⟩, True.intro⟩
  decide +kernel

theorem step79675 : Forces 13 101 10 [1,4,0,0,0,7,3,8,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step79676 : Forces 13 101 10 [1,4,9,0,0,7,3,8,0,6,0,2] [] Required := by
  refine priced 10008 [(74,p 0x3262d464c4a0624e31262a89041882084102),(220,p 0x3262d454a4a0524e25262258841842082102),(956,p 0x19316a2a4a5025271e58841842082102),(147,p 0xc98b51525281e58841842082102),(956,p 0x3262d45494a07922106)] ?_
  decide +kernel

theorem step310543 : Forces 13 101 13 [1,4,0,9,0,7,3,8,0,6,0,2] [12] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step310544 : Forces 13 101 13 [1,4,12,9,0,7,3,8,0,6,0,2] [] Required := by
  refine priced 5 [(1,p 0x19316a2a525025271e3148)] ?_
  decide +kernel

theorem step310545 : Forces 13 101 13 [1,4,0,9,12,7,3,8,0,6,0,2] [] Required := by
  refine priced 42 [(2,p 0x19316a326250312718930a4944a4844818840c2),(1,p 0x3262d45494a04a4e24418820c2)] ?_
  decide +kernel

theorem step310546 : Forces 13 101 13 [1,4,0,9,0,7,3,8,12,6,0,2] [] Required := by
  refine collision 5 8 8 10 18 ?_
  decide +kernel

theorem step310547 : Forces 13 101 13 [1,4,0,9,0,7,3,8,0,6,12,2] [] Required := by
  refine collision 5 8 9 11 18 ?_
  decide +kernel

theorem step217576 : Forces 13 101 12 [1,4,0,9,0,7,3,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step310543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310544⟩, True.intro⟩, step310545⟩, True.intro⟩, True.intro⟩, True.intro⟩, step310546⟩, True.intro⟩, step310547⟩, True.intro⟩
  decide +kernel

theorem step140162 : Forces 13 101 11 [1,4,0,9,0,7,3,8,0,6,0,2] [] Required := by
  refine advance 6 8 ?_ step217576
  decide +kernel

theorem step79677 : Forces 13 101 10 [1,4,0,9,0,7,3,8,0,6,0,2] [] Required := by
  refine advance 5 7 ?_ step140162
  decide +kernel

theorem step79678 : Forces 13 101 10 [1,4,0,0,9,7,3,8,0,6,0,2] [] Required := by
  refine priced 10000 [(357,p 0x3262d464c4a0624e31261492913c718838c2),(238,p 0x64c5a8c94940f24318818c2),(238,p 0x19316a14948f24318818c2),(238,p 0x19316a14948d24318818c2),(596,p 0x19316a1494891c318818c2)] ?_
  decide +kernel

theorem step79679 : Forces 13 101 10 [1,4,0,0,0,7,3,8,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step79680 : Forces 13 101 10 [1,4,0,0,0,7,3,8,0,6,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step37891 : Forces 13 101 9 [1,4,0,0,0,7,3,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step79675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79676⟩, step79677⟩, step79678⟩, True.intro⟩, True.intro⟩, True.intro⟩, step79679⟩, True.intro⟩, step79680⟩, True.intro⟩
  decide +kernel

theorem step79681 : Forces 13 101 10 [1,4,0,0,0,7,3,0,8,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step79682 : Forces 13 101 10 [1,4,9,0,0,7,3,0,8,6,0,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step79683 : Forces 13 101 10 [1,4,0,9,0,7,3,0,8,6,0,2] [] Required := by
  refine priced 10003 [(556,p 0x3262d431692a520e25061e394824418820c2),(1111,p 0x3262d43169264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step217577 : Forces 13 101 12 [1,4,0,0,9,7,3,0,8,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step217578 : Forces 13 101 12 [1,4,11,0,9,7,3,0,8,6,0,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step217579 : Forces 13 101 12 [1,4,0,11,9,7,3,0,8,6,0,2] [] Required := by
  refine priced 6 [(1,p 0x64c5a862d254941c420c24418820c2)] ?_
  decide +kernel

theorem step217580 : Forces 13 101 12 [1,4,0,0,9,7,3,11,8,6,0,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step217581 : Forces 13 101 12 [1,4,0,0,9,7,3,0,8,6,11,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step140163 : Forces 13 101 11 [1,4,0,0,9,7,3,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step217577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step217578⟩, step217579⟩, True.intro⟩, True.intro⟩, True.intro⟩, step217580⟩, True.intro⟩, True.intro⟩, step217581⟩, True.intro⟩
  decide +kernel

theorem step79684 : Forces 13 101 10 [1,4,0,0,9,7,3,0,8,6,0,2] [] Required := by
  refine advance 5 7 ?_ step140163
  decide +kernel

theorem step79685 : Forces 13 101 10 [1,4,0,0,0,7,3,9,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step310548 : Forces 13 101 13 [1,4,0,0,0,7,3,0,8,6,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step310549 : Forces 13 101 13 [1,4,12,0,0,7,3,0,8,6,9,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step382049 : Forces 13 101 14 [1,4,0,12,0,7,3,0,8,6,9,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step382050 : Forces 13 101 14 [1,4,13,12,0,7,3,0,8,6,9,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step382051 : Forces 13 101 14 [1,4,0,12,13,7,3,0,8,6,9,2] [] Required := by
  refine collision 3 5 8 12 25 ?_
  decide +kernel

theorem step382052 : Forces 13 101 14 [1,4,0,12,0,7,3,13,8,6,9,2] [] Required := by
  refine collision 5 8 8 11 23 ?_
  decide +kernel

theorem step310550 : Forces 13 101 13 [1,4,0,12,0,7,3,0,8,6,9,2] [] Required := by
  refine splitGap ?_ step382049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382050⟩, True.intro⟩, step382051⟩, True.intro⟩, True.intro⟩, step382052⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step310551 : Forces 13 101 13 [1,4,0,0,12,7,3,0,8,6,9,2] [] Required := by
  refine priced 3 [(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step310552 : Forces 13 101 13 [1,4,0,0,0,7,3,12,8,6,9,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step217582 : Forces 13 101 12 [1,4,0,0,0,7,3,0,8,6,9,2] [] Required := by
  refine splitGap ?_ step310548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step310549⟩, step310550⟩, step310551⟩, True.intro⟩, True.intro⟩, step310552⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140164 : Forces 13 101 11 [1,4,0,0,0,7,3,0,8,6,9,2] [] Required := by
  refine advance 10 12 ?_ step217582
  decide +kernel

theorem step79686 : Forces 13 101 10 [1,4,0,0,0,7,3,0,8,6,9,2] [] Required := by
  refine advance 5 7 ?_ step140164
  decide +kernel

theorem step37892 : Forces 13 101 9 [1,4,0,0,0,7,3,0,8,6,0,2] [] Required := by
  refine splitGap ?_ step79681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79682⟩, step79683⟩, step79684⟩, True.intro⟩, True.intro⟩, step79685⟩, True.intro⟩, True.intro⟩, step79686⟩, True.intro⟩
  decide +kernel

theorem step37893 : Forces 13 101 9 [1,4,0,0,0,7,3,0,0,6,8,2] [] Required := by
  refine collision 5 7 10 12 10 ?_
  decide +kernel

theorem step16958 : Forces 13 101 8 [1,4,0,0,0,7,3,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step37887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37888⟩, step37889⟩, step37890⟩, True.intro⟩, True.intro⟩, step37891⟩, step37892⟩, True.intro⟩, step37893⟩, True.intro⟩
  decide +kernel

end Pure13L101
