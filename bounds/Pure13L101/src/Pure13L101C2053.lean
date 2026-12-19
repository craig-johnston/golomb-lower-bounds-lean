import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20745 : Forces 13 101 8 [4,1,0,0,0,0,3,0,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a32c92839344f2c518828c2),(1,p 0x19316a3299283913cd24418820c2),(1,p 0x19316a26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step20746 : Forces 13 101 8 [4,1,7,0,0,0,3,0,0,6,0,2] [] Required := by
  refine priced 10001 [(667,p 0xc98b51954a41c8a268a41852082902),(333,p 0xc98b51954941c89e58841842082102),(333,p 0xc98b5154c841c89e58841842082102),(667,p 0xc98b51544841c79a2108)] ?_
  decide +kernel

theorem step47534 : Forces 13 101 9 [4,1,0,7,0,0,3,0,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step47535 : Forces 13 101 9 [4,1,8,7,0,0,3,0,0,6,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb25a0e55320a41051862883142),(104,p 0x64c5a8cb25a0e5531ca40e51862883142),(48,p 0x64c5a8cb25a0e5511ca40e51862883142),(19,p 0x64c5a8cb25a0e4511ca40e51852882942),(200,p 0x64c5a8cb25a0e45118a40c51852882942),(200,p 0x64c5a8cb2520e45118a40c51852882942),(19,p 0x64c5a8cae520e45118a40c51852882942),(19,p 0x64c5a8cae420e44f18a40a51852882942),(57,p 0x19316a32b9083913c52902946),(38,p 0x19316a32a9083913c52902946),(19,p 0x19316a2aa9083913452902946),(915,p 0x3262d455121071e314a)] ?_
  decide +kernel

theorem step47536 : Forces 13 101 9 [4,1,0,7,8,0,3,0,0,6,0,2] [] Required := by
  refine priced 10000 [(278,p 0x64c5a8cb2520e4c831441882c518828c2),(833,p 0x64c5a8caa520e44831439882c518828c2),(278,p 0x18b5894a4318c),(278,p 0xc5ac318c)] ?_
  decide +kernel

theorem step47537 : Forces 13 101 9 [4,1,0,7,0,8,3,0,0,6,0,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5a8caa4a0e21061e394824418820c2),(834,p 0x64c5a8ba64a0e21061e394824418820c2),(416,p 0x316b22420e)] ?_
  decide +kernel

theorem step97434 : Forces 13 101 10 [4,1,0,7,0,0,3,8,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step97435 : Forces 13 101 10 [4,1,9,7,0,0,3,8,0,6,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b51925281293913c52902946),(1,p 0xc98b51525281293913c52902946)] ?_
  decide +kernel

theorem step97436 : Forces 13 101 10 [4,1,0,7,9,0,3,8,0,6,0,2] [] Required := by
  refine priced 10001 [(556,p 0x3262d464c4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a04a4e44831439882c518828c2),(2222,p 0x5ad6)] ?_
  decide +kernel

theorem step97437 : Forces 13 101 10 [4,1,0,7,0,9,3,8,0,6,0,2] [] Required := by
  refine priced 10000 [(179,p 0x3262d464a4a0524e25262241482c518820c2),(535,p 0x3262d464a4a0524e252622394824418820c2),(893,p 0x19316a2a4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step97438 : Forces 13 101 10 [4,1,0,7,0,0,3,8,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step97439 : Forces 13 101 10 [4,1,0,7,0,0,3,8,0,6,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step47538 : Forces 13 101 9 [4,1,0,7,0,0,3,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step97434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97435⟩, True.intro⟩, step97436⟩, step97437⟩, True.intro⟩, True.intro⟩, step97438⟩, True.intro⟩, step97439⟩, True.intro⟩
  decide +kernel

theorem step47539 : Forces 13 101 9 [4,1,0,7,0,0,3,0,8,6,0,2] [] Required := by
  refine priced 9999 [(345,p 0x64c5a862d264a41c99e39482c518828c2),(345,p 0x64c5a862d254a41c89e39482c518820c2),(689,p 0x64c5a862d254941c89e394824418820c2)] ?_
  decide +kernel

theorem step97440 : Forces 13 101 10 [4,1,0,7,0,0,3,0,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step97441 : Forces 13 101 10 [4,1,9,7,0,0,3,0,0,6,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step97442 : Forces 13 101 10 [4,1,0,7,9,0,3,0,0,6,8,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step250109 : Forces 13 101 12 [4,1,0,7,0,9,3,0,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step250110 : Forces 13 101 12 [4,1,11,7,0,9,3,0,0,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step250111 : Forces 13 101 12 [4,1,0,7,11,9,3,0,0,6,8,2] [] Required := by
  refine priced 10002 [(1667,p 0x194c941c420c24418820c2),(1666,p 0x4210)] ?_
  decide +kernel

theorem step250112 : Forces 13 101 12 [4,1,0,7,0,9,3,11,0,6,8,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step250113 : Forces 13 101 12 [4,1,0,7,0,9,3,0,11,6,8,2] [] Required := by
  refine priced 10002 [(333,p 0x2e520e250622394824418820c2),(1334,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step163329 : Forces 13 101 11 [4,1,0,7,0,9,3,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step250109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250110⟩, True.intro⟩, step250111⟩, True.intro⟩, True.intro⟩, step250112⟩, step250113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97443 : Forces 13 101 10 [4,1,0,7,0,9,3,0,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step163329
  decide +kernel

theorem step250114 : Forces 13 101 12 [4,1,0,7,0,0,3,9,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step250115 : Forces 13 101 12 [4,1,11,7,0,0,3,9,0,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step402899 : Forces 13 101 14 [4,1,0,7,11,0,3,9,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step402900 : Forces 13 101 14 [4,1,13,7,11,0,3,9,0,6,8,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step402901 : Forces 13 101 14 [4,1,0,7,11,13,3,9,0,6,8,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step402902 : Forces 13 101 14 [4,1,0,7,11,0,3,9,13,6,8,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step347089 : Forces 13 101 13 [4,1,0,7,11,0,3,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step402899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402900⟩, True.intro⟩, True.intro⟩, step402901⟩, True.intro⟩, True.intro⟩, step402902⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250116 : Forces 13 101 12 [4,1,0,7,11,0,3,9,0,6,8,2] [] Required := by
  refine advance 6 8 ?_ step347089
  decide +kernel

theorem step250117 : Forces 13 101 12 [4,1,0,7,0,11,3,9,0,6,8,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step250118 : Forces 13 101 12 [4,1,0,7,0,0,3,9,11,6,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step163330 : Forces 13 101 11 [4,1,0,7,0,0,3,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step250114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250115⟩, True.intro⟩, step250116⟩, step250117⟩, True.intro⟩, True.intro⟩, step250118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97444 : Forces 13 101 10 [4,1,0,7,0,0,3,9,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step163330
  decide +kernel

theorem step97445 : Forces 13 101 10 [4,1,0,7,0,0,3,0,9,6,8,2] [] Required := by
  refine priced 33 [(1,p 0x64c41c9a239482c518828c2),(4,p 0x4c941c89e314824418820c2),(3,p 0x294a)] ?_
  decide +kernel

theorem step47540 : Forces 13 101 9 [4,1,0,7,0,0,3,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step97440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97441⟩, True.intro⟩, step97442⟩, step97443⟩, True.intro⟩, step97444⟩, step97445⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20747 : Forces 13 101 8 [4,1,0,7,0,0,3,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step47534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47535⟩, True.intro⟩, step47536⟩, step47537⟩, True.intro⟩, step47538⟩, step47539⟩, True.intro⟩, step47540⟩, True.intro⟩
  decide +kernel

theorem step47541 : Forces 13 101 9 [4,1,0,0,7,0,3,0,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step47542 : Forces 13 101 9 [4,1,8,0,7,0,3,0,0,6,0,2] [] Required := by
  refine priced 10003 [(1053,p 0x64c5a8caa520e44831468a41852082902),(526,p 0x64c5a8aa2420e3c73142108),(526,p 0x62d64c8420318c)] ?_
  decide +kernel

theorem step47543 : Forces 13 101 9 [4,1,0,8,7,0,3,0,0,6,0,2] [] Required := by
  refine priced 10000 [(278,p 0x64c5a8cb2520e4c831441882c518828c2),(833,p 0x64c5a8caa520e44831439882c518828c2),(278,p 0x18b5894a4318c),(278,p 0xc5ac318c)] ?_
  decide +kernel

theorem step47544 : Forces 13 101 9 [4,1,0,0,7,8,3,0,0,6,0,2] [] Required := by
  refine priced 9998 [(256,p 0x64c5a8cb2620e2d061482913c718838c2),(257,p 0x64c5a8caa4a0e210610828f24418820c2),(256,p 0x3262d4655250710830f24418820c2),(1026,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step97446 : Forces 13 101 10 [4,1,0,0,7,0,3,8,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step97447 : Forces 13 101 10 [4,1,9,0,7,0,3,8,0,6,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d464a4a0524e44831468a41852082902),(1,p 0x3262d454a4a04a4e44831458a41852082102),(3,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step97448 : Forces 13 101 10 [4,1,0,9,7,0,3,8,0,6,0,2] [] Required := by
  refine priced 10001 [(556,p 0x3262d464c4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a04a4e44831439882c518828c2),(2222,p 0x5ad6)] ?_
  decide +kernel

theorem step97449 : Forces 13 101 10 [4,1,0,0,7,9,3,8,0,6,0,2] [] Required := by
  refine priced 10005 [(385,p 0x3262d464c4a0624e29261492913c718830c2),(769,p 0x64c5a8a92940d1c318818c2),(769,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step97450 : Forces 13 101 10 [4,1,0,0,7,0,3,8,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step97451 : Forces 13 101 10 [4,1,0,0,7,0,3,8,0,6,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step47545 : Forces 13 101 9 [4,1,0,0,7,0,3,8,0,6,0,2] [] Required := by
  refine splitGap ?_ step97446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97447⟩, step97448⟩, True.intro⟩, step97449⟩, True.intro⟩, True.intro⟩, step97450⟩, True.intro⟩, step97451⟩, True.intro⟩
  decide +kernel

theorem step47546 : Forces 13 101 9 [4,1,0,0,7,0,3,0,8,6,0,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5a862d254a41c890628f2c518828c2),(834,p 0x64c5a862d24c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step97452 : Forces 13 101 10 [4,1,0,0,7,0,3,0,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step97453 : Forces 13 101 10 [4,1,9,0,7,0,3,0,0,6,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step97454 : Forces 13 101 10 [4,1,0,9,7,0,3,0,0,6,8,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step97455 : Forces 13 101 10 [4,1,0,0,7,9,3,0,0,6,8,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step250119 : Forces 13 101 12 [4,1,0,0,7,0,3,9,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step250120 : Forces 13 101 12 [4,1,11,0,7,0,3,9,0,6,8,2] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step402903 : Forces 13 101 14 [4,1,0,11,7,0,3,9,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step402904 : Forces 13 101 14 [4,1,13,11,7,0,3,9,0,6,8,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step402905 : Forces 13 101 14 [4,1,0,11,7,13,3,9,0,6,8,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step402906 : Forces 13 101 14 [4,1,0,11,7,0,3,9,13,6,8,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step347090 : Forces 13 101 13 [4,1,0,11,7,0,3,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step402903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402904⟩, True.intro⟩, True.intro⟩, step402905⟩, True.intro⟩, True.intro⟩, step402906⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250121 : Forces 13 101 12 [4,1,0,11,7,0,3,9,0,6,8,2] [] Required := by
  refine advance 6 8 ?_ step347090
  decide +kernel

theorem step250122 : Forces 13 101 12 [4,1,0,0,7,11,3,9,0,6,8,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step250123 : Forces 13 101 12 [4,1,0,0,7,0,3,9,11,6,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step163331 : Forces 13 101 11 [4,1,0,0,7,0,3,9,0,6,8,2] [] Required := by
  refine splitGap ?_ step250119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250120⟩, step250121⟩, True.intro⟩, step250122⟩, True.intro⟩, True.intro⟩, step250123⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97456 : Forces 13 101 10 [4,1,0,0,7,0,3,9,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step163331
  decide +kernel

theorem step97457 : Forces 13 101 10 [4,1,0,0,7,0,3,0,9,6,8,2] [] Required := by
  refine priced 11 [(1,p 0x54a41c88e628f2c518820c2),(1,p 0x4c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step47547 : Forces 13 101 9 [4,1,0,0,7,0,3,0,0,6,8,2] [] Required := by
  refine splitGap ?_ step97452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97453⟩, step97454⟩, True.intro⟩, step97455⟩, True.intro⟩, step97456⟩, step97457⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20748 : Forces 13 101 8 [4,1,0,0,7,0,3,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step47541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47542⟩, step47543⟩, True.intro⟩, step47544⟩, True.intro⟩, step47545⟩, step47546⟩, True.intro⟩, step47547⟩, True.intro⟩
  decide +kernel

theorem step20749 : Forces 13 101 8 [4,1,0,0,0,7,3,0,0,6,0,2] [] Required := by
  refine priced 9999 [(357,p 0xc98b51954a41c4a0c44f24418820c2),(714,p 0xc98b51954941c420c3cf24418820c2),(447,p 0xc98b51544841c420c3cb24418818c2),(268,p 0xc98b51544841c420c3cb1c318818c2),(178,p 0x64c5a8aa2420e3491c318818c2)] ?_
  decide +kernel

theorem step47548 : Forces 13 101 9 [4,1,0,0,0,0,3,7,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step47549 : Forces 13 101 9 [4,1,8,0,0,0,3,7,0,6,0,2] [] Required := by
  refine priced 16 [(3,p 0x64c5a8a94940949c89e58841842082102),(1,p 0xc98b5094a46962108)] ?_
  decide +kernel

theorem step97458 : Forces 13 101 10 [4,1,0,8,0,0,3,7,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step97459 : Forces 13 101 10 [4,1,9,8,0,0,3,7,0,6,0,2] [] Required := by
  refine collision 1 3 6 8 10 ?_
  decide +kernel

theorem step97460 : Forces 13 101 10 [4,1,0,8,9,0,3,7,0,6,0,2] [] Required := by
  refine priced 10001 [(556,p 0x3262d464c4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a04a4e44831439882c518828c2),(2222,p 0x5ad6)] ?_
  decide +kernel

theorem step97461 : Forces 13 101 10 [4,1,0,8,0,9,3,7,0,6,0,2] [] Required := by
  refine priced 9996 [(333,p 0x3262d464c4a0624e292626414834618830c2),(1000,p 0x19316a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step97462 : Forces 13 101 10 [4,1,0,8,0,0,3,7,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step347091 : Forces 13 101 13 [4,1,0,8,0,0,3,7,0,6,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step347092 : Forces 13 101 13 [4,1,12,8,0,0,3,7,0,6,9,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step402907 : Forces 13 101 14 [4,1,0,8,12,0,3,7,0,6,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step402908 : Forces 13 101 14 [4,1,13,8,12,0,3,7,0,6,9,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e4483143988),(2,p 0x318c)] ?_
  decide +kernel

theorem step431592 : Forces 13 101 15 [4,1,0,8,12,13,3,7,0,6,9,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431593 : Forces 13 101 15 [4,1,14,8,12,13,3,7,0,6,9,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step431594 : Forces 13 101 15 [4,1,0,8,12,13,3,7,14,6,9,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step402909 : Forces 13 101 14 [4,1,0,8,12,13,3,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step431592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431593⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431594⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402910 : Forces 13 101 14 [4,1,0,8,12,0,3,7,13,6,9,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step347093 : Forces 13 101 13 [4,1,0,8,12,0,3,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step402907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402908⟩, True.intro⟩, True.intro⟩, step402909⟩, True.intro⟩, True.intro⟩, step402910⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347094 : Forces 13 101 13 [4,1,0,8,0,12,3,7,0,6,9,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step347095 : Forces 13 101 13 [4,1,0,8,0,0,3,7,12,6,9,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step250124 : Forces 13 101 12 [4,1,0,8,0,0,3,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step347091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347092⟩, True.intro⟩, step347093⟩, step347094⟩, True.intro⟩, True.intro⟩, step347095⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163332 : Forces 13 101 11 [4,1,0,8,0,0,3,7,0,6,9,2] [] Required := by
  refine advance 10 12 ?_ step250124
  decide +kernel

theorem step97463 : Forces 13 101 10 [4,1,0,8,0,0,3,7,0,6,9,2] [] Required := by
  refine advance 6 8 ?_ step163332
  decide +kernel

theorem step47550 : Forces 13 101 9 [4,1,0,8,0,0,3,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step97458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97459⟩, True.intro⟩, step97460⟩, step97461⟩, True.intro⟩, True.intro⟩, step97462⟩, True.intro⟩, step97463⟩, True.intro⟩
  decide +kernel

theorem step97464 : Forces 13 101 10 [4,1,0,0,8,0,3,7,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step97465 : Forces 13 101 10 [4,1,9,0,8,0,3,7,0,6,0,2] [] Required := by
  refine collision 1 3 6 8 10 ?_
  decide +kernel

theorem step97466 : Forces 13 101 10 [4,1,0,9,8,0,3,7,0,6,0,2] [] Required := by
  refine priced 10001 [(556,p 0x3262d464c4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a04a4e44831439882c518828c2),(2222,p 0x5ad6)] ?_
  decide +kernel

theorem step97467 : Forces 13 101 10 [4,1,0,0,8,9,3,7,0,6,0,2] [] Required := by
  refine priced 10005 [(385,p 0x3262d464c4a0624e29261492913c718830c2),(769,p 0x64c5a8a92940d1c318818c2),(769,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step97468 : Forces 13 101 10 [4,1,0,0,8,0,3,7,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step347096 : Forces 13 101 13 [4,1,0,0,8,0,3,7,0,6,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step347097 : Forces 13 101 13 [4,1,12,0,8,0,3,7,0,6,9,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step402911 : Forces 13 101 14 [4,1,0,12,8,0,3,7,0,6,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step402912 : Forces 13 101 14 [4,1,13,12,8,0,3,7,0,6,9,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e4483143988),(2,p 0x318c)] ?_
  decide +kernel

theorem step402913 : Forces 13 101 14 [4,1,0,12,8,13,3,7,0,6,9,2] [] Required := by
  refine priced 10003 [(741,p 0xc98940b49c4a4c2c518828c2),(1111,p 0x4a521c318818c2)] ?_
  decide +kernel

theorem step402914 : Forces 13 101 14 [4,1,0,12,8,0,3,7,13,6,9,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step347098 : Forces 13 101 13 [4,1,0,12,8,0,3,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step402911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402912⟩, True.intro⟩, True.intro⟩, step402913⟩, True.intro⟩, True.intro⟩, step402914⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347099 : Forces 13 101 13 [4,1,0,0,8,12,3,7,0,6,9,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step347100 : Forces 13 101 13 [4,1,0,0,8,0,3,7,12,6,9,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step250125 : Forces 13 101 12 [4,1,0,0,8,0,3,7,0,6,9,2] [] Required := by
  refine splitGap ?_ step347096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347097⟩, step347098⟩, True.intro⟩, step347099⟩, True.intro⟩, True.intro⟩, step347100⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163333 : Forces 13 101 11 [4,1,0,0,8,0,3,7,0,6,9,2] [] Required := by
  refine advance 10 12 ?_ step250125
  decide +kernel

theorem step97469 : Forces 13 101 10 [4,1,0,0,8,0,3,7,0,6,9,2] [] Required := by
  refine advance 6 8 ?_ step163333
  decide +kernel

theorem step47551 : Forces 13 101 9 [4,1,0,0,8,0,3,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step97464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97465⟩, step97466⟩, True.intro⟩, step97467⟩, True.intro⟩, True.intro⟩, step97468⟩, True.intro⟩, step97469⟩, True.intro⟩
  decide +kernel

theorem step47552 : Forces 13 101 9 [4,1,0,0,0,8,3,7,0,6,0,2] [] Required := by
  refine priced 9996 [(312,p 0x64c5a8c98940c49c624c4d13c718830c2),(235,p 0x64c5a8c94940949c4a4c44d24418820c2),(703,p 0x19316a2a4a503cb24418818c2),(234,p 0x19316a2a4a503491c318818c2),(547,p 0xc5ac2108)] ?_
  decide +kernel

theorem step47553 : Forces 13 101 9 [4,1,0,0,0,0,3,7,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step47554 : Forces 13 101 9 [4,1,0,0,0,0,3,7,0,6,8,2] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step20750 : Forces 13 101 8 [4,1,0,0,0,0,3,7,0,6,0,2] [] Required := by
  refine splitGap ?_ step47548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47549⟩, step47550⟩, step47551⟩, step47552⟩, True.intro⟩, True.intro⟩, step47553⟩, True.intro⟩, step47554⟩, True.intro⟩
  decide +kernel

theorem step20751 : Forces 13 101 8 [4,1,0,0,0,0,3,0,7,6,0,2] [] Required := by
  refine priced 10002 [(365,p 0xc98b50c5a4a9483913cf2c518828c2),(572,p 0xc98b50c5a4a9483913cf24418820c2),(313,p 0xc98b50c5a4a9483913cb24418820c2),(313,p 0xc98b50c5a4990838f3cb1c318818c2),(156,p 0x64c5a8890838f3c91c318818c2)] ?_
  decide +kernel

theorem step47555 : Forces 13 101 9 [4,1,0,0,0,0,3,0,0,6,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step47556 : Forces 13 101 9 [4,1,8,0,0,0,3,0,0,6,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step163334 : Forces 13 101 11 [4,1,0,8,0,0,3,0,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step163335 : Forces 13 101 11 [4,1,10,8,0,0,3,0,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step250126 : Forces 13 101 12 [4,1,0,8,10,0,3,0,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step250127 : Forces 13 101 12 [4,1,11,8,10,0,3,0,0,6,7,2] [] Required := by
  refine priced 10 [(1,p 0x653250722398a),(1,p 0x553250722398a)] ?_
  decide +kernel

theorem step347101 : Forces 13 101 13 [4,1,0,8,10,11,3,0,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step347102 : Forces 13 101 13 [4,1,12,8,10,11,3,0,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step347103 : Forces 13 101 13 [4,1,0,8,10,11,3,12,0,6,7,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step347104 : Forces 13 101 13 [4,1,0,8,10,11,3,0,12,6,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step250128 : Forces 13 101 12 [4,1,0,8,10,11,3,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step347101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347102⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347103⟩, step347104⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347105 : Forces 13 101 13 [4,1,0,8,10,0,3,11,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step347106 : Forces 13 101 13 [4,1,12,8,10,0,3,11,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step347107 : Forces 13 101 13 [4,1,0,8,10,12,3,11,0,6,7,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step347108 : Forces 13 101 13 [4,1,0,8,10,0,3,11,12,6,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step250129 : Forces 13 101 12 [4,1,0,8,10,0,3,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step347105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347106⟩, True.intro⟩, True.intro⟩, step347107⟩, True.intro⟩, True.intro⟩, step347108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250130 : Forces 13 101 12 [4,1,0,8,10,0,3,0,11,6,7,2] [] Required := by
  refine priced 10003 [(196,p 0x325a0e4c831439882c518828c2),(588,p 0x2a520e44731439882c518820c2),(589,p 0x2a4a0e447314398824418820c2)] ?_
  decide +kernel

theorem step163336 : Forces 13 101 11 [4,1,0,8,10,0,3,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step250126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250127⟩, True.intro⟩, True.intro⟩, step250128⟩, True.intro⟩, step250129⟩, step250130⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163337 : Forces 13 101 11 [4,1,0,8,0,10,3,0,0,6,7,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step163338 : Forces 13 101 11 [4,1,0,8,0,0,3,10,0,6,7,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step163339 : Forces 13 101 11 [4,1,0,8,0,0,3,0,10,6,7,2] [] Required := by
  refine priced 10003 [(476,p 0x64a41c89e39482c518820c2),(238,p 0x54941c89e39482c518820c2),(715,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step97470 : Forces 13 101 10 [4,1,0,8,0,0,3,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step163334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163335⟩, True.intro⟩, step163336⟩, step163337⟩, True.intro⟩, step163338⟩, step163339⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47557 : Forces 13 101 9 [4,1,0,8,0,0,3,0,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step97470
  decide +kernel

theorem step163340 : Forces 13 101 11 [4,1,0,0,8,0,3,0,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step163341 : Forces 13 101 11 [4,1,10,0,8,0,3,0,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step250131 : Forces 13 101 12 [4,1,0,10,8,0,3,0,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step250132 : Forces 13 101 12 [4,1,11,10,8,0,3,0,0,6,7,2] [] Required := by
  refine priced 10 [(1,p 0x653250722398a),(1,p 0x553250722398a)] ?_
  decide +kernel

theorem step250133 : Forces 13 101 12 [4,1,0,10,8,11,3,0,0,6,7,2] [] Required := by
  refine priced 2 [(1,p 0x55121070e18c4)] ?_
  decide +kernel

theorem step347109 : Forces 13 101 13 [4,1,0,10,8,0,3,11,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step347110 : Forces 13 101 13 [4,1,12,10,8,0,3,11,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step347111 : Forces 13 101 13 [4,1,0,10,8,12,3,11,0,6,7,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step347112 : Forces 13 101 13 [4,1,0,10,8,0,3,11,12,6,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step250134 : Forces 13 101 12 [4,1,0,10,8,0,3,11,0,6,7,2] [] Required := by
  refine splitGap ?_ step347109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347110⟩, True.intro⟩, True.intro⟩, step347111⟩, True.intro⟩, True.intro⟩, step347112⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347113 : Forces 13 101 13 [4,1,0,10,8,0,3,0,11,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step347114 : Forces 13 101 13 [4,1,12,10,8,0,3,0,11,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step347115 : Forces 13 101 13 [4,1,0,10,8,12,3,0,11,6,7,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step347116 : Forces 13 101 13 [4,1,0,10,8,0,3,12,11,6,7,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step250135 : Forces 13 101 12 [4,1,0,10,8,0,3,0,11,6,7,2] [] Required := by
  refine splitGap ?_ step347113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347114⟩, True.intro⟩, True.intro⟩, step347115⟩, True.intro⟩, step347116⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163342 : Forces 13 101 11 [4,1,0,10,8,0,3,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step250131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250132⟩, True.intro⟩, True.intro⟩, step250133⟩, True.intro⟩, step250134⟩, step250135⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163343 : Forces 13 101 11 [4,1,0,0,8,10,3,0,0,6,7,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step163344 : Forces 13 101 11 [4,1,0,0,8,0,3,10,0,6,7,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step163345 : Forces 13 101 11 [4,1,0,0,8,0,3,0,10,6,7,2] [] Required := by
  refine priced 8 [(1,p 0x4c941c78e628b24418818c2),(1,p 0x4c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step97471 : Forces 13 101 10 [4,1,0,0,8,0,3,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step163340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163341⟩, step163342⟩, True.intro⟩, step163343⟩, True.intro⟩, step163344⟩, step163345⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47558 : Forces 13 101 9 [4,1,0,0,8,0,3,0,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step97471
  decide +kernel

theorem step47559 : Forces 13 101 9 [4,1,0,0,0,8,3,0,0,6,7,2] [] Required := by
  refine priced 10000 [(1176,p 0x1954941c420c3cf24418820c2),(589,p 0x1544841c420c3cb1c318818c2),(588,p 0x4d121071648e18c4)] ?_
  decide +kernel

theorem step47560 : Forces 13 101 9 [4,1,0,0,0,0,3,8,0,6,7,2] [] Required := by
  refine priced 9999 [(714,p 0x1931281893934512c518828c2),(715,p 0x12948f2cb1c318818c2),(714,p 0x79648e18c4)] ?_
  decide +kernel

theorem step47561 : Forces 13 101 9 [4,1,0,0,0,0,3,0,8,6,7,2] [] Required := by
  refine priced 10000 [(556,p 0xa9483913cd24418820c2),(555,p 0x99283913cd24418820c2),(1111,p 0x990838f34b1c318818c2),(1111,p 0x162108)] ?_
  decide +kernel

theorem step20752 : Forces 13 101 8 [4,1,0,0,0,0,3,0,0,6,7,2] [] Required := by
  refine splitGap ?_ step47555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47556⟩, step47557⟩, step47558⟩, step47559⟩, True.intro⟩, step47560⟩, step47561⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9255 : Forces 13 101 7 [4,1,0,0,0,0,3,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step20745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20746⟩, step20747⟩, step20748⟩, step20749⟩, True.intro⟩, step20750⟩, step20751⟩, True.intro⟩, step20752⟩, True.intro⟩
  decide +kernel

theorem step20753 : Forces 13 101 8 [4,1,0,0,0,0,3,0,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c92839344f2c518828c2),(1,p 0xcb299283913cd24418820c2),(1,p 0xca6990838f34b1c318818c2)] ?_
  decide +kernel

theorem step20754 : Forces 13 101 8 [4,1,7,0,0,0,3,0,0,0,6,2] [] Required := by
  refine collision 1 3 10 12 8 ?_
  decide +kernel

end Pure13L101
