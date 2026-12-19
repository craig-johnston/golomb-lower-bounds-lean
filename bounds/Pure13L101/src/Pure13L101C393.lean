import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step12608 : Forces 13 101 8 [1,5,0,0,0,0,2,0,0,4,0,3] [7] Required := by
  refine priced 18 [(1,p 0x19316a32c92839344f2c518828c2),(1,p 0x19316a3299283913cd24418820c2),(1,p 0x19316a26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step12609 : Forces 13 101 8 [1,5,7,0,0,0,2,0,0,4,0,3] [] Required := by
  refine priced 9998 [(213,p 0xc98b51954a41c9a278a41852082902),(425,p 0xc98b51954a41c8a268a41852082902),(319,p 0xc98b51954a41c8a258a41842082102),(1064,p 0x3262d455121071e6922106)] ?_
  decide +kernel

theorem step27522 : Forces 13 101 9 [1,5,0,7,0,0,2,0,0,4,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step27523 : Forces 13 101 9 [1,5,8,7,0,0,2,0,0,4,0,3] [] Required := by
  refine priced 10 [(1,p 0x19316a3299283913c52902946),(1,p 0x19316a2a99283913c52902946)] ?_
  decide +kernel

theorem step27524 : Forces 13 101 9 [1,5,0,7,8,0,2,0,0,4,0,3] [] Required := by
  refine priced 25 [(1,p 0x64c5a8caa520e4c831439882c518828c2),(1,p 0x64c5a8caa520e44831439882c518828c2),(1,p 0x64c5a8caa520e44831439882c418820c2)] ?_
  decide +kernel

theorem step59332 : Forces 13 101 10 [1,5,0,7,0,8,2,0,0,4,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step59333 : Forces 13 101 10 [1,5,9,7,0,8,2,0,0,4,0,3] [] Required := by
  refine priced 10001 [(345,p 0x3262d465529071283111ca40c51852882942),(172,p 0x64c5a8ca64a0e21061e3148),(690,p 0x64c5a8ba64a0e21061e2948),(862,p 0x19316a2a8908388418394a)] ?_
  decide +kernel

theorem step59334 : Forces 13 101 10 [1,5,0,7,9,8,2,0,0,4,0,3] [] Required := by
  refine priced 10004 [(286,p 0x3262d4659310718830a41442083c718838c2),(571,p 0x19316a329928388418420a2c418820c2),(572,p 0x64c5a8aa2420e1c318818c2)] ?_
  decide +kernel

theorem step59335 : Forces 13 101 10 [1,5,0,7,0,8,2,9,0,4,0,3] [] Required := by
  refine priced 9999 [(227,p 0x3262d464c4a0624e2d262641483c718838c2),(455,p 0x3262d464a4a0524e25262239482c418820c2),(568,p 0x19316a2a4a5025271e294824418820c2),(2500,p 0x5ad6)] ?_
  decide +kernel

theorem step59336 : Forces 13 101 10 [1,5,0,7,0,8,2,0,9,4,0,3] [] Required := by
  refine priced 10001 [(455,p 0x3262d431692a520e25062239482c418820c2),(151,p 0x3262d431692a520e25061e394824418820c2),(303,p 0x3262d43169264a0e21061e394824418820c2),(455,p 0x3262d43169264a0e21061e314824418820c2),(454,p 0x3262d444841c394a1c318818c2)] ?_
  decide +kernel

theorem step179282 : Forces 13 101 12 [1,5,0,7,0,8,2,0,0,4,9,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step179283 : Forces 13 101 12 [1,5,11,7,0,8,2,0,0,4,9,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step179284 : Forces 13 101 12 [1,5,0,7,11,8,2,0,0,4,9,3] [] Required := by
  refine priced 10001 [(833,p 0x32a948388418420a2c418820c2),(417,p 0x194c941c420c24418820c2),(417,p 0x1544841c420c24318818c2)] ?_
  decide +kernel

theorem step179285 : Forces 13 101 12 [1,5,0,7,0,8,2,11,0,4,9,3] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step179286 : Forces 13 101 12 [1,5,0,7,0,8,2,0,11,4,9,3] [] Required := by
  refine priced 10003 [(417,p 0x2e520e25061e394824418820c2),(1250,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step111740 : Forces 13 101 11 [1,5,0,7,0,8,2,0,0,4,9,3] [] Required := by
  refine splitGap ?_ step179282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179283⟩, True.intro⟩, step179284⟩, True.intro⟩, True.intro⟩, step179285⟩, step179286⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59337 : Forces 13 101 10 [1,5,0,7,0,8,2,0,0,4,9,3] [] Required := by
  refine advance 5 7 ?_ step111740
  decide +kernel

theorem step27525 : Forces 13 101 9 [1,5,0,7,0,8,2,0,0,4,0,3] [] Required := by
  refine splitGap ?_ step59332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59333⟩, True.intro⟩, step59334⟩, True.intro⟩, True.intro⟩, step59335⟩, step59336⟩, True.intro⟩, step59337⟩, True.intro⟩
  decide +kernel

theorem step59338 : Forces 13 101 10 [1,5,0,7,0,0,2,8,0,4,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step59339 : Forces 13 101 10 [1,5,9,7,0,0,2,8,0,4,0,3] [] Required := by
  refine priced 5 [(1,p 0x64c5a8a94940949c89e2948),(1,p 0xb5ac294a)] ?_
  decide +kernel

theorem step59340 : Forces 13 101 10 [1,5,0,7,9,0,2,8,0,4,0,3] [] Required := by
  refine priced 5001 [(26,p 0x3262d464c4a0624e64b31451883c718838c2),(39,p 0x3262d464c4a0624e5ca314498834518828c2),(469,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step59341 : Forces 13 101 10 [1,5,0,7,0,9,2,8,0,4,0,3] [] Required := by
  refine priced 9999 [(227,p 0x3262d464c4a0624e2d262641483c718838c2),(455,p 0x3262d464a4a0524e25262239482c418820c2),(568,p 0x19316a2a4a5025271e294824418820c2),(2500,p 0x5ad6)] ?_
  decide +kernel

theorem step59342 : Forces 13 101 10 [1,5,0,7,0,0,2,8,9,4,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step179287 : Forces 13 101 12 [1,5,0,7,0,0,2,8,0,4,9,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step179288 : Forces 13 101 12 [1,5,11,7,0,0,2,8,0,4,9,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step407769 : Forces 13 101 15 [1,5,0,7,11,0,2,8,0,4,9,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step407770 : Forces 13 101 15 [1,5,14,7,11,0,2,8,0,4,9,3] [] Required := by
  refine priced 8 [(1,p 0x64a4a0524e4483143988)] ?_
  decide +kernel

theorem step407771 : Forces 13 101 15 [1,5,0,7,11,14,2,8,0,4,9,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step407772 : Forces 13 101 15 [1,5,0,7,11,0,2,8,14,4,9,3] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step356762 : Forces 13 101 14 [1,5,0,7,11,0,2,8,0,4,9,3] [] Required := by
  refine splitGap ?_ step407769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407770⟩, True.intro⟩, True.intro⟩, step407771⟩, True.intro⟩, True.intro⟩, step407772⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267148 : Forces 13 101 13 [1,5,0,7,11,0,2,8,0,4,9,3] [] Required := by
  refine advance 9 11 ?_ step356762
  decide +kernel

theorem step179289 : Forces 13 101 12 [1,5,0,7,11,0,2,8,0,4,9,3] [] Required := by
  refine advance 10 12 ?_ step267148
  decide +kernel

theorem step179290 : Forces 13 101 12 [1,5,0,7,0,11,2,8,0,4,9,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step179291 : Forces 13 101 12 [1,5,0,7,0,0,2,8,11,4,9,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step111741 : Forces 13 101 11 [1,5,0,7,0,0,2,8,0,4,9,3] [] Required := by
  refine splitGap ?_ step179287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179288⟩, True.intro⟩, step179289⟩, step179290⟩, True.intro⟩, True.intro⟩, step179291⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59343 : Forces 13 101 10 [1,5,0,7,0,0,2,8,0,4,9,3] [] Required := by
  refine advance 6 8 ?_ step111741
  decide +kernel

theorem step27526 : Forces 13 101 9 [1,5,0,7,0,0,2,8,0,4,0,3] [] Required := by
  refine splitGap ?_ step59338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59339⟩, True.intro⟩, step59340⟩, step59341⟩, True.intro⟩, True.intro⟩, step59342⟩, True.intro⟩, step59343⟩, True.intro⟩
  decide +kernel

theorem step27527 : Forces 13 101 9 [1,5,0,7,0,0,2,0,8,4,0,3] [] Required := by
  refine priced 10003 [(476,p 0x64c5a862d254a41c89e39482c518828c2),(953,p 0x64c5a862d254a41c89e394824418820c2)] ?_
  decide +kernel

theorem step59344 : Forces 13 101 10 [1,5,0,7,0,0,2,0,0,4,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step59345 : Forces 13 101 10 [1,5,9,7,0,0,2,0,0,4,8,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step111742 : Forces 13 101 11 [1,5,0,7,9,0,2,0,0,4,8,3] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step111743 : Forces 13 101 11 [1,5,10,7,9,0,2,0,0,4,8,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step111744 : Forces 13 101 11 [1,5,0,7,9,10,2,0,0,4,8,3] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step111745 : Forces 13 101 11 [1,5,0,7,9,0,2,10,0,4,8,3] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step111746 : Forces 13 101 11 [1,5,0,7,9,0,2,0,10,4,8,3] [] Required := by
  refine priced 7 [(1,p 0x2a520e44731439882c418820c2)] ?_
  decide +kernel

theorem step59346 : Forces 13 101 10 [1,5,0,7,9,0,2,0,0,4,8,3] [] Required := by
  refine splitGap ?_ step111742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111743⟩, True.intro⟩, True.intro⟩, step111744⟩, True.intro⟩, step111745⟩, step111746⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59347 : Forces 13 101 10 [1,5,0,7,0,9,2,0,0,4,8,3] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step59348 : Forces 13 101 10 [1,5,0,7,0,0,2,9,0,4,8,3] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step59349 : Forces 13 101 10 [1,5,0,7,0,0,2,0,9,4,8,3] [] Required := by
  refine priced 7 [(1,p 0x54a41c89e39482c418820c2)] ?_
  decide +kernel

theorem step27528 : Forces 13 101 9 [1,5,0,7,0,0,2,0,0,4,8,3] [] Required := by
  refine splitGap ?_ step59344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59345⟩, True.intro⟩, step59346⟩, step59347⟩, True.intro⟩, step59348⟩, step59349⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12610 : Forces 13 101 8 [1,5,0,7,0,0,2,0,0,4,0,3] [] Required := by
  refine splitGap ?_ step27522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27523⟩, True.intro⟩, step27524⟩, step27525⟩, True.intro⟩, step27526⟩, step27527⟩, True.intro⟩, step27528⟩, True.intro⟩
  decide +kernel

theorem step27529 : Forces 13 101 9 [1,5,0,0,7,0,2,0,0,4,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step27530 : Forces 13 101 9 [1,5,8,0,7,0,2,0,0,4,0,3] [] Required := by
  refine priced 20 [(2,p 0x64c5a8caa520e44831468a41852082902),(1,p 0x64c5a8aa2420e3c73142108),(1,p 0x19316a2a89083873182108)] ?_
  decide +kernel

theorem step27531 : Forces 13 101 9 [1,5,0,8,7,0,2,0,0,4,0,3] [] Required := by
  refine priced 25 [(1,p 0x64c5a8caa520e4c831439882c518828c2),(1,p 0x64c5a8caa520e44831439882c518828c2),(1,p 0x64c5a8caa520e44831439882c418820c2)] ?_
  decide +kernel

theorem step27532 : Forces 13 101 9 [1,5,0,0,7,8,2,0,0,4,0,3] [] Required := by
  refine priced 9999 [(265,p 0x64c5a8cb2620e31061482913c718838c2),(158,p 0x64c5a8cb2620e29061282913c718838c2),(1217,p 0x19316a2a890838b1c318818c2),(371,p 0xb5ac2108)] ?_
  decide +kernel

theorem step59350 : Forces 13 101 10 [1,5,0,0,7,0,2,8,0,4,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step59351 : Forces 13 101 10 [1,5,9,0,7,0,2,8,0,4,0,3] [] Required := by
  refine priced 10001 [(417,p 0x3262d464a4a0524e44831478a41852082902),(833,p 0x3262d45ca4a0524e44831458a41842082102),(833,p 0x19316a1294873182108)] ?_
  decide +kernel

theorem step59352 : Forces 13 101 10 [1,5,0,9,7,0,2,8,0,4,0,3] [] Required := by
  refine priced 10001 [(278,p 0x3262d464c4a0624e54931441882c518828c2),(833,p 0x3262d45ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step59353 : Forces 13 101 10 [1,5,0,0,7,9,2,8,0,4,0,3] [] Required := by
  refine priced 9999 [(1176,p 0x19316a2e5250292712930f2c418820c2),(589,p 0x192d6a1294891c318818c2)] ?_
  decide +kernel

theorem step59354 : Forces 13 101 10 [1,5,0,0,7,0,2,8,9,4,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step179292 : Forces 13 101 12 [1,5,0,0,7,0,2,8,0,4,9,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step179293 : Forces 13 101 12 [1,5,11,0,7,0,2,8,0,4,9,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step407773 : Forces 13 101 15 [1,5,0,11,7,0,2,8,0,4,9,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step407774 : Forces 13 101 15 [1,5,14,11,7,0,2,8,0,4,9,3] [] Required := by
  refine priced 8 [(1,p 0x64a4a0524e4483143988)] ?_
  decide +kernel

theorem step407775 : Forces 13 101 15 [1,5,0,11,7,14,2,8,0,4,9,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step407776 : Forces 13 101 15 [1,5,0,11,7,0,2,8,14,4,9,3] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step356763 : Forces 13 101 14 [1,5,0,11,7,0,2,8,0,4,9,3] [] Required := by
  refine splitGap ?_ step407773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407774⟩, True.intro⟩, True.intro⟩, step407775⟩, True.intro⟩, True.intro⟩, step407776⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267149 : Forces 13 101 13 [1,5,0,11,7,0,2,8,0,4,9,3] [] Required := by
  refine advance 9 11 ?_ step356763
  decide +kernel

theorem step179294 : Forces 13 101 12 [1,5,0,11,7,0,2,8,0,4,9,3] [] Required := by
  refine advance 10 12 ?_ step267149
  decide +kernel

theorem step179295 : Forces 13 101 12 [1,5,0,0,7,11,2,8,0,4,9,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step179296 : Forces 13 101 12 [1,5,0,0,7,0,2,8,11,4,9,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step111747 : Forces 13 101 11 [1,5,0,0,7,0,2,8,0,4,9,3] [] Required := by
  refine splitGap ?_ step179292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179293⟩, step179294⟩, True.intro⟩, step179295⟩, True.intro⟩, True.intro⟩, step179296⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59355 : Forces 13 101 10 [1,5,0,0,7,0,2,8,0,4,9,3] [] Required := by
  refine advance 6 8 ?_ step111747
  decide +kernel

theorem step27533 : Forces 13 101 9 [1,5,0,0,7,0,2,8,0,4,0,3] [] Required := by
  refine splitGap ?_ step59350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59351⟩, step59352⟩, True.intro⟩, step59353⟩, True.intro⟩, True.intro⟩, step59354⟩, True.intro⟩, step59355⟩, True.intro⟩
  decide +kernel

theorem step27534 : Forces 13 101 9 [1,5,0,0,7,0,2,0,8,4,0,3] [] Required := by
  refine priced 10002 [(417,p 0x64c5a862d254a41c990628f2c518828c2),(416,p 0x64c5a862d254a41c88e628f2c418820c2),(834,p 0x64c5a862d24c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step59356 : Forces 13 101 10 [1,5,0,0,7,0,2,0,0,4,8,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step59357 : Forces 13 101 10 [1,5,9,0,7,0,2,0,0,4,8,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step111748 : Forces 13 101 11 [1,5,0,9,7,0,2,0,0,4,8,3] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step111749 : Forces 13 101 11 [1,5,10,9,7,0,2,0,0,4,8,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step111750 : Forces 13 101 11 [1,5,0,9,7,10,2,0,0,4,8,3] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step111751 : Forces 13 101 11 [1,5,0,9,7,0,2,10,0,4,8,3] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step111752 : Forces 13 101 11 [1,5,0,9,7,0,2,0,10,4,8,3] [] Required := by
  refine priced 7 [(1,p 0x2a520e44731439882c418820c2)] ?_
  decide +kernel

theorem step59358 : Forces 13 101 10 [1,5,0,9,7,0,2,0,0,4,8,3] [] Required := by
  refine splitGap ?_ step111748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111749⟩, True.intro⟩, True.intro⟩, step111750⟩, True.intro⟩, step111751⟩, step111752⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59359 : Forces 13 101 10 [1,5,0,0,7,9,2,0,0,4,8,3] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step59360 : Forces 13 101 10 [1,5,0,0,7,0,2,9,0,4,8,3] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step59361 : Forces 13 101 10 [1,5,0,0,7,0,2,0,9,4,8,3] [] Required := by
  refine priced 11 [(1,p 0x54a41c88e628f2c418820c2),(1,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step27535 : Forces 13 101 9 [1,5,0,0,7,0,2,0,0,4,8,3] [] Required := by
  refine splitGap ?_ step59356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59357⟩, step59358⟩, True.intro⟩, step59359⟩, True.intro⟩, step59360⟩, step59361⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12611 : Forces 13 101 8 [1,5,0,0,7,0,2,0,0,4,0,3] [] Required := by
  refine splitGap ?_ step27529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27530⟩, step27531⟩, True.intro⟩, step27532⟩, True.intro⟩, step27533⟩, step27534⟩, True.intro⟩, step27535⟩, True.intro⟩
  decide +kernel

theorem step12612 : Forces 13 101 8 [1,5,0,0,0,7,2,0,0,4,0,3] [] Required := by
  refine priced 10 [(1,p 0xc98b51954a41c420c3cf24418820c2),(1,p 0xc98b51544841c420c3cb24318818c2)] ?_
  decide +kernel

theorem step27536 : Forces 13 101 9 [1,5,0,0,0,0,2,7,0,4,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step27537 : Forces 13 101 9 [1,5,8,0,0,0,2,7,0,4,0,3] [] Required := by
  refine priced 10000 [(694,p 0x64c5a8b94940a49c8a258a41852082902),(695,p 0x64c5a8a94940a49c8a258841842082102),(833,p 0xc98b5094a47962108),(139,p 0x325ad42529162108)] ?_
  decide +kernel

theorem step111753 : Forces 13 101 11 [1,5,0,8,0,0,2,7,0,4,0,3] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step111754 : Forces 13 101 11 [1,5,10,8,0,0,2,7,0,4,0,3] [] Required := by
  refine priced 5 [(1,p 0x64c5a8a94940949c89e2948)] ?_
  decide +kernel

theorem step111755 : Forces 13 101 11 [1,5,0,8,10,0,2,7,0,4,0,3] [] Required := by
  refine priced 10000 [(556,p 0x3262d464b4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step111756 : Forces 13 101 11 [1,5,0,8,0,10,2,7,0,4,0,3] [] Required := by
  refine priced 20 [(2,p 0x19316a2e525029272239482c418820c2),(1,p 0x19316a2a525029271e294824418820c2)] ?_
  decide +kernel

theorem step111757 : Forces 13 101 11 [1,5,0,8,0,0,2,7,10,4,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step179297 : Forces 13 101 12 [1,5,0,8,0,0,2,7,0,4,10,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step179298 : Forces 13 101 12 [1,5,11,8,0,0,2,7,0,4,10,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step267150 : Forces 13 101 13 [1,5,0,8,11,0,2,7,0,4,10,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step267151 : Forces 13 101 13 [1,5,12,8,11,0,2,7,0,4,10,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step267152 : Forces 13 101 13 [1,5,0,8,11,12,2,7,0,4,10,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step267153 : Forces 13 101 13 [1,5,0,8,11,0,2,7,12,4,10,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step179299 : Forces 13 101 12 [1,5,0,8,11,0,2,7,0,4,10,3] [] Required := by
  refine splitGap ?_ step267150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267151⟩, True.intro⟩, True.intro⟩, step267152⟩, True.intro⟩, True.intro⟩, step267153⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179300 : Forces 13 101 12 [1,5,0,8,0,11,2,7,0,4,10,3] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step179301 : Forces 13 101 12 [1,5,0,8,0,0,2,7,11,4,10,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step111758 : Forces 13 101 11 [1,5,0,8,0,0,2,7,0,4,10,3] [] Required := by
  refine splitGap ?_ step179297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179298⟩, True.intro⟩, step179299⟩, step179300⟩, True.intro⟩, True.intro⟩, step179301⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59362 : Forces 13 101 10 [1,5,0,8,0,0,2,7,0,4,0,3] [] Required := by
  refine splitGap ?_ step111753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111754⟩, True.intro⟩, step111755⟩, step111756⟩, True.intro⟩, True.intro⟩, step111757⟩, True.intro⟩, step111758⟩, True.intro⟩
  decide +kernel

theorem step27538 : Forces 13 101 9 [1,5,0,8,0,0,2,7,0,4,0,3] [] Required := by
  refine advance 6 8 ?_ step59362
  decide +kernel

theorem step111759 : Forces 13 101 11 [1,5,0,0,8,0,2,7,0,4,0,3] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step111760 : Forces 13 101 11 [1,5,10,0,8,0,2,7,0,4,0,3] [] Required := by
  refine priced 10001 [(417,p 0x3262d464a4a0524e44831478a41852082902),(833,p 0x3262d45ca4a0524e44831458a41842082102),(833,p 0x19316a1294873182108)] ?_
  decide +kernel

theorem step111761 : Forces 13 101 11 [1,5,0,10,8,0,2,7,0,4,0,3] [] Required := by
  refine priced 10000 [(556,p 0x3262d464b4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step111762 : Forces 13 101 11 [1,5,0,0,8,10,2,7,0,4,0,3] [] Required := by
  refine priced 10005 [(320,p 0x3262d464c4a0624e312614929344818840c2),(91,p 0x3262d464c4a0624e31261492912c518828c2),(1142,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step111763 : Forces 13 101 11 [1,5,0,0,8,0,2,7,10,4,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step179302 : Forces 13 101 12 [1,5,0,0,8,0,2,7,0,4,10,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step179303 : Forces 13 101 12 [1,5,11,0,8,0,2,7,0,4,10,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step267154 : Forces 13 101 13 [1,5,0,11,8,0,2,7,0,4,10,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step267155 : Forces 13 101 13 [1,5,12,11,8,0,2,7,0,4,10,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step267156 : Forces 13 101 13 [1,5,0,11,8,12,2,7,0,4,10,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step267157 : Forces 13 101 13 [1,5,0,11,8,0,2,7,12,4,10,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step179304 : Forces 13 101 12 [1,5,0,11,8,0,2,7,0,4,10,3] [] Required := by
  refine splitGap ?_ step267154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267155⟩, True.intro⟩, True.intro⟩, step267156⟩, True.intro⟩, True.intro⟩, step267157⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179305 : Forces 13 101 12 [1,5,0,0,8,11,2,7,0,4,10,3] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step179306 : Forces 13 101 12 [1,5,0,0,8,0,2,7,11,4,10,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step111764 : Forces 13 101 11 [1,5,0,0,8,0,2,7,0,4,10,3] [] Required := by
  refine splitGap ?_ step179302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179303⟩, step179304⟩, True.intro⟩, step179305⟩, True.intro⟩, True.intro⟩, step179306⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59363 : Forces 13 101 10 [1,5,0,0,8,0,2,7,0,4,0,3] [] Required := by
  refine splitGap ?_ step111759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111760⟩, step111761⟩, True.intro⟩, step111762⟩, True.intro⟩, True.intro⟩, step111763⟩, True.intro⟩, step111764⟩, True.intro⟩
  decide +kernel

theorem step27539 : Forces 13 101 9 [1,5,0,0,8,0,2,7,0,4,0,3] [] Required := by
  refine advance 6 8 ?_ step59363
  decide +kernel

theorem step27540 : Forces 13 101 9 [1,5,0,0,0,8,2,7,0,4,0,3] [] Required := by
  refine priced 10000 [(640,p 0x64c5a8c94940a49c4a4c44f24418820c2),(493,p 0x19316a2a52503cd24418820c2),(394,p 0x19316a2a4a503cd24318818c2),(542,p 0x64c5a852523491c318818c2),(443,p 0xb5ac2108)] ?_
  decide +kernel

theorem step27541 : Forces 13 101 9 [1,5,0,0,0,0,2,7,8,4,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step27542 : Forces 13 101 9 [1,5,0,0,0,0,2,7,0,4,8,3] [] Required := by
  refine priced 16 [(1,p 0x1931281893934512c518828c2),(2,p 0x12948f2c91c318818c2),(1,p 0x25291e59218c6),(2,p 0x162108)] ?_
  decide +kernel

theorem step12613 : Forces 13 101 8 [1,5,0,0,0,0,2,7,0,4,0,3] [] Required := by
  refine splitGap ?_ step27536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27537⟩, step27538⟩, step27539⟩, step27540⟩, True.intro⟩, True.intro⟩, step27541⟩, True.intro⟩, step27542⟩, True.intro⟩
  decide +kernel

theorem step12614 : Forces 13 101 8 [1,5,0,0,0,0,2,0,7,4,0,3] [] Required := by
  refine priced 10002 [(417,p 0xc98b50c5a4a9483933cf2c518828c2),(139,p 0xc98b50c5a4a9483933cf2c418820c2),(277,p 0xc98b50c5a4a9483913cd2c418820c2),(278,p 0xc98b50c5a499283913cd24418820c2),(556,p 0xc98b50c5a4992838f3cb1c318818c2)] ?_
  decide +kernel

theorem step27543 : Forces 13 101 9 [1,5,0,0,0,0,2,0,0,4,7,3] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step27544 : Forces 13 101 9 [1,5,8,0,0,0,2,0,0,4,7,3] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step59364 : Forces 13 101 10 [1,5,0,8,0,0,2,0,0,4,7,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step59365 : Forces 13 101 10 [1,5,9,8,0,0,2,0,0,4,7,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step267158 : Forces 13 101 13 [1,5,0,8,9,0,2,0,0,4,7,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step267159 : Forces 13 101 13 [1,5,12,8,9,0,2,0,0,4,7,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step267160 : Forces 13 101 13 [1,5,0,8,9,12,2,0,0,4,7,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step267161 : Forces 13 101 13 [1,5,0,8,9,0,2,12,0,4,7,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step267162 : Forces 13 101 13 [1,5,0,8,9,0,2,0,12,4,7,3] [] Required := by
  refine priced 7 [(1,p 0x2a520e44731439882c418820c2)] ?_
  decide +kernel

theorem step179307 : Forces 13 101 12 [1,5,0,8,9,0,2,0,0,4,7,3] [] Required := by
  refine splitGap ?_ step267158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267159⟩, True.intro⟩, True.intro⟩, step267160⟩, True.intro⟩, step267161⟩, step267162⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111765 : Forces 13 101 11 [1,5,0,8,9,0,2,0,0,4,7,3] [] Required := by
  refine advance 9 11 ?_ step179307
  decide +kernel

theorem step59366 : Forces 13 101 10 [1,5,0,8,9,0,2,0,0,4,7,3] [] Required := by
  refine advance 10 12 ?_ step111765
  decide +kernel

theorem step59367 : Forces 13 101 10 [1,5,0,8,0,9,2,0,0,4,7,3] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step59368 : Forces 13 101 10 [1,5,0,8,0,0,2,9,0,4,7,3] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step59369 : Forces 13 101 10 [1,5,0,8,0,0,2,0,9,4,7,3] [] Required := by
  refine priced 7 [(1,p 0x54a41c89e39482c418820c2)] ?_
  decide +kernel

theorem step27545 : Forces 13 101 9 [1,5,0,8,0,0,2,0,0,4,7,3] [] Required := by
  refine splitGap ?_ step59364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59365⟩, True.intro⟩, step59366⟩, step59367⟩, True.intro⟩, step59368⟩, step59369⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59370 : Forces 13 101 10 [1,5,0,0,8,0,2,0,0,4,7,3] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step59371 : Forces 13 101 10 [1,5,9,0,8,0,2,0,0,4,7,3] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step267163 : Forces 13 101 13 [1,5,0,9,8,0,2,0,0,4,7,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step267164 : Forces 13 101 13 [1,5,12,9,8,0,2,0,0,4,7,3] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step267165 : Forces 13 101 13 [1,5,0,9,8,12,2,0,0,4,7,3] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step267166 : Forces 13 101 13 [1,5,0,9,8,0,2,12,0,4,7,3] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step356764 : Forces 13 101 14 [1,5,0,9,8,0,2,0,12,4,7,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step356765 : Forces 13 101 14 [1,5,13,9,8,0,2,0,12,4,7,3] [] Required := by
  refine priced 10001 [(1667,p 0x1325071e398a),(3333,p 0x8420318c)] ?_
  decide +kernel

theorem step356766 : Forces 13 101 14 [1,5,0,9,8,13,2,0,12,4,7,3] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step356767 : Forces 13 101 14 [1,5,0,9,8,0,2,13,12,4,7,3] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step267167 : Forces 13 101 13 [1,5,0,9,8,0,2,0,12,4,7,3] [] Required := by
  refine splitGap ?_ step356764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356765⟩, True.intro⟩, True.intro⟩, step356766⟩, True.intro⟩, step356767⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179308 : Forces 13 101 12 [1,5,0,9,8,0,2,0,0,4,7,3] [] Required := by
  refine splitGap ?_ step267163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step267164⟩, True.intro⟩, True.intro⟩, step267165⟩, True.intro⟩, step267166⟩, step267167⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111766 : Forces 13 101 11 [1,5,0,9,8,0,2,0,0,4,7,3] [] Required := by
  refine advance 9 11 ?_ step179308
  decide +kernel

theorem step59372 : Forces 13 101 10 [1,5,0,9,8,0,2,0,0,4,7,3] [] Required := by
  refine advance 10 12 ?_ step111766
  decide +kernel

theorem step59373 : Forces 13 101 10 [1,5,0,0,8,9,2,0,0,4,7,3] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step59374 : Forces 13 101 10 [1,5,0,0,8,0,2,9,0,4,7,3] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step59375 : Forces 13 101 10 [1,5,0,0,8,0,2,0,9,4,7,3] [] Required := by
  refine priced 11 [(1,p 0x54a41c88e628f2c418820c2),(1,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step27546 : Forces 13 101 9 [1,5,0,0,8,0,2,0,0,4,7,3] [] Required := by
  refine splitGap ?_ step59370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59371⟩, step59372⟩, True.intro⟩, step59373⟩, True.intro⟩, step59374⟩, step59375⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27547 : Forces 13 101 9 [1,5,0,0,0,8,2,0,0,4,7,3] [] Required := by
  refine collision 5 7 10 12 10 ?_
  decide +kernel

theorem step27548 : Forces 13 101 9 [1,5,0,0,0,0,2,8,0,4,7,3] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step27549 : Forces 13 101 9 [1,5,0,0,0,0,2,0,8,4,7,3] [] Required := by
  refine priced 4 [(1,p 0x992838f3cb24318818c2)] ?_
  decide +kernel

theorem step12615 : Forces 13 101 8 [1,5,0,0,0,0,2,0,0,4,7,3] [] Required := by
  refine splitGap ?_ step27543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27544⟩, step27545⟩, step27546⟩, step27547⟩, True.intro⟩, step27548⟩, step27549⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5657 : Forces 13 101 7 [1,5,0,0,0,0,2,0,0,4,0,3] [] Required := by
  refine splitGap ?_ step12608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12609⟩, step12610⟩, step12611⟩, step12612⟩, True.intro⟩, step12613⟩, step12614⟩, True.intro⟩, step12615⟩, True.intro⟩
  decide +kernel

theorem step2145 : Forces 13 101 6 [1,5,0,0,0,0,2,0,0,4,0,3] [] Required := by
  refine advance 0 2 ?_ step5657
  decide +kernel

theorem step5658 : Forces 13 101 7 [1,0,5,0,0,0,2,0,0,4,0,3] [6] Required := by
  refine priced 18 [(1,p 0x19316a32c92839344f1483162882),(1,p 0x19316a3299283913cd1083122082),(1,p 0x64c5a89a6420e3cd14840e1882)] ?_
  decide +kernel

theorem step5659 : Forces 13 101 7 [1,6,5,0,0,0,2,0,0,4,0,3] [] Required := by
  refine priced 10001 [(48,p 0xc98b5195ca41c9a278e41852082902),(191,p 0xc98b5195ca41c8a258a41852082902),(96,p 0xc98b51954a41c8a258a41852082902),(191,p 0xc98b51954a41c89e58a41852082902),(240,p 0xc98b51954a41c89e58a41842082102),(287,p 0xc98b51554941c89e58a41842082102),(143,p 0xc98b5154c841c89e58841842082102),(861,p 0x3262d455121071e7922106)] ?_
  decide +kernel

theorem step5660 : Forces 13 101 7 [1,0,5,6,0,0,2,0,0,4,0,3] [] Required := by
  refine priced 10002 [(219,p 0xc98b51964c41caa241481ca3162882),(395,p 0xc98b51954a41c89e39481ca3162882),(175,p 0xc98b51954a41c89e314814a3122082),(88,p 0xc98b51954a41c89e294814a3122082),(176,p 0x64c5a8ca64a0e44f14a4122082),(614,p 0x19316a26890838f14a50e1882)] ?_
  decide +kernel

theorem step5661 : Forces 13 101 7 [1,0,5,0,6,0,2,0,0,4,0,3] [] Required := by
  refine priced 10002 [(222,p 0xc98b51964c41c990628f1c83162882),(334,p 0xc98b51954a41c890628b1483162882),(333,p 0xc98b51954a41c890628b1483122082),(889,p 0xc98b51544841c78e628b10830e1882)] ?_
  decide +kernel

theorem step5662 : Forces 13 101 7 [1,0,5,0,0,6,2,0,0,4,0,3] [] Required := by
  refine priced 9999 [(221,p 0xc98b51964c41c620c4d120831e3882),(44,p 0xc98b51964a41c520c4cf1c831e3882),(635,p 0xc98b5194c941c420c3cd1083122082),(177,p 0xc98b5174c841c420c3c910830e1882),(191,p 0xc98b51544841c420c3c910830e1882),(192,p 0xc98b51544841c420c34910830e1882),(192,p 0x19316a2a421034910830e1882)] ?_
  decide +kernel

theorem step5663 : Forces 13 101 7 [1,0,5,0,0,0,2,6,0,4,0,3] [] Required := by
  refine priced 5001 [(130,p 0xc98b51931281893954511c83162882),(292,p 0xc98b519292814939144b1483122082),(65,p 0xc98b51529281293913cb1483122082),(65,p 0xc98b51525281293913cb1483122082),(65,p 0xc98b51525281293913cb10830e1882),(292,p 0xc98b50f2c910830e1882)] ?_
  decide +kernel

theorem step5664 : Forces 13 101 7 [1,0,5,0,0,0,2,0,6,4,0,3] [] Required := by
  refine priced 10002 [(196,p 0xc98b50c5a4c98839754f1c831e3882),(420,p 0xc98b50c5a4a9483913cd1483122082),(266,p 0xc98b50c5a4a94838f3cb1483122082),(421,p 0xc98b50c5a4992838f3cb1083122082),(224,p 0x3262d42d6922420e3cf10840e1882),(28,p 0xc96b50f1ca50e1882)] ?_
  decide +kernel

theorem step5665 : Forces 13 101 7 [1,0,5,0,0,0,2,0,0,4,6,3] [] Required := by
  refine priced 10000 [(392,p 0x32c98839344f1c83162882),(294,p 0x3299283913cb1483122082),(294,p 0x3299283913cb14830e1882),(393,p 0x2a890838f3cb10830e1882),(588,p 0x26890838f2c910830e1882)] ?_
  decide +kernel

theorem step2146 : Forces 13 101 6 [1,0,5,0,0,0,2,0,0,4,0,3] [] Required := by
  refine splitGap ?_ step5658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5659⟩, True.intro⟩, step5660⟩, step5661⟩, step5662⟩, True.intro⟩, step5663⟩, step5664⟩, True.intro⟩, step5665⟩, True.intro⟩
  decide +kernel

end Pure13L101
