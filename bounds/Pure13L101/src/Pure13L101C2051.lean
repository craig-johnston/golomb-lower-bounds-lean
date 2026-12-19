import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20713 : Forces 13 101 8 [4,1,0,0,6,0,3,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c990628f2c518828c2),(1,p 0x196594c941c88e628d24418820c2),(1,p 0x196534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step20714 : Forces 13 101 8 [4,1,7,0,6,0,3,0,0,0,0,2] [] Required := by
  refine priced 10000 [(556,p 0xcb2caa520e44831468a41852082902),(555,p 0xcb2caa4a0e44831468a41852082902),(278,p 0x1955321081e318a),(1389,p 0x6554c8420318c)] ?_
  decide +kernel

theorem step20715 : Forces 13 101 8 [4,1,0,7,6,0,3,0,0,0,0,2] [] Required := by
  refine priced 9999 [(222,p 0xcb2cb2520e4c831441882c518828c2),(222,p 0xcb2cae520e44831439882c518828c2),(445,p 0xcb2caa4a0e44831439882c518828c2),(222,p 0xcb2caa4a0e44731439882c518828c2),(889,p 0x6554c8420318c),(222,p 0x2e5294)] ?_
  decide +kernel

theorem step20716 : Forces 13 101 8 [4,1,0,0,6,7,3,0,0,0,0,2] [] Required := by
  refine priced 10003 [(521,p 0xcb2cb2620e29061482913c718838c2),(104,p 0x32cae890838b1c318818c2),(312,p 0x32caa890838b1c318818c2),(1,p 0x32baa89083891c318818c2),(312,p 0xcaea9084091c318818c2)] ?_
  decide +kernel

theorem step47478 : Forces 13 101 9 [4,1,0,0,6,0,3,7,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step47479 : Forces 13 101 9 [4,1,8,0,6,0,3,7,0,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x65964a4a0524e44831468a41852082902),(1,p 0x65954a4a04a4e44831458a41852082102),(3,p 0x195494a4318c)] ?_
  decide +kernel

theorem step47480 : Forces 13 101 9 [4,1,0,8,6,0,3,7,0,0,0,2] [] Required := by
  refine priced 9999 [(222,p 0x65964c4a05a4e4c831441882c518828c2),(222,p 0x65964b4a0524e44831441882c518828c2),(445,p 0x65964a4a0524e44831441882c518828c2),(222,p 0x65964a4a0524e44831439882c518828c2),(222,p 0x2e5294)] ?_
  decide +kernel

theorem step47481 : Forces 13 101 9 [4,1,0,0,6,8,3,7,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x32cb26250252712930f2c518828c2),(1,p 0x19659252812938d24418820c2),(1,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step47482 : Forces 13 101 9 [4,1,0,0,6,0,3,7,8,0,0,2] [] Required := by
  refine priced 10003 [(171,p 0x659314918a40c51c992628f2c518828c2),(684,p 0x659314916a40a51c992628f2c518828c2),(171,p 0x659314916a40a51c990628b2c518828c2),(85,p 0x64a52878c62891c318818c2),(171,p 0x3252941c318818c2)] ?_
  decide +kernel

theorem step97398 : Forces 13 101 10 [4,1,0,0,6,0,3,7,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step97399 : Forces 13 101 10 [4,1,9,0,6,0,3,7,0,8,0,2] [] Required := by
  refine collision 1 3 6 8 10 ?_
  decide +kernel

theorem step97400 : Forces 13 101 10 [4,1,0,9,6,0,3,7,0,8,0,2] [] Required := by
  refine priced 10001 [(556,p 0x3262d464c4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a04a4e44831439882c518828c2),(2222,p 0x5ad6)] ?_
  decide +kernel

theorem step97401 : Forces 13 101 10 [4,1,0,0,6,9,3,7,0,8,0,2] [] Required := by
  refine priced 10005 [(385,p 0x3262d464c4a0624e29261492913c718830c2),(769,p 0x64c5a8a92940d1c318818c2),(769,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step97402 : Forces 13 101 10 [4,1,0,0,6,0,3,7,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step347050 : Forces 13 101 13 [4,1,0,0,6,0,3,7,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step347051 : Forces 13 101 13 [4,1,12,0,6,0,3,7,0,8,9,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step347052 : Forces 13 101 13 [4,1,0,12,6,0,3,7,0,8,9,2] [] Required := by
  refine priced 20 [(1,p 0x64c4a05a4e4c8314418834618828c2),(1,p 0x64a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step347053 : Forces 13 101 13 [4,1,0,0,6,12,3,7,0,8,9,2] [] Required := by
  refine priced 9999 [(588,p 0x64c4a0524e252612929134618828c2),(588,p 0xa92940b1c318818c2),(589,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step347054 : Forces 13 101 13 [4,1,0,0,6,0,3,7,12,8,9,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step250053 : Forces 13 101 12 [4,1,0,0,6,0,3,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step347050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347051⟩, step347052⟩, True.intro⟩, step347053⟩, True.intro⟩, True.intro⟩, step347054⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163295 : Forces 13 101 11 [4,1,0,0,6,0,3,7,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step250053
  decide +kernel

theorem step97403 : Forces 13 101 10 [4,1,0,0,6,0,3,7,0,8,9,2] [] Required := by
  refine advance 6 8 ?_ step163295
  decide +kernel

theorem step47483 : Forces 13 101 9 [4,1,0,0,6,0,3,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step97398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97399⟩, step97400⟩, True.intro⟩, step97401⟩, True.intro⟩, True.intro⟩, step97402⟩, True.intro⟩, step97403⟩, True.intro⟩
  decide +kernel

theorem step47484 : Forces 13 101 9 [4,1,0,0,6,0,3,7,0,0,8,2] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step20717 : Forces 13 101 8 [4,1,0,0,6,0,3,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step47478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47479⟩, step47480⟩, True.intro⟩, step47481⟩, True.intro⟩, True.intro⟩, step47482⟩, step47483⟩, step47484⟩, True.intro⟩
  decide +kernel

theorem step47485 : Forces 13 101 9 [4,1,0,0,6,0,3,0,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step47486 : Forces 13 101 9 [4,1,8,0,6,0,3,0,7,0,0,2] [] Required := by
  refine priced 10002 [(156,p 0x65931492a520e4c831478a41852082902),(469,p 0x65931492a520e4c831468a41852082902),(156,p 0x65931492a4a0e4c831468a41852082902),(313,p 0x65931492a4a0e44731468a41852082902),(1250,p 0xc94a508420318c),(468,p 0x64a528318c)] ?_
  decide +kernel

theorem step47487 : Forces 13 101 9 [4,1,0,8,6,0,3,0,7,0,0,2] [] Required := by
  refine priced 10001 [(90,p 0x659314932620e54931449883c718830c2),(451,p 0x659314932520e4c831439882c518828c2),(585,p 0x65931492a4a0e44731439882c518820c2),(225,p 0x64a528318c)] ?_
  decide +kernel

theorem step47488 : Forces 13 101 9 [4,1,0,0,6,8,3,0,7,0,0,2] [] Required := by
  refine priced 9999 [(476,p 0x659314932620e29061482913c718838c2),(476,p 0x1964a524990838b1c318818c2),(477,p 0x19314a10840b1c318818c2)] ?_
  decide +kernel

theorem step47489 : Forces 13 101 9 [4,1,0,0,6,0,3,8,7,0,0,2] [] Required := by
  refine priced 10003 [(171,p 0x659314918a40c51c992628f2c518828c2),(684,p 0x659314916a40a51c992628f2c518828c2),(171,p 0x659314916a40a51c990628b2c518828c2),(85,p 0x64a52878c62891c318818c2),(171,p 0x3252941c318818c2)] ?_
  decide +kernel

theorem step47490 : Forces 13 101 9 [4,1,0,0,6,0,3,0,7,8,0,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5a862d254a41c890628f2c518828c2),(834,p 0x64c5a862d24c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step97404 : Forces 13 101 10 [4,1,0,0,6,0,3,0,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step97405 : Forces 13 101 10 [4,1,9,0,6,0,3,0,7,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step97406 : Forces 13 101 10 [4,1,0,9,6,0,3,0,7,0,8,2] [] Required := by
  refine priced 9997 [(238,p 0x19314932520e4c831439882c518828c2),(238,p 0x1931492a520e4c831439882c518828c2),(238,p 0x1931492a520e4c831439882c518820c2),(238,p 0x1931492a4a0e4c831439882c518820c2),(238,p 0x1931492a4a0e3c731439882c518820c2),(477,p 0x5294)] ?_
  decide +kernel

theorem step97407 : Forces 13 101 10 [4,1,0,0,6,9,3,0,7,0,8,2] [] Required := by
  refine priced 10000 [(476,p 0x19314932620e29061282913c718838c2),(476,p 0x64a524990838b1c318818c2),(477,p 0x64a524890838b1c318818c2)] ?_
  decide +kernel

theorem step97408 : Forces 13 101 10 [4,1,0,0,6,0,3,9,7,0,8,2] [] Required := by
  refine priced 20 [(2,p 0x19314918a40a51c992628f2c518828c2),(1,p 0xe18c4)] ?_
  decide +kernel

theorem step97409 : Forces 13 101 10 [4,1,0,0,6,0,3,0,7,9,8,2] [] Required := by
  refine priced 11 [(1,p 0x54a41c88e628f2c518820c2),(1,p 0x4c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step47491 : Forces 13 101 9 [4,1,0,0,6,0,3,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step97404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97405⟩, step97406⟩, True.intro⟩, step97407⟩, True.intro⟩, step97408⟩, True.intro⟩, step97409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20718 : Forces 13 101 8 [4,1,0,0,6,0,3,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step47485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47486⟩, step47487⟩, True.intro⟩, step47488⟩, True.intro⟩, step47489⟩, True.intro⟩, step47490⟩, step47491⟩, True.intro⟩
  decide +kernel

theorem step47492 : Forces 13 101 9 [4,1,0,0,6,0,3,0,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step47493 : Forces 13 101 9 [4,1,8,0,6,0,3,0,0,7,0,2] [] Required := by
  refine priced 10003 [(1053,p 0x64c5a8caa520e44831468a41852082902),(526,p 0x64c5a8aa2420e3c73142108),(526,p 0x62d64c8420318c)] ?_
  decide +kernel

theorem step47494 : Forces 13 101 9 [4,1,0,8,6,0,3,0,0,7,0,2] [] Required := by
  refine priced 10000 [(278,p 0x64c5a8cb2520e4c831441882c518828c2),(833,p 0x64c5a8caa520e44831439882c518828c2),(278,p 0x18b5894a4318c),(278,p 0xc5ac318c)] ?_
  decide +kernel

theorem step47495 : Forces 13 101 9 [4,1,0,0,6,8,3,0,0,7,0,2] [] Required := by
  refine priced 9998 [(256,p 0x64c5a8cb2620e2d061482913c718838c2),(257,p 0x64c5a8caa4a0e210610828f24418820c2),(256,p 0x3262d4655250710830f24418820c2),(1026,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step97410 : Forces 13 101 10 [4,1,0,0,6,0,3,8,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step97411 : Forces 13 101 10 [4,1,9,0,6,0,3,8,0,7,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d464a4a0524e44831468a41852082902),(1,p 0x3262d454a4a04a4e44831458a41852082102),(3,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step97412 : Forces 13 101 10 [4,1,0,9,6,0,3,8,0,7,0,2] [] Required := by
  refine priced 10001 [(556,p 0x3262d464c4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a04a4e44831439882c518828c2),(2222,p 0x5ad6)] ?_
  decide +kernel

theorem step97413 : Forces 13 101 10 [4,1,0,0,6,9,3,8,0,7,0,2] [] Required := by
  refine priced 10005 [(385,p 0x3262d464c4a0624e29261492913c718830c2),(769,p 0x64c5a8a92940d1c318818c2),(769,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step97414 : Forces 13 101 10 [4,1,0,0,6,0,3,8,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step97415 : Forces 13 101 10 [4,1,0,0,6,0,3,8,0,7,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step47496 : Forces 13 101 9 [4,1,0,0,6,0,3,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step97410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97411⟩, step97412⟩, True.intro⟩, step97413⟩, True.intro⟩, True.intro⟩, step97414⟩, True.intro⟩, step97415⟩, True.intro⟩
  decide +kernel

theorem step47497 : Forces 13 101 9 [4,1,0,0,6,0,3,0,8,7,0,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5a862d254a41c890628f2c518828c2),(834,p 0x64c5a862d24c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step97416 : Forces 13 101 10 [4,1,0,0,6,0,3,0,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step97417 : Forces 13 101 10 [4,1,9,0,6,0,3,0,0,7,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step97418 : Forces 13 101 10 [4,1,0,9,6,0,3,0,0,7,8,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step97419 : Forces 13 101 10 [4,1,0,0,6,9,3,0,0,7,8,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step250054 : Forces 13 101 12 [4,1,0,0,6,0,3,9,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step250055 : Forces 13 101 12 [4,1,11,0,6,0,3,9,0,7,8,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step250056 : Forces 13 101 12 [4,1,0,11,6,0,3,9,0,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step250057 : Forces 13 101 12 [4,1,0,0,6,11,3,9,0,7,8,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step250058 : Forces 13 101 12 [4,1,0,0,6,0,3,9,11,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step163296 : Forces 13 101 11 [4,1,0,0,6,0,3,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step250054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250055⟩, step250056⟩, True.intro⟩, step250057⟩, True.intro⟩, True.intro⟩, step250058⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97420 : Forces 13 101 10 [4,1,0,0,6,0,3,9,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step163296
  decide +kernel

theorem step97421 : Forces 13 101 10 [4,1,0,0,6,0,3,0,9,7,8,2] [] Required := by
  refine priced 11 [(1,p 0x54a41c88e628f2c518820c2),(1,p 0x4c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step47498 : Forces 13 101 9 [4,1,0,0,6,0,3,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step97416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97417⟩, step97418⟩, True.intro⟩, step97419⟩, True.intro⟩, step97420⟩, step97421⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20719 : Forces 13 101 8 [4,1,0,0,6,0,3,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step47492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47493⟩, step47494⟩, True.intro⟩, step47495⟩, True.intro⟩, step47496⟩, step47497⟩, True.intro⟩, step47498⟩, True.intro⟩
  decide +kernel

theorem step47499 : Forces 13 101 9 [4,1,0,0,6,0,3,0,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step47500 : Forces 13 101 9 [4,1,8,0,6,0,3,0,0,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step47501 : Forces 13 101 9 [4,1,0,8,6,0,3,0,0,0,7,2] [] Required := by
  refine priced 10003 [(220,p 0x32cb2620e4c831441882c518828c2),(110,p 0x32caa520e44831439882c518828c2),(769,p 0x32caa4a0e44831439882c518820c2),(110,p 0x32caa4a0e44731439882c518820c2),(110,p 0x2a4a52)] ?_
  decide +kernel

theorem step47502 : Forces 13 101 9 [4,1,0,0,6,8,3,0,0,0,7,2] [] Required := by
  refine priced 10001 [(43,p 0x32cb2620e31061882933c718838c2),(427,p 0x32cb2620e29061282913c718838c2),(256,p 0xcaa990838b1c318818c2),(471,p 0xcaa890838b1c318818c2),(256,p 0xca6890838b1c318818c2),(726,p 0x4a52)] ?_
  decide +kernel

theorem step163297 : Forces 13 101 11 [4,1,0,0,6,0,3,8,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step163298 : Forces 13 101 11 [4,1,10,0,6,0,3,8,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step163299 : Forces 13 101 11 [4,1,0,10,6,0,3,8,0,0,7,2] [] Required := by
  refine priced 10001 [(556,p 0x1964c4a0524e4c831441882c518828c2),(555,p 0x1964a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step163300 : Forces 13 101 11 [4,1,0,0,6,10,3,8,0,0,7,2] [] Required := by
  refine priced 9999 [(196,p 0x1964c4a0624e292612929134618828c2),(392,p 0x1964c4a0524e252612929134618828c2),(1177,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step163301 : Forces 13 101 11 [4,1,0,0,6,0,3,8,10,0,7,2] [] Required := by
  refine priced 10001 [(130,p 0x19314918a40b51c992629134618828c2),(779,p 0x19314918a40b51c992628f2c518828c2),(520,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step347055 : Forces 13 101 13 [4,1,0,0,6,0,3,8,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step347056 : Forces 13 101 13 [4,1,12,0,6,0,3,8,0,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step402892 : Forces 13 101 14 [4,1,0,12,6,0,3,8,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step402893 : Forces 13 101 14 [4,1,13,12,6,0,3,8,0,10,7,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step402894 : Forces 13 101 14 [4,1,0,12,6,13,3,8,0,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step402895 : Forces 13 101 14 [4,1,0,12,6,0,3,8,13,10,7,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step347057 : Forces 13 101 13 [4,1,0,12,6,0,3,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step402892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402893⟩, True.intro⟩, True.intro⟩, step402894⟩, True.intro⟩, True.intro⟩, step402895⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347058 : Forces 13 101 13 [4,1,0,0,6,12,3,8,0,10,7,2] [] Required := by
  refine priced 10000 [(1667,p 0x15252812938b1c318818c2),(1666,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step347059 : Forces 13 101 13 [4,1,0,0,6,0,3,8,12,10,7,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step250059 : Forces 13 101 12 [4,1,0,0,6,0,3,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step347055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347056⟩, step347057⟩, True.intro⟩, step347058⟩, True.intro⟩, True.intro⟩, step347059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163302 : Forces 13 101 11 [4,1,0,0,6,0,3,8,0,10,7,2] [] Required := by
  refine advance 6 8 ?_ step250059
  decide +kernel

theorem step97422 : Forces 13 101 10 [4,1,0,0,6,0,3,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step163297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163298⟩, step163299⟩, True.intro⟩, step163300⟩, True.intro⟩, True.intro⟩, step163301⟩, step163302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47503 : Forces 13 101 9 [4,1,0,0,6,0,3,8,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step97422
  decide +kernel

theorem step163303 : Forces 13 101 11 [4,1,0,0,6,0,3,0,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step347060 : Forces 13 101 13 [4,1,10,0,6,0,3,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step347061 : Forces 13 101 13 [4,1,10,12,6,0,3,0,8,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step347062 : Forces 13 101 13 [4,1,10,0,6,12,3,0,8,0,7,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step347063 : Forces 13 101 13 [4,1,10,0,6,0,3,12,8,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step347064 : Forces 13 101 13 [4,1,10,0,6,0,3,0,8,12,7,2] [] Required := by
  refine priced 4 [(1,p 0x1325071e398a2c420c2104)] ?_
  decide +kernel

theorem step250060 : Forces 13 101 12 [4,1,10,0,6,0,3,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step347060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step347061⟩, True.intro⟩, step347062⟩, True.intro⟩, step347063⟩, True.intro⟩, step347064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163304 : Forces 13 101 11 [4,1,10,0,6,0,3,0,8,0,7,2] [] Required := by
  refine advance 1 3 ?_ step250060
  decide +kernel

theorem step163305 : Forces 13 101 11 [4,1,0,10,6,0,3,0,8,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x1931492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step250061 : Forces 13 101 12 [4,1,0,0,6,10,3,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step250062 : Forces 13 101 12 [4,1,11,0,6,10,3,0,8,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step250063 : Forces 13 101 12 [4,1,0,11,6,10,3,0,8,0,7,2] [] Required := by
  refine priced 10002 [(714,p 0x64c524a948389418420a2c518820c2),(715,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step250064 : Forces 13 101 12 [4,1,0,0,6,10,3,11,8,0,7,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step250065 : Forces 13 101 12 [4,1,0,0,6,10,3,0,8,11,7,2] [] Required := by
  refine collision 4 7 8 10 19 ?_
  decide +kernel

theorem step163306 : Forces 13 101 11 [4,1,0,0,6,10,3,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step250061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250062⟩, step250063⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250064⟩, True.intro⟩, step250065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163307 : Forces 13 101 11 [4,1,0,0,6,0,3,10,8,0,7,2] [] Required := by
  refine priced 10000 [(333,p 0x19314918a40c51c992628f2c518828c2),(667,p 0x19314916a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step250066 : Forces 13 101 12 [4,1,0,0,6,0,3,0,8,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step250067 : Forces 13 101 12 [4,1,11,0,6,0,3,0,8,10,7,2] [] Required := by
  refine priced 4 [(1,p 0x1325071e398a2c420c2104)] ?_
  decide +kernel

theorem step250068 : Forces 13 101 12 [4,1,0,11,6,0,3,0,8,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step250069 : Forces 13 101 12 [4,1,0,0,6,11,3,0,8,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step250070 : Forces 13 101 12 [4,1,0,0,6,0,3,11,8,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step163308 : Forces 13 101 11 [4,1,0,0,6,0,3,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step250066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250067⟩, step250068⟩, True.intro⟩, step250069⟩, True.intro⟩, step250070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97423 : Forces 13 101 10 [4,1,0,0,6,0,3,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step163303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163304⟩, step163305⟩, True.intro⟩, step163306⟩, True.intro⟩, step163307⟩, True.intro⟩, step163308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47504 : Forces 13 101 9 [4,1,0,0,6,0,3,0,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step97423
  decide +kernel

theorem step163309 : Forces 13 101 11 [4,1,0,0,6,0,3,0,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step163310 : Forces 13 101 11 [4,1,10,0,6,0,3,0,0,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step250071 : Forces 13 101 12 [4,1,0,10,6,0,3,0,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step250072 : Forces 13 101 12 [4,1,11,10,6,0,3,0,0,8,7,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step250073 : Forces 13 101 12 [4,1,0,10,6,11,3,0,0,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step347065 : Forces 13 101 13 [4,1,0,10,6,0,3,11,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step347066 : Forces 13 101 13 [4,1,12,10,6,0,3,11,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step347067 : Forces 13 101 13 [4,1,0,10,6,12,3,11,0,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step347068 : Forces 13 101 13 [4,1,0,10,6,0,3,11,12,8,7,2] [] Required := by
  refine priced 20 [(1,p 0x4c8314418834618828c2),(1,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step250074 : Forces 13 101 12 [4,1,0,10,6,0,3,11,0,8,7,2] [] Required := by
  refine splitGap ?_ step347065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347066⟩, True.intro⟩, True.intro⟩, step347067⟩, True.intro⟩, True.intro⟩, step347068⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347069 : Forces 13 101 13 [4,1,0,10,6,0,3,0,11,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step347070 : Forces 13 101 13 [4,1,12,10,6,0,3,0,11,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step347071 : Forces 13 101 13 [4,1,0,10,6,12,3,0,11,8,7,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step347072 : Forces 13 101 13 [4,1,0,10,6,0,3,12,11,8,7,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step250075 : Forces 13 101 12 [4,1,0,10,6,0,3,0,11,8,7,2] [] Required := by
  refine splitGap ?_ step347069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347070⟩, True.intro⟩, True.intro⟩, step347071⟩, True.intro⟩, step347072⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163311 : Forces 13 101 11 [4,1,0,10,6,0,3,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step250071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250072⟩, True.intro⟩, True.intro⟩, step250073⟩, True.intro⟩, step250074⟩, step250075⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163312 : Forces 13 101 11 [4,1,0,0,6,10,3,0,0,8,7,2] [] Required := by
  refine priced 2 [(1,p 0x1544841c58e18c4)] ?_
  decide +kernel

theorem step250076 : Forces 13 101 12 [4,1,0,0,6,0,3,10,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step250077 : Forces 13 101 12 [4,1,11,0,6,0,3,10,0,8,7,2] [] Required := by
  refine priced 1 [(1,p 0x1294863182108)] ?_
  decide +kernel

theorem step250078 : Forces 13 101 12 [4,1,0,11,6,0,3,10,0,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step250079 : Forces 13 101 12 [4,1,0,0,6,11,3,10,0,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step250080 : Forces 13 101 12 [4,1,0,0,6,0,3,10,11,8,7,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step163313 : Forces 13 101 11 [4,1,0,0,6,0,3,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step250076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250077⟩, step250078⟩, True.intro⟩, step250079⟩, True.intro⟩, True.intro⟩, step250080⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250081 : Forces 13 101 12 [4,1,0,0,6,0,3,0,10,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step250082 : Forces 13 101 12 [4,1,11,0,6,0,3,0,10,8,7,2] [] Required := by
  refine priced 11 [(1,p 0x2a4a0e3c731458841842082102),(1,p 0x1321071e398a2c420c2104),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step250083 : Forces 13 101 12 [4,1,0,11,6,0,3,0,10,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step250084 : Forces 13 101 12 [4,1,0,0,6,11,3,0,10,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step250085 : Forces 13 101 12 [4,1,0,0,6,0,3,11,10,8,7,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step163314 : Forces 13 101 11 [4,1,0,0,6,0,3,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step250081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250082⟩, step250083⟩, True.intro⟩, step250084⟩, True.intro⟩, step250085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97424 : Forces 13 101 10 [4,1,0,0,6,0,3,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step163309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163310⟩, step163311⟩, True.intro⟩, step163312⟩, True.intro⟩, step163313⟩, step163314⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47505 : Forces 13 101 9 [4,1,0,0,6,0,3,0,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step97424
  decide +kernel

theorem step20720 : Forces 13 101 8 [4,1,0,0,6,0,3,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step47499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47500⟩, step47501⟩, True.intro⟩, step47502⟩, True.intro⟩, step47503⟩, step47504⟩, step47505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9251 : Forces 13 101 7 [4,1,0,0,6,0,3,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step20713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20714⟩, step20715⟩, True.intro⟩, step20716⟩, True.intro⟩, step20717⟩, step20718⟩, step20719⟩, step20720⟩, True.intro⟩
  decide +kernel

theorem step20721 : Forces 13 101 8 [4,1,0,0,0,6,3,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c4a0c44f2c518828c2),(1,p 0x196594c941c420c3cd24418820c2),(1,p 0xcb29a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step20722 : Forces 13 101 8 [4,1,7,0,0,6,3,0,0,0,0,2] [] Required := by
  refine priced 10003 [(67,p 0xcb2cb2520e29062678e41872083902),(600,p 0xcb2ca64a0e21061e68841842082102),(1066,p 0xcb2aa64a0e21061e58841842082102),(800,p 0x6554c8420314a)] ?_
  decide +kernel

theorem step20723 : Forces 13 101 8 [4,1,0,7,0,6,3,0,0,0,0,2] [] Required := by
  refine priced 10003 [(556,p 0xcb2caa4a0e25061e394824418820c2),(1111,p 0xcb2ba64a0e21061e394824418820c2),(555,p 0x5ca5284210)] ?_
  decide +kernel

theorem step20724 : Forces 13 101 8 [4,1,0,0,7,6,3,0,0,0,0,2] [] Required := by
  refine priced 10003 [(521,p 0xcb2cb2620e29061482913c718838c2),(104,p 0x32cae890838b1c318818c2),(312,p 0x32caa890838b1c318818c2),(1,p 0x32baa89083891c318818c2),(312,p 0xcaea9084091c318818c2)] ?_
  decide +kernel

theorem step20725 : Forces 13 101 8 [4,1,0,0,0,6,3,7,0,0,0,2] [] Required := by
  refine priced 9999 [(123,p 0xcb2c98940b49c524c4d134618830c2),(741,p 0xcb2b94940949c4a4c44d24418820c2),(371,p 0x65954a4a04a4e3cd24418820c2),(617,p 0x32ca64a5034b1c318818c2),(370,p 0x5ca5282108)] ?_
  decide +kernel

theorem step20726 : Forces 13 101 8 [4,1,0,0,0,6,3,0,7,0,0,2] [] Required := by
  refine priced 10006 [(49,p 0xcb2629264c41c620c5513c718838c2),(291,p 0xcb262924c941c4a0c44f24418820c2),(388,p 0xcb262924c941c4a0c44d24418820c2),(486,p 0xcb262924c941c420c3cd24418820c2),(339,p 0xcb262924c941c420c3cd24418818c2),(195,p 0x64a52842103c91c318818c2)] ?_
  decide +kernel

theorem step20727 : Forces 13 101 8 [4,1,0,0,0,6,3,0,0,7,0,2] [] Required := by
  refine priced 10002 [(625,p 0xc98b51954941c420c44f24418820c2),(313,p 0xc98b51954941c420c3cd24418820c2),(312,p 0xc98b5194c941c420c3cd24418820c2),(313,p 0xc98b5154c841c420c3cd24418818c2),(312,p 0xc98b51544841c420c3c91c318818c2)] ?_
  decide +kernel

theorem step20728 : Forces 13 101 8 [4,1,0,0,0,6,3,0,0,0,7,2] [] Required := by
  refine collision 5 7 10 12 9 ?_
  decide +kernel

theorem step9252 : Forces 13 101 7 [4,1,0,0,0,6,3,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step20721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20722⟩, step20723⟩, step20724⟩, True.intro⟩, True.intro⟩, step20725⟩, step20726⟩, step20727⟩, step20728⟩, True.intro⟩
  decide +kernel

end Pure13L101
