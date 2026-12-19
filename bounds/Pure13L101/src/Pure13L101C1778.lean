import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step19752 : Forces 13 101 8 [2,1,0,0,5,0,6,0,0,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c990628f2c518828c2),(1,p 0x196594c941c88e628d24418820c2),(1,p 0x196534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step19753 : Forces 13 101 8 [2,1,7,0,5,0,6,0,0,0,0,4] [] Required := by
  refine priced 10000 [(119,p 0xcb2cb2620e54931478e41872083902),(476,p 0xcb2caa520e44831468a41852082902),(476,p 0xcb2ba64a0e44731458a41842082102),(239,p 0x65955321071e398a2c420c2104),(1309,p 0x6554c8420318c)] ?_
  decide +kernel

theorem step19754 : Forces 13 101 8 [2,1,0,7,5,0,6,0,0,0,0,4] [] Required := by
  refine priced 10002 [(95,p 0xcb2cb2620e54931449883c718838c2),(572,p 0xcb2cb24a0e4c831439882c518828c2),(381,p 0xcb2caa4a0e44831439882c518828c2),(952,p 0x2e5294)] ?_
  decide +kernel

theorem step19755 : Forces 13 101 8 [2,1,0,0,5,7,6,0,0,0,0,4] [] Required := by
  refine priced 9999 [(476,p 0xcb2cb25a0e29061282913c718838c2),(714,p 0x32cae990838b1c318818c2),(239,p 0x32ca6990838b1c318818c2)] ?_
  decide +kernel

theorem step44409 : Forces 13 101 9 [2,1,0,0,5,0,6,7,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step44410 : Forces 13 101 9 [2,1,8,0,5,0,6,7,0,0,0,4] [] Required := by
  refine priced 9 [(1,p 0x65964a4a0524e4c831468a41852082902),(1,p 0x5ca528318c)] ?_
  decide +kernel

theorem step44411 : Forces 13 101 9 [2,1,0,8,5,0,6,7,0,0,0,4] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step44412 : Forces 13 101 9 [2,1,0,0,5,8,6,7,0,0,0,4] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step44413 : Forces 13 101 9 [2,1,0,0,5,0,6,7,8,0,0,4] [] Required := by
  refine priced 9996 [(345,p 0x659314918a40b51c992628f2c518828c2),(345,p 0x659314916a40a51c992628f2c518828c2),(344,p 0x659314916a40a51c992628d2c518828c2),(345,p 0x2d6b0e18c4)] ?_
  decide +kernel

theorem step91547 : Forces 13 101 10 [2,1,0,0,5,0,6,7,0,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step91548 : Forces 13 101 10 [2,1,9,0,5,0,6,7,0,8,0,4] [] Required := by
  refine priced 9 [(1,p 0x3262d45ca4a0524e44831468a41852082902),(2,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step91549 : Forces 13 101 10 [2,1,0,9,5,0,6,7,0,8,0,4] [] Required := by
  refine priced 10005 [(152,p 0x3262d464c4a0524e4c8314418834618830c2),(606,p 0x3262d464c4a04a4e4c831439882c518828c2),(151,p 0x3262d464b4a04a4e4c831439882c518828c2),(152,p 0x3262d45ca4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step91550 : Forces 13 101 10 [2,1,0,0,5,9,6,7,0,8,0,4] [] Required := by
  refine priced 9999 [(278,p 0x3262d464c4a0624e2d2614929344818840c2),(166,p 0x3262d464c4a0624e29261492912c518828c2),(1167,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step91551 : Forces 13 101 10 [2,1,0,0,5,0,6,7,9,8,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step91552 : Forces 13 101 10 [2,1,0,0,5,0,6,7,0,8,9,4] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step44414 : Forces 13 101 9 [2,1,0,0,5,0,6,7,0,8,0,4] [] Required := by
  refine splitGap ?_ step91547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91548⟩, step91549⟩, True.intro⟩, step91550⟩, True.intro⟩, True.intro⟩, step91551⟩, True.intro⟩, step91552⟩, True.intro⟩
  decide +kernel

theorem step91553 : Forces 13 101 10 [2,1,0,0,5,0,6,7,0,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step91554 : Forces 13 101 10 [2,1,9,0,5,0,6,7,0,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step91555 : Forces 13 101 10 [2,1,0,9,5,0,6,7,0,0,8,4] [] Required := by
  refine priced 10001 [(556,p 0x1964c4a0524e4c831441882c518828c2),(555,p 0x1964a4a04a4e44831439882c518828c2),(556,p 0x5294)] ?_
  decide +kernel

theorem step91556 : Forces 13 101 10 [2,1,0,0,5,9,6,7,0,0,8,4] [] Required := by
  refine priced 10006 [(222,p 0x1964c4a0624e2d2614929134618830c2),(334,p 0x1964c4a0524e252612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step91557 : Forces 13 101 10 [2,1,0,0,5,0,6,7,9,0,8,4] [] Required := by
  refine priced 10003 [(417,p 0x19314918a40a51c992628f2c518828c2),(208,p 0xc98a48c520990628f2c518828c2),(417,p 0xc98a48c520990628d2c518828c2),(208,p 0x294a1a318a1c318818c2)] ?_
  decide +kernel

theorem step155014 : Forces 13 101 11 [2,1,0,0,5,0,6,7,0,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step155015 : Forces 13 101 11 [2,1,10,0,5,0,6,7,0,9,8,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step155016 : Forces 13 101 11 [2,1,0,10,5,0,6,7,0,9,8,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step155017 : Forces 13 101 11 [2,1,0,0,5,10,6,7,0,9,8,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step155018 : Forces 13 101 11 [2,1,0,0,5,0,6,7,10,9,8,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step91558 : Forces 13 101 10 [2,1,0,0,5,0,6,7,0,9,8,4] [] Required := by
  refine splitGap ?_ step155014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155015⟩, step155016⟩, True.intro⟩, step155017⟩, True.intro⟩, True.intro⟩, step155018⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44415 : Forces 13 101 9 [2,1,0,0,5,0,6,7,0,0,8,4] [] Required := by
  refine splitGap ?_ step91553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91554⟩, step91555⟩, True.intro⟩, step91556⟩, True.intro⟩, True.intro⟩, step91557⟩, step91558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19756 : Forces 13 101 8 [2,1,0,0,5,0,6,7,0,0,0,4] [] Required := by
  refine splitGap ?_ step44409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44410⟩, step44411⟩, True.intro⟩, step44412⟩, True.intro⟩, True.intro⟩, step44413⟩, step44414⟩, step44415⟩, True.intro⟩
  decide +kernel

theorem step44416 : Forces 13 101 9 [2,1,0,0,5,0,6,0,7,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step44417 : Forces 13 101 9 [2,1,8,0,5,0,6,0,7,0,0,4] [] Required := by
  refine priced 10000 [(556,p 0x65931492a520e4c831468a41852082902),(277,p 0x65931492a4a0e4c831468a41852082902),(278,p 0x65931492a4a0e44731468a41852082902),(1111,p 0xc94a508420318c),(556,p 0x64a528318c)] ?_
  decide +kernel

theorem step44418 : Forces 13 101 9 [2,1,0,8,5,0,6,0,7,0,0,4] [] Required := by
  refine priced 10002 [(128,p 0x659314932620e54a31449883c718838c2),(577,p 0x6593149324a0e4c831439882c518828c2),(321,p 0x65931492a4a0e44731439882c518828c2)] ?_
  decide +kernel

theorem step44419 : Forces 13 101 9 [2,1,0,0,5,8,6,0,7,0,0,4] [] Required := by
  refine priced 10002 [(222,p 0x659314932620e29061482913c718838c2),(445,p 0x65931492a4a0e250610828f2c518828c2),(222,p 0x1964b524990838b1c318818c2),(667,p 0x1964a524990838b1c318818c2)] ?_
  decide +kernel

theorem step44420 : Forces 13 101 9 [2,1,0,0,5,0,6,8,7,0,0,4] [] Required := by
  refine priced 9996 [(345,p 0x659314918a40b51c992628f2c518828c2),(345,p 0x659314916a40a51c992628f2c518828c2),(344,p 0x659314916a40a51c992628d2c518828c2),(345,p 0x2d6b0e18c4)] ?_
  decide +kernel

theorem step44421 : Forces 13 101 9 [2,1,0,0,5,0,6,0,7,8,0,4] [] Required := by
  refine priced 10001 [(702,p 0x64c5a862d25ca41c990628f2c518828c2),(175,p 0x64c5a862d254941c78e628d2c518828c2),(702,p 0x64c5a85ad24c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step91559 : Forces 13 101 10 [2,1,0,0,5,0,6,0,7,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step91560 : Forces 13 101 10 [2,1,9,0,5,0,6,0,7,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step91561 : Forces 13 101 10 [2,1,0,9,5,0,6,0,7,0,8,4] [] Required := by
  refine priced 10001 [(769,p 0x1931492e520e4c831439882c518828c2),(385,p 0x1931492a4a0e44731439882c518820c2),(384,p 0xa528318c)] ?_
  decide +kernel

theorem step155019 : Forces 13 101 11 [2,1,0,0,5,9,6,0,7,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step155020 : Forces 13 101 11 [2,1,10,0,5,9,6,0,7,0,8,4] [] Required := by
  refine priced 10 [(1,p 0xc98a495250712830841478a41852082902),(2,p 0xa5284210)] ?_
  decide +kernel

theorem step155021 : Forces 13 101 11 [2,1,0,10,5,9,6,0,7,0,8,4] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step155022 : Forces 13 101 11 [2,1,0,0,5,9,6,10,7,0,8,4] [] Required := by
  refine priced 99 [(2,p 0x326292314816a38f34618830c2),(5,p 0x326292314814a38d2c518828c2),(3,p 0x19314918a40d2c518828c2),(1,p 0x91c318818c2)] ?_
  decide +kernel

theorem step236942 : Forces 13 101 12 [2,1,0,0,5,9,6,0,7,10,8,4] [11] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step236943 : Forces 13 101 12 [2,1,11,0,5,9,6,0,7,10,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step236944 : Forces 13 101 12 [2,1,0,11,5,9,6,0,7,10,8,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step236945 : Forces 13 101 12 [2,1,0,0,5,9,6,11,7,10,8,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step155023 : Forces 13 101 11 [2,1,0,0,5,9,6,0,7,10,8,4] [] Required := by
  refine splitGap ?_ step236942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236943⟩, step236944⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236945⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91562 : Forces 13 101 10 [2,1,0,0,5,9,6,0,7,0,8,4] [] Required := by
  refine splitGap ?_ step155019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155020⟩, step155021⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155022⟩, True.intro⟩, step155023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91563 : Forces 13 101 10 [2,1,0,0,5,0,6,9,7,0,8,4] [] Required := by
  refine priced 10001 [(309,p 0x19314918a40b51c992628f2c518828c2),(413,p 0x19314916a40a51c992628f2c518828c2),(309,p 0x19314916a40a51c990628d2c518828c2),(103,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step155024 : Forces 13 101 11 [2,1,0,0,5,0,6,0,7,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step155025 : Forces 13 101 11 [2,1,10,0,5,0,6,0,7,9,8,4] [] Required := by
  refine priced 9999 [(588,p 0x2a4a0e3c731468a41852082902),(2353,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step155026 : Forces 13 101 11 [2,1,0,10,5,0,6,0,7,9,8,4] [] Required := by
  refine priced 9999 [(833,p 0x2e520e4c831439882c518828c2),(278,p 0x2a4a0e44731439882c518828c2)] ?_
  decide +kernel

theorem step155027 : Forces 13 101 11 [2,1,0,0,5,10,6,0,7,9,8,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step155028 : Forces 13 101 11 [2,1,0,0,5,0,6,10,7,9,8,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step91564 : Forces 13 101 10 [2,1,0,0,5,0,6,0,7,9,8,4] [] Required := by
  refine splitGap ?_ step155024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155025⟩, step155026⟩, True.intro⟩, step155027⟩, True.intro⟩, step155028⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44422 : Forces 13 101 9 [2,1,0,0,5,0,6,0,7,0,8,4] [] Required := by
  refine splitGap ?_ step91559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91560⟩, step91561⟩, True.intro⟩, step91562⟩, True.intro⟩, step91563⟩, True.intro⟩, step91564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19757 : Forces 13 101 8 [2,1,0,0,5,0,6,0,7,0,0,4] [] Required := by
  refine splitGap ?_ step44416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44417⟩, step44418⟩, True.intro⟩, step44419⟩, True.intro⟩, step44420⟩, True.intro⟩, step44421⟩, step44422⟩, True.intro⟩
  decide +kernel

theorem step44423 : Forces 13 101 9 [2,1,0,0,5,0,6,0,0,7,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step44424 : Forces 13 101 9 [2,1,8,0,5,0,6,0,0,7,0,4] [] Required := by
  refine priced 20 [(2,p 0x64c5a8caa520e44831468a41852082902),(1,p 0x64c5a8aa2420e3c73142908),(2,p 0x62d64c8420318c)] ?_
  decide +kernel

theorem step44425 : Forces 13 101 9 [2,1,0,8,5,0,6,0,0,7,0,4] [] Required := by
  refine priced 51 [(3,p 0x64c5a8cae520e4c831441882c518828c2),(2,p 0x64c5a8caa4a0e44731439882c518828c2),(1,p 0x64c5a8caa4a0e447314398824418820c2)] ?_
  decide +kernel

theorem step44426 : Forces 13 101 9 [2,1,0,0,5,8,6,0,0,7,0,4] [] Required := by
  refine priced 10003 [(115,p 0x64c5a8cb2620e31061682933c718838c2),(345,p 0x64c5a8cb25a0e29061482913c718838c2),(1034,p 0x19316a2a890838b1c318818c2),(460,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step91565 : Forces 13 101 10 [2,1,0,0,5,0,6,8,0,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step91566 : Forces 13 101 10 [2,1,9,0,5,0,6,8,0,7,0,4] [] Required := by
  refine priced 9 [(1,p 0x3262d45ca4a0524e44831468a41852082902),(2,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step91567 : Forces 13 101 10 [2,1,0,9,5,0,6,8,0,7,0,4] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step91568 : Forces 13 101 10 [2,1,0,0,5,9,6,8,0,7,0,4] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step91569 : Forces 13 101 10 [2,1,0,0,5,0,6,8,9,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step155029 : Forces 13 101 11 [2,1,0,0,5,0,6,8,0,7,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step155030 : Forces 13 101 11 [2,1,10,0,5,0,6,8,0,7,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step155031 : Forces 13 101 11 [2,1,0,10,5,0,6,8,0,7,9,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step155032 : Forces 13 101 11 [2,1,0,0,5,10,6,8,0,7,9,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step155033 : Forces 13 101 11 [2,1,0,0,5,0,6,8,10,7,9,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step91570 : Forces 13 101 10 [2,1,0,0,5,0,6,8,0,7,9,4] [] Required := by
  refine splitGap ?_ step155029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155030⟩, step155031⟩, True.intro⟩, step155032⟩, True.intro⟩, True.intro⟩, step155033⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44427 : Forces 13 101 9 [2,1,0,0,5,0,6,8,0,7,0,4] [] Required := by
  refine splitGap ?_ step91565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91566⟩, step91567⟩, True.intro⟩, step91568⟩, True.intro⟩, True.intro⟩, step91569⟩, True.intro⟩, step91570⟩, True.intro⟩
  decide +kernel

theorem step44428 : Forces 13 101 9 [2,1,0,0,5,0,6,0,8,7,0,4] [] Required := by
  refine priced 10001 [(702,p 0x64c5a862d25ca41c990628f2c518828c2),(175,p 0x64c5a862d254941c78e628d2c518828c2),(702,p 0x64c5a85ad24c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step91571 : Forces 13 101 10 [2,1,0,0,5,0,6,0,0,7,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step91572 : Forces 13 101 10 [2,1,9,0,5,0,6,0,0,7,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step91573 : Forces 13 101 10 [2,1,0,9,5,0,6,0,0,7,8,4] [] Required := by
  refine priced 8 [(1,p 0xcaa520e44831439882c518820c2)] ?_
  decide +kernel

theorem step91574 : Forces 13 101 10 [2,1,0,0,5,9,6,0,0,7,8,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step91575 : Forces 13 101 10 [2,1,0,0,5,0,6,9,0,7,8,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step91576 : Forces 13 101 10 [2,1,0,0,5,0,6,0,9,7,8,4] [] Required := by
  refine priced 10000 [(833,p 0x5ca41c890628f2c518828c2),(834,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step44429 : Forces 13 101 9 [2,1,0,0,5,0,6,0,0,7,8,4] [] Required := by
  refine splitGap ?_ step91571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91572⟩, step91573⟩, True.intro⟩, step91574⟩, True.intro⟩, step91575⟩, step91576⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19758 : Forces 13 101 8 [2,1,0,0,5,0,6,0,0,7,0,4] [] Required := by
  refine splitGap ?_ step44423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44424⟩, step44425⟩, True.intro⟩, step44426⟩, True.intro⟩, step44427⟩, step44428⟩, True.intro⟩, step44429⟩, True.intro⟩
  decide +kernel

theorem step44430 : Forces 13 101 9 [2,1,0,0,5,0,6,0,0,0,7,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step44431 : Forces 13 101 9 [2,1,8,0,5,0,6,0,0,0,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step44432 : Forces 13 101 9 [2,1,0,8,5,0,6,0,0,0,7,4] [] Required := by
  refine priced 9 [(1,p 0x32cae4a0e44831439882c518828c2),(1,p 0x154c8420318c)] ?_
  decide +kernel

theorem step91577 : Forces 13 101 10 [2,1,0,0,5,8,6,0,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step91578 : Forces 13 101 10 [2,1,9,0,5,8,6,0,0,0,7,4] [] Required := by
  refine priced 4 [(1,p 0x6534c841c2908),(1,p 0x154c84202908)] ?_
  decide +kernel

theorem step91579 : Forces 13 101 10 [2,1,0,9,5,8,6,0,0,0,7,4] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step91580 : Forces 13 101 10 [2,1,0,0,5,8,6,9,0,0,7,4] [] Required := by
  refine priced 10006 [(222,p 0x1964c4a0624e2d2614929134618830c2),(334,p 0x1964c4a0524e252612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step155034 : Forces 13 101 11 [2,1,0,0,5,8,6,0,9,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step155035 : Forces 13 101 11 [2,1,10,0,5,8,6,0,9,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155036 : Forces 13 101 11 [2,1,0,10,5,8,6,0,9,0,7,4] [] Required := by
  refine priced 8 [(1,p 0x64c524a928389418420a2c518820c2)] ?_
  decide +kernel

theorem step155037 : Forces 13 101 11 [2,1,0,0,5,8,6,10,9,0,7,4] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step155038 : Forces 13 101 11 [2,1,0,0,5,8,6,0,9,10,7,4] [] Required := by
  refine collision 4 7 8 10 19 ?_
  decide +kernel

theorem step91581 : Forces 13 101 10 [2,1,0,0,5,8,6,0,9,0,7,4] [] Required := by
  refine splitGap ?_ step155034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155035⟩, step155036⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155037⟩, True.intro⟩, step155038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91582 : Forces 13 101 10 [2,1,0,0,5,8,6,0,0,9,7,4] [] Required := by
  refine priced 10000 [(1667,p 0x5d3210710830d1c318818c2),(1666,p 0x2a890838b1c318818c2)] ?_
  decide +kernel

theorem step44433 : Forces 13 101 9 [2,1,0,0,5,8,6,0,0,0,7,4] [] Required := by
  refine splitGap ?_ step91577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91578⟩, step91579⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91580⟩, step91581⟩, step91582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91583 : Forces 13 101 10 [2,1,0,0,5,0,6,8,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step91584 : Forces 13 101 10 [2,1,9,0,5,0,6,8,0,0,7,4] [] Required := by
  refine priced 10002 [(968,p 0x1964a4a04a4e44831468a41852082902),(645,p 0xca64a503c63142908),(645,p 0x1525291a318a),(645,p 0x2a4a52),(645,p 0x4a52)] ?_
  decide +kernel

theorem step91585 : Forces 13 101 10 [2,1,0,9,5,0,6,8,0,0,7,4] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step91586 : Forces 13 101 10 [2,1,0,0,5,9,6,8,0,0,7,4] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step91587 : Forces 13 101 10 [2,1,0,0,5,0,6,8,9,0,7,4] [] Required := by
  refine priced 10001 [(309,p 0x19314918a40b51c992628f2c518828c2),(413,p 0x19314916a40a51c992628f2c518828c2),(309,p 0x19314916a40a51c990628d2c518828c2),(103,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step155039 : Forces 13 101 11 [2,1,0,0,5,0,6,8,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step155040 : Forces 13 101 11 [2,1,10,0,5,0,6,8,0,9,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155041 : Forces 13 101 11 [2,1,0,10,5,0,6,8,0,9,7,4] [] Required := by
  refine priced 10000 [(139,p 0x64c4a05a4e4c831441882c518828c2),(417,p 0x64b4a0524e4c831441882c518828c2),(138,p 0x64b4a0524e44831439882c518828c2),(417,p 0x64a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step155042 : Forces 13 101 11 [2,1,0,0,5,10,6,8,0,9,7,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step155043 : Forces 13 101 11 [2,1,0,0,5,0,6,8,10,9,7,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step91588 : Forces 13 101 10 [2,1,0,0,5,0,6,8,0,9,7,4] [] Required := by
  refine splitGap ?_ step155039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155040⟩, step155041⟩, True.intro⟩, step155042⟩, True.intro⟩, True.intro⟩, step155043⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44434 : Forces 13 101 9 [2,1,0,0,5,0,6,8,0,0,7,4] [] Required := by
  refine splitGap ?_ step91583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91584⟩, step91585⟩, True.intro⟩, step91586⟩, True.intro⟩, True.intro⟩, step91587⟩, step91588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91589 : Forces 13 101 10 [2,1,0,0,5,0,6,0,8,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step91590 : Forces 13 101 10 [2,1,9,0,5,0,6,0,8,0,7,4] [] Required := by
  refine priced 9 [(1,p 0x1931492a4a0e44831468a41852082902),(2,p 0x14a508420318c)] ?_
  decide +kernel

theorem step91591 : Forces 13 101 10 [2,1,0,9,5,0,6,0,8,0,7,4] [] Required := by
  refine priced 10001 [(769,p 0x1931492e520e4c831439882c518828c2),(385,p 0x1931492a4a0e44731439882c518820c2),(384,p 0xa528318c)] ?_
  decide +kernel

theorem step155044 : Forces 13 101 11 [2,1,0,0,5,9,6,0,8,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step155045 : Forces 13 101 11 [2,1,10,0,5,9,6,0,8,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155046 : Forces 13 101 11 [2,1,0,10,5,9,6,0,8,0,7,4] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step155047 : Forces 13 101 11 [2,1,0,0,5,9,6,10,8,0,7,4] [] Required := by
  refine priced 10000 [(294,p 0x326292314814a38f34518828c2),(294,p 0x19314916a40f2c518828c2),(294,p 0x19314916a40d2c518828c2),(589,p 0xc94a48b1c318818c2)] ?_
  decide +kernel

theorem step155048 : Forces 13 101 11 [2,1,0,0,5,9,6,0,8,10,7,4] [] Required := by
  refine priced 3 [(1,p 0x990838d1c318818c2)] ?_
  decide +kernel

theorem step91592 : Forces 13 101 10 [2,1,0,0,5,9,6,0,8,0,7,4] [] Required := by
  refine splitGap ?_ step155044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155045⟩, step155046⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155047⟩, True.intro⟩, step155048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91593 : Forces 13 101 10 [2,1,0,0,5,0,6,9,8,0,7,4] [] Required := by
  refine priced 10001 [(309,p 0x19314918a40b51c992628f2c518828c2),(413,p 0x19314916a40a51c992628f2c518828c2),(309,p 0x19314916a40a51c990628d2c518828c2),(103,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step155049 : Forces 13 101 11 [2,1,0,0,5,0,6,0,8,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step155050 : Forces 13 101 11 [2,1,10,0,5,0,6,0,8,9,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155051 : Forces 13 101 11 [2,1,0,10,5,0,6,0,8,9,7,4] [] Required := by
  refine priced 9999 [(833,p 0x2e520e4c831439882c518828c2),(278,p 0x2a4a0e44731439882c518828c2),(556,p 0x318c)] ?_
  decide +kernel

theorem step155052 : Forces 13 101 11 [2,1,0,0,5,10,6,0,8,9,7,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step155053 : Forces 13 101 11 [2,1,0,0,5,0,6,10,8,9,7,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step91594 : Forces 13 101 10 [2,1,0,0,5,0,6,0,8,9,7,4] [] Required := by
  refine splitGap ?_ step155049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155050⟩, step155051⟩, True.intro⟩, step155052⟩, True.intro⟩, step155053⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44435 : Forces 13 101 9 [2,1,0,0,5,0,6,0,8,0,7,4] [] Required := by
  refine splitGap ?_ step91589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91590⟩, step91591⟩, True.intro⟩, step91592⟩, True.intro⟩, step91593⟩, True.intro⟩, step91594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91595 : Forces 13 101 10 [2,1,0,0,5,0,6,0,0,8,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step91596 : Forces 13 101 10 [2,1,9,0,5,0,6,0,0,8,7,4] [] Required := by
  refine priced 9999 [(833,p 0xcaa4a0e44731458a41852082902),(1667,p 0xaa2420e3c63142908),(833,p 0x4c8420318c)] ?_
  decide +kernel

theorem step91597 : Forces 13 101 10 [2,1,0,9,5,0,6,0,0,8,7,4] [] Required := by
  refine priced 9999 [(694,p 0xcae520e4c831439882c518828c2),(417,p 0xcaa4a0e44831439882c518828c2),(139,p 0x1321081e318a)] ?_
  decide +kernel

theorem step91598 : Forces 13 101 10 [2,1,0,0,5,9,6,0,0,8,7,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step91599 : Forces 13 101 10 [2,1,0,0,5,0,6,9,0,8,7,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step155054 : Forces 13 101 11 [2,1,0,0,5,0,6,0,9,8,7,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step155055 : Forces 13 101 11 [2,1,10,0,5,0,6,0,9,8,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155056 : Forces 13 101 11 [2,1,0,10,5,0,6,0,9,8,7,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step155057 : Forces 13 101 11 [2,1,0,0,5,10,6,0,9,8,7,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step155058 : Forces 13 101 11 [2,1,0,0,5,0,6,10,9,8,7,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step91600 : Forces 13 101 10 [2,1,0,0,5,0,6,0,9,8,7,4] [] Required := by
  refine splitGap ?_ step155054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155055⟩, step155056⟩, True.intro⟩, step155057⟩, True.intro⟩, step155058⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44436 : Forces 13 101 9 [2,1,0,0,5,0,6,0,0,8,7,4] [] Required := by
  refine splitGap ?_ step91595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91596⟩, step91597⟩, True.intro⟩, step91598⟩, True.intro⟩, step91599⟩, step91600⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19759 : Forces 13 101 8 [2,1,0,0,5,0,6,0,0,0,7,4] [] Required := by
  refine splitGap ?_ step44430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44431⟩, step44432⟩, True.intro⟩, step44433⟩, True.intro⟩, step44434⟩, step44435⟩, step44436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8988 : Forces 13 101 7 [2,1,0,0,5,0,6,0,0,0,0,4] [] Required := by
  refine splitGap ?_ step19752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19753⟩, step19754⟩, True.intro⟩, step19755⟩, True.intro⟩, step19756⟩, step19757⟩, step19758⟩, step19759⟩, True.intro⟩
  decide +kernel

end Pure13L101
