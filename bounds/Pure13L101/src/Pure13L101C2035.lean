import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20601 : Forces 13 101 8 [4,1,0,0,3,0,6,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c990628f2c518828c2),(1,p 0x196594c941c88e628d24418820c2),(1,p 0x196534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step20602 : Forces 13 101 8 [4,1,7,0,3,0,6,0,0,0,0,2] [] Required := by
  refine priced 10000 [(556,p 0xcb2caa520e44831468a41852082902),(555,p 0xcb2caa4a0e44831468a41852082902),(278,p 0x1955321081e318a),(1389,p 0x6554c8420318c)] ?_
  decide +kernel

theorem step20603 : Forces 13 101 8 [4,1,0,7,3,0,6,0,0,0,0,2] [] Required := by
  refine priced 9999 [(222,p 0xcb2cb2520e4c831441882c518828c2),(222,p 0xcb2cae520e44831439882c518828c2),(445,p 0xcb2caa4a0e44831439882c518828c2),(222,p 0xcb2caa4a0e44731439882c518828c2),(889,p 0x6554c8420318c),(222,p 0x2e5294)] ?_
  decide +kernel

theorem step20604 : Forces 13 101 8 [4,1,0,0,3,7,6,0,0,0,0,2] [] Required := by
  refine priced 10003 [(521,p 0xcb2cb2620e29061482913c718838c2),(104,p 0x32cae890838b1c318818c2),(312,p 0x32caa890838b1c318818c2),(1,p 0x32baa89083891c318818c2),(312,p 0xcaea9084091c318818c2)] ?_
  decide +kernel

theorem step47299 : Forces 13 101 9 [4,1,0,0,3,0,6,7,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step47300 : Forces 13 101 9 [4,1,8,0,3,0,6,7,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step47301 : Forces 13 101 9 [4,1,0,8,3,0,6,7,0,0,0,2] [] Required := by
  refine priced 9999 [(222,p 0x65964c4a05a4e4c831441882c518828c2),(222,p 0x65964b4a0524e44831441882c518828c2),(445,p 0x65964a4a0524e44831441882c518828c2),(222,p 0x65964a4a0524e44831439882c518828c2),(222,p 0x2e5294)] ?_
  decide +kernel

theorem step47302 : Forces 13 101 9 [4,1,0,0,3,8,6,7,0,0,0,2] [] Required := by
  refine priced 10007 [(137,p 0x65964c4a0624e312618929544818840c2),(99,p 0x65964c4a0624e2d2614929344818840c2),(137,p 0x65964c4a0624e2d261492933c718830c2),(1279,p 0xcb2992940b1c318818c2),(25,p 0x195494a42108),(162,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step47303 : Forces 13 101 9 [4,1,0,0,3,0,6,7,8,0,0,2] [] Required := by
  refine priced 10003 [(171,p 0x659314918a40c51c992628f2c518828c2),(684,p 0x659314916a40a51c992628f2c518828c2),(171,p 0x659314916a40a51c990628b2c518828c2),(85,p 0x64a52878c62891c318818c2),(171,p 0x3252941c318818c2)] ?_
  decide +kernel

theorem step47304 : Forces 13 101 9 [4,1,0,0,3,0,6,7,0,8,0,2] [] Required := by
  refine priced 10000 [(247,p 0x64c5a8c98940a49c990628f2c518828c2),(123,p 0x64c5a8c96940a49c890628f2c518828c2),(371,p 0x64c5a8c94940a49c890628f2c518828c2),(123,p 0x64c5a8c94940a49c890628d2c518828c2),(741,p 0x3262d45494a078e628b1c318818c2)] ?_
  decide +kernel

theorem step97172 : Forces 13 101 10 [4,1,0,0,3,0,6,7,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step97173 : Forces 13 101 10 [4,1,9,0,3,0,6,7,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step97174 : Forces 13 101 10 [4,1,0,9,3,0,6,7,0,0,8,2] [] Required := by
  refine priced 20 [(1,p 0x1964c4a0524e4c8314418834618828c2),(1,p 0x1964c4a04a4e44831439882c518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step97175 : Forces 13 101 10 [4,1,0,0,3,9,6,7,0,0,8,2] [] Required := by
  refine priced 10002 [(244,p 0x1964c4a0624e312614929344818838c2),(244,p 0x1964c4a0524e25261292912c518828c2),(1219,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step97176 : Forces 13 101 10 [4,1,0,0,3,0,6,7,9,0,8,2] [] Required := by
  refine priced 20 [(2,p 0x19314918a40a51c992628f2c518828c2),(1,p 0xe18c4)] ?_
  decide +kernel

theorem step249494 : Forces 13 101 12 [4,1,0,0,3,0,6,7,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step249495 : Forces 13 101 12 [4,1,11,0,3,0,6,7,0,9,8,2] [] Required := by
  refine priced 10000 [(769,p 0x64b4a0524e44831468a41852082902),(1539,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step249496 : Forces 13 101 12 [4,1,0,11,3,0,6,7,0,9,8,2] [] Required := by
  refine priced 10000 [(556,p 0x64b4a0524e4c831441882c518828c2),(555,p 0x64a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step249497 : Forces 13 101 12 [4,1,0,0,3,11,6,7,0,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step249498 : Forces 13 101 12 [4,1,0,0,3,0,6,7,11,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step162944 : Forces 13 101 11 [4,1,0,0,3,0,6,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step249494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249495⟩, step249496⟩, True.intro⟩, step249497⟩, True.intro⟩, True.intro⟩, step249498⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97177 : Forces 13 101 10 [4,1,0,0,3,0,6,7,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step162944
  decide +kernel

theorem step47305 : Forces 13 101 9 [4,1,0,0,3,0,6,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step97172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97173⟩, step97174⟩, True.intro⟩, step97175⟩, True.intro⟩, True.intro⟩, step97176⟩, step97177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20605 : Forces 13 101 8 [4,1,0,0,3,0,6,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step47299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47300⟩, step47301⟩, True.intro⟩, step47302⟩, True.intro⟩, True.intro⟩, step47303⟩, step47304⟩, step47305⟩, True.intro⟩
  decide +kernel

theorem step47306 : Forces 13 101 9 [4,1,0,0,3,0,6,0,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step47307 : Forces 13 101 9 [4,1,8,0,3,0,6,0,7,0,0,2] [] Required := by
  refine priced 10002 [(156,p 0x65931492a520e4c831478a41852082902),(469,p 0x65931492a520e4c831468a41852082902),(156,p 0x65931492a4a0e4c831468a41852082902),(313,p 0x65931492a4a0e44731468a41852082902),(1250,p 0xc94a508420318c),(468,p 0x64a528318c)] ?_
  decide +kernel

theorem step47308 : Forces 13 101 9 [4,1,0,8,3,0,6,0,7,0,0,2] [] Required := by
  refine priced 10001 [(90,p 0x659314932620e54931449883c718830c2),(451,p 0x659314932520e4c831439882c518828c2),(585,p 0x65931492a4a0e44731439882c518820c2),(225,p 0x64a528318c)] ?_
  decide +kernel

theorem step47309 : Forces 13 101 9 [4,1,0,0,3,8,6,0,7,0,0,2] [] Required := by
  refine priced 9999 [(476,p 0x659314932620e29061482913c718838c2),(476,p 0x1964a524990838b1c318818c2),(477,p 0x19314a10840b1c318818c2)] ?_
  decide +kernel

theorem step47310 : Forces 13 101 9 [4,1,0,0,3,0,6,8,7,0,0,2] [] Required := by
  refine priced 10003 [(171,p 0x659314918a40c51c992628f2c518828c2),(684,p 0x659314916a40a51c992628f2c518828c2),(171,p 0x659314916a40a51c990628b2c518828c2),(85,p 0x64a52878c62891c318818c2),(171,p 0x3252941c318818c2)] ?_
  decide +kernel

theorem step47311 : Forces 13 101 9 [4,1,0,0,3,0,6,0,7,8,0,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5a862d254a41c890628f2c518828c2),(834,p 0x64c5a862d24c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step97178 : Forces 13 101 10 [4,1,0,0,3,0,6,0,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step97179 : Forces 13 101 10 [4,1,9,0,3,0,6,0,7,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step97180 : Forces 13 101 10 [4,1,0,9,3,0,6,0,7,0,8,2] [] Required := by
  refine priced 9997 [(588,p 0x19314932520e4c831439882c518828c2),(588,p 0x1931492a4a0e44731439882c518820c2),(589,p 0x318c)] ?_
  decide +kernel

theorem step97181 : Forces 13 101 10 [4,1,0,0,3,9,6,0,7,0,8,2] [] Required := by
  refine priced 10000 [(714,p 0x19314932520e250612828f34618828c2),(715,p 0x64a524890838b1c318818c2)] ?_
  decide +kernel

theorem step97182 : Forces 13 101 10 [4,1,0,0,3,0,6,9,7,0,8,2] [] Required := by
  refine priced 20 [(2,p 0x19314918a40a51c992628f2c518828c2),(1,p 0xe18c4)] ?_
  decide +kernel

theorem step97183 : Forces 13 101 10 [4,1,0,0,3,0,6,0,7,9,8,2] [] Required := by
  refine priced 10000 [(465,p 0x64a41c990628f2c518828c2),(233,p 0x54941c88e628f2c518820c2),(232,p 0x54941c88e628d2c518820c2),(698,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step47312 : Forces 13 101 9 [4,1,0,0,3,0,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step97178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97179⟩, step97180⟩, True.intro⟩, step97181⟩, True.intro⟩, step97182⟩, True.intro⟩, step97183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20606 : Forces 13 101 8 [4,1,0,0,3,0,6,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step47306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47307⟩, step47308⟩, True.intro⟩, step47309⟩, True.intro⟩, step47310⟩, True.intro⟩, step47311⟩, step47312⟩, True.intro⟩
  decide +kernel

theorem step20607 : Forces 13 101 8 [4,1,0,0,3,0,6,0,0,7,0,2] [] Required := by
  refine priced 10000 [(833,p 0xc98b51964a41c890628f2c518828c2),(834,p 0xc98b51544841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step47313 : Forces 13 101 9 [4,1,0,0,3,0,6,0,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step47314 : Forces 13 101 9 [4,1,8,0,3,0,6,0,0,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step47315 : Forces 13 101 9 [4,1,0,8,3,0,6,0,0,0,7,2] [] Required := by
  refine priced 9999 [(370,p 0x32cb24a0e4c831439882c518828c2),(741,p 0x32cae4a0e44831439882c518828c2),(370,p 0x174c8420318c)] ?_
  decide +kernel

theorem step47316 : Forces 13 101 9 [4,1,0,0,3,8,6,0,0,0,7,2] [] Required := by
  refine priced 10001 [(43,p 0x32cb2620e31061882933c718838c2),(427,p 0x32cb2620e29061282913c718838c2),(256,p 0xcaa990838b1c318818c2),(471,p 0xcaa890838b1c318818c2),(256,p 0xca6890838b1c318818c2)] ?_
  decide +kernel

theorem step162945 : Forces 13 101 11 [4,1,0,0,3,0,6,8,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step346590 : Forces 13 101 13 [4,1,10,0,3,0,6,8,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step346591 : Forces 13 101 13 [4,1,10,12,3,0,6,8,0,0,7,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step346592 : Forces 13 101 13 [4,1,10,0,3,12,6,8,0,0,7,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step402677 : Forces 13 101 14 [4,1,10,0,3,0,6,8,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step402678 : Forces 13 101 14 [4,1,10,13,3,0,6,8,12,0,7,2] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step402679 : Forces 13 101 14 [4,1,10,0,3,13,6,8,12,0,7,2] [] Required := by
  refine priced 4 [(1,p 0xc5282908),(1,p 0xa5282908)] ?_
  decide +kernel

theorem step402680 : Forces 13 101 14 [4,1,10,0,3,0,6,8,12,13,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step346593 : Forces 13 101 13 [4,1,10,0,3,0,6,8,12,0,7,2] [] Required := by
  refine splitGap ?_ step402677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402678⟩, True.intro⟩, step402679⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402681 : Forces 13 101 14 [4,1,10,0,3,0,6,8,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step402682 : Forces 13 101 14 [4,1,10,13,3,0,6,8,0,12,7,2] [] Required := by
  refine priced 10003 [(571,p 0x64c4a0524e4483143188),(858,p 0x54a4a04a4e4483143188)] ?_
  decide +kernel

theorem step402683 : Forces 13 101 14 [4,1,10,0,3,13,6,8,0,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step402684 : Forces 13 101 14 [4,1,10,0,3,0,6,8,13,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step346594 : Forces 13 101 13 [4,1,10,0,3,0,6,8,0,12,7,2] [] Required := by
  refine splitGap ?_ step402681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402682⟩, True.intro⟩, step402683⟩, True.intro⟩, True.intro⟩, step402684⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249499 : Forces 13 101 12 [4,1,10,0,3,0,6,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step346590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step346591⟩, True.intro⟩, step346592⟩, True.intro⟩, True.intro⟩, step346593⟩, step346594⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162946 : Forces 13 101 11 [4,1,10,0,3,0,6,8,0,0,7,2] [] Required := by
  refine advance 1 3 ?_ step249499
  decide +kernel

theorem step162947 : Forces 13 101 11 [4,1,0,10,3,0,6,8,0,0,7,2] [] Required := by
  refine priced 10001 [(556,p 0x1964c4a0524e4c831441882c518828c2),(555,p 0x1964a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step162948 : Forces 13 101 11 [4,1,0,0,3,10,6,8,0,0,7,2] [] Required := by
  refine priced 10007 [(213,p 0x1964c4a0624e31261492933c718838c2),(213,p 0x1964c4a0624e29261292933c718830c2),(1276,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step162949 : Forces 13 101 11 [4,1,0,0,3,0,6,8,10,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step249500 : Forces 13 101 12 [4,1,0,0,3,0,6,8,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step402685 : Forces 13 101 14 [4,1,11,0,3,0,6,8,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step402686 : Forces 13 101 14 [4,1,11,13,3,0,6,8,0,10,7,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step402687 : Forces 13 101 14 [4,1,11,0,3,13,6,8,0,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step402688 : Forces 13 101 14 [4,1,11,0,3,0,6,8,13,10,7,2] [] Required := by
  refine priced 10000 [(769,p 0x44831468a41852082902),(1539,p 0x3c63142908)] ?_
  decide +kernel

theorem step346595 : Forces 13 101 13 [4,1,11,0,3,0,6,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step402685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402686⟩, True.intro⟩, step402687⟩, True.intro⟩, True.intro⟩, step402688⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249501 : Forces 13 101 12 [4,1,11,0,3,0,6,8,0,10,7,2] [] Required := by
  refine advance 1 3 ?_ step346595
  decide +kernel

theorem step249502 : Forces 13 101 12 [4,1,0,11,3,0,6,8,0,10,7,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step249503 : Forces 13 101 12 [4,1,0,0,3,11,6,8,0,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step249504 : Forces 13 101 12 [4,1,0,0,3,0,6,8,11,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step162950 : Forces 13 101 11 [4,1,0,0,3,0,6,8,0,10,7,2] [] Required := by
  refine splitGap ?_ step249500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249501⟩, step249502⟩, True.intro⟩, step249503⟩, True.intro⟩, True.intro⟩, step249504⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97184 : Forces 13 101 10 [4,1,0,0,3,0,6,8,0,0,7,2] [] Required := by
  refine splitGap ?_ step162945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162946⟩, step162947⟩, True.intro⟩, step162948⟩, True.intro⟩, True.intro⟩, step162949⟩, step162950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47317 : Forces 13 101 9 [4,1,0,0,3,0,6,8,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step97184
  decide +kernel

theorem step162951 : Forces 13 101 11 [4,1,0,0,3,0,6,0,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step346596 : Forces 13 101 13 [4,1,10,0,3,0,6,0,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step346597 : Forces 13 101 13 [4,1,10,12,3,0,6,0,8,0,7,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step346598 : Forces 13 101 13 [4,1,10,0,3,12,6,0,8,0,7,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step402689 : Forces 13 101 14 [4,1,10,0,3,0,6,12,8,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step402690 : Forces 13 101 14 [4,1,10,13,3,0,6,12,8,0,7,2] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step431519 : Forces 13 101 15 [4,1,10,0,3,13,6,12,8,0,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step431520 : Forces 13 101 15 [4,1,10,14,3,13,6,12,8,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x64c5246290),(1,p 0x326292),(1,p 0x6294)] ?_
  decide +kernel

theorem step431521 : Forces 13 101 15 [4,1,10,0,3,13,6,12,8,14,7,2] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step402691 : Forces 13 101 14 [4,1,10,0,3,13,6,12,8,0,7,2] [] Required := by
  refine splitGap ?_ step431519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431520⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402692 : Forces 13 101 14 [4,1,10,0,3,0,6,12,8,13,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step346599 : Forces 13 101 13 [4,1,10,0,3,0,6,12,8,0,7,2] [] Required := by
  refine splitGap ?_ step402689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402690⟩, True.intro⟩, step402691⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step402693 : Forces 13 101 14 [4,1,10,0,3,0,6,0,8,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step402694 : Forces 13 101 14 [4,1,10,13,3,0,6,0,8,12,7,2] [] Required := by
  refine collision 1 5 8 11 27 ?_
  decide +kernel

theorem step402695 : Forces 13 101 14 [4,1,10,0,3,13,6,0,8,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step402696 : Forces 13 101 14 [4,1,10,0,3,0,6,13,8,12,7,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step346600 : Forces 13 101 13 [4,1,10,0,3,0,6,0,8,12,7,2] [] Required := by
  refine splitGap ?_ step402693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step402694⟩, True.intro⟩, step402695⟩, True.intro⟩, step402696⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249505 : Forces 13 101 12 [4,1,10,0,3,0,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step346596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step346597⟩, True.intro⟩, step346598⟩, True.intro⟩, step346599⟩, True.intro⟩, step346600⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162952 : Forces 13 101 11 [4,1,10,0,3,0,6,0,8,0,7,2] [] Required := by
  refine advance 1 3 ?_ step249505
  decide +kernel

theorem step162953 : Forces 13 101 11 [4,1,0,10,3,0,6,0,8,0,7,2] [] Required := by
  refine priced 10000 [(741,p 0x1931492e520e4c831439882c518828c2),(370,p 0x1931492a4a0e44831439882c518828c2),(370,p 0xa528318c)] ?_
  decide +kernel

theorem step249506 : Forces 13 101 12 [4,1,0,0,3,10,6,0,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step249507 : Forces 13 101 12 [4,1,11,0,3,10,6,0,8,0,7,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step249508 : Forces 13 101 12 [4,1,0,11,3,10,6,0,8,0,7,2] [] Required := by
  refine priced 10004 [(625,p 0xc98a4992907128309414420834618830c2),(313,p 0x32629254941c420c2c518820c2)] ?_
  decide +kernel

theorem step249509 : Forces 13 101 12 [4,1,0,0,3,10,6,11,8,0,7,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step249510 : Forces 13 101 12 [4,1,0,0,3,10,6,0,8,11,7,2] [] Required := by
  refine collision 4 7 8 10 19 ?_
  decide +kernel

theorem step162954 : Forces 13 101 11 [4,1,0,0,3,10,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step249506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249507⟩, step249508⟩, True.intro⟩, True.intro⟩, True.intro⟩, step249509⟩, True.intro⟩, step249510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162955 : Forces 13 101 11 [4,1,0,0,3,0,6,10,8,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step249511 : Forces 13 101 12 [4,1,0,0,3,0,6,0,8,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step249512 : Forces 13 101 12 [4,1,11,0,3,0,6,0,8,10,7,2] [] Required := by
  refine priced 4 [(1,p 0x1325071e398a2c420c2104)] ?_
  decide +kernel

theorem step346601 : Forces 13 101 13 [4,1,0,11,3,0,6,0,8,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step346602 : Forces 13 101 13 [4,1,12,11,3,0,6,0,8,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step346603 : Forces 13 101 13 [4,1,0,11,3,12,6,0,8,10,7,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step346604 : Forces 13 101 13 [4,1,0,11,3,0,6,12,8,10,7,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step249513 : Forces 13 101 12 [4,1,0,11,3,0,6,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step346601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step346602⟩, True.intro⟩, True.intro⟩, step346603⟩, True.intro⟩, step346604⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249514 : Forces 13 101 12 [4,1,0,0,3,11,6,0,8,10,7,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step249515 : Forces 13 101 12 [4,1,0,0,3,0,6,11,8,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step162956 : Forces 13 101 11 [4,1,0,0,3,0,6,0,8,10,7,2] [] Required := by
  refine splitGap ?_ step249511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249512⟩, step249513⟩, True.intro⟩, step249514⟩, True.intro⟩, step249515⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97185 : Forces 13 101 10 [4,1,0,0,3,0,6,0,8,0,7,2] [] Required := by
  refine splitGap ?_ step162951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162952⟩, step162953⟩, True.intro⟩, step162954⟩, True.intro⟩, step162955⟩, True.intro⟩, step162956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47318 : Forces 13 101 9 [4,1,0,0,3,0,6,0,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step97185
  decide +kernel

theorem step162957 : Forces 13 101 11 [4,1,0,0,3,0,6,0,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step162958 : Forces 13 101 11 [4,1,10,0,3,0,6,0,0,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step162959 : Forces 13 101 11 [4,1,0,10,3,0,6,0,0,8,7,2] [] Required := by
  refine priced 99 [(5,p 0xcb2520e4c831439882c518828c2),(6,p 0xcaa4a0e44831439882c518828c2),(2,p 0x1321081e318a)] ?_
  decide +kernel

theorem step162960 : Forces 13 101 11 [4,1,0,0,3,10,6,0,0,8,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(1667,p 0x1544841c2908)] ?_
  decide +kernel

theorem step249516 : Forces 13 101 12 [4,1,0,0,3,0,6,10,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step249517 : Forces 13 101 12 [4,1,11,0,3,0,6,10,0,8,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step249518 : Forces 13 101 12 [4,1,0,11,3,0,6,10,0,8,7,2] [] Required := by
  refine priced 9996 [(172,p 0x64c4a0524e4c831441882c518828c2),(862,p 0x64b4a0524e44831439882c518828c2),(345,p 0x12948f1cc50e18c4)] ?_
  decide +kernel

theorem step249519 : Forces 13 101 12 [4,1,0,0,3,11,6,10,0,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step249520 : Forces 13 101 12 [4,1,0,0,3,0,6,10,11,8,7,2] [] Required := by
  refine priced 9999 [(952,p 0x990628f2c518828c2),(477,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step162961 : Forces 13 101 11 [4,1,0,0,3,0,6,10,0,8,7,2] [] Required := by
  refine splitGap ?_ step249516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249517⟩, step249518⟩, True.intro⟩, step249519⟩, True.intro⟩, True.intro⟩, step249520⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step249521 : Forces 13 101 12 [4,1,0,0,3,0,6,0,10,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step249522 : Forces 13 101 12 [4,1,11,0,3,0,6,0,10,8,7,2] [] Required := by
  refine priced 11 [(1,p 0x2a4a0e3c731458841842082102),(1,p 0x1321071e398a2c420c2104),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step249523 : Forces 13 101 12 [4,1,0,11,3,0,6,0,10,8,7,2] [] Required := by
  refine priced 10001 [(952,p 0x2e520e44831439882c518828c2),(477,p 0x26420e3c731431881c318818c2)] ?_
  decide +kernel

theorem step249524 : Forces 13 101 12 [4,1,0,0,3,11,6,0,10,8,7,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step249525 : Forces 13 101 12 [4,1,0,0,3,0,6,11,10,8,7,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step162962 : Forces 13 101 11 [4,1,0,0,3,0,6,0,10,8,7,2] [] Required := by
  refine splitGap ?_ step249521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step249522⟩, step249523⟩, True.intro⟩, step249524⟩, True.intro⟩, step249525⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97186 : Forces 13 101 10 [4,1,0,0,3,0,6,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step162957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162958⟩, step162959⟩, True.intro⟩, step162960⟩, True.intro⟩, step162961⟩, step162962⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47319 : Forces 13 101 9 [4,1,0,0,3,0,6,0,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step97186
  decide +kernel

theorem step20608 : Forces 13 101 8 [4,1,0,0,3,0,6,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step47313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47314⟩, step47315⟩, True.intro⟩, step47316⟩, True.intro⟩, step47317⟩, step47318⟩, step47319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9233 : Forces 13 101 7 [4,1,0,0,3,0,6,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step20601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20602⟩, step20603⟩, True.intro⟩, step20604⟩, True.intro⟩, step20605⟩, step20606⟩, step20607⟩, step20608⟩, True.intro⟩
  decide +kernel

end Pure13L101
