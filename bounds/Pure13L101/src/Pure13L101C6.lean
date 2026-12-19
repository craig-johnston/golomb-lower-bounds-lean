import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10173 : Forces 13 101 8 [1,2,0,0,4,0,6,0,0,0,0,5] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c990628f2c518828c2),(1,p 0x196594c941c88e628d24418820c2),(1,p 0x196534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step10174 : Forces 13 101 8 [1,2,7,0,4,0,6,0,0,0,0,5] [] Required := by
  refine priced 10000 [(952,p 0xcb2caa4a0e44831468a41852082902),(477,p 0xcb2aa64a0e3c73142908),(238,p 0xcb2aa6420e3c73142908),(238,p 0x6554d121071a318a),(238,p 0x32aa64210),(238,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step10175 : Forces 13 101 8 [1,2,0,7,4,0,6,0,0,0,0,5] [] Required := by
  refine priced 10002 [(155,p 0xcb2cb25a0e54931441883c718838c2),(620,p 0xcb2cb24a0e4c831439882c518828c2),(233,p 0xcb2caa4a0e44731439882c518828c2)] ?_
  decide +kernel

theorem step10176 : Forces 13 101 8 [1,2,0,0,4,7,6,0,0,0,0,5] [] Required := by
  refine priced 9998 [(267,p 0xcb2cb2620e2d061482913c718838c2),(266,p 0xcb2cb25a0e290614828f3c718838c2),(534,p 0x32caa890838b1c318818c2),(133,p 0xcaea9084091c318818c2)] ?_
  decide +kernel

theorem step21633 : Forces 13 101 9 [1,2,0,0,4,0,6,7,0,0,0,5] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step21634 : Forces 13 101 9 [1,2,8,0,4,0,6,7,0,0,0,5] [] Required := by
  refine priced 10002 [(855,p 0x65964b4a0524e4c831468a41852082902),(256,p 0x32caa4a5044831468a41852082902),(684,p 0x65525291a318a)] ?_
  decide +kernel

theorem step21635 : Forces 13 101 9 [1,2,0,8,4,0,6,7,0,0,0,5] [] Required := by
  refine priced 9997 [(357,p 0x65964c4a0524e4c8314418834518828c2),(357,p 0x65964c4a04a4e4c831439882c518828c2),(357,p 0x65964a4a04a4e44831439882c518828c2),(715,p 0x2e5294)] ?_
  decide +kernel

theorem step21636 : Forces 13 101 9 [1,2,0,0,4,8,6,7,0,0,0,5] [] Required := by
  refine priced 9998 [(360,p 0x65964c4a0624e31261492913c618830c2),(451,p 0x32caa4a50252712930d24418820c2),(540,p 0xcb2992940b1c318818c2),(181,p 0x195494a448e18c4),(630,p 0x19294a1218c6)] ?_
  decide +kernel

theorem step21637 : Forces 13 101 9 [1,2,0,0,4,0,6,7,8,0,0,5] [] Required := by
  refine priced 10000 [(294,p 0x659314918a40a51c992628f34518828c2),(294,p 0x32c98a48b520890628f2c518828c2),(294,p 0x32c98a48b520890628d2c518828c2),(589,p 0x1964a52478e628b1c318818c2),(1176,p 0x5ad6)] ?_
  decide +kernel

theorem step21638 : Forces 13 101 9 [1,2,0,0,4,0,6,7,0,8,0,5] [] Required := by
  refine priced 10000 [(833,p 0x64c5a8c96940a49c890628f2c518828c2),(834,p 0x3262d45494a078e628b1c318818c2)] ?_
  decide +kernel

theorem step21639 : Forces 13 101 9 [1,2,0,0,4,0,6,7,0,0,8,5] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step10177 : Forces 13 101 8 [1,2,0,0,4,0,6,7,0,0,0,5] [] Required := by
  refine splitGap ?_ step21633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21634⟩, step21635⟩, True.intro⟩, step21636⟩, True.intro⟩, True.intro⟩, step21637⟩, step21638⟩, step21639⟩, True.intro⟩
  decide +kernel

theorem step21640 : Forces 13 101 9 [1,2,0,0,4,0,6,0,7,0,0,5] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step21641 : Forces 13 101 9 [1,2,8,0,4,0,6,0,7,0,0,5] [] Required := by
  refine priced 99 [(1,p 0x65931492e520e4c931468a41852082902),(10,p 0x65931492a4a0e44831468a41852082902),(2,p 0x32b94a49321071e398a),(12,p 0xc94a508420318c),(2,p 0x2e5294)] ?_
  decide +kernel

theorem step21642 : Forces 13 101 9 [1,2,0,8,4,0,6,0,7,0,0,5] [] Required := by
  refine priced 9997 [(145,p 0x6593149325a0e54931441883c718838c2),(652,p 0x6593149324a0e4c831439882c518828c2),(217,p 0x65931492a4a0e44731439882c518828c2)] ?_
  decide +kernel

theorem step21643 : Forces 13 101 9 [1,2,0,0,4,8,6,0,7,0,0,5] [] Required := by
  refine priced 10003 [(586,p 0x659314932520e250612828f34618830c2),(135,p 0x659314932520e250612828f34518828c2),(450,p 0x1964c524990838b1c318818c2),(90,p 0x3252941c318818c2)] ?_
  decide +kernel

theorem step21644 : Forces 13 101 9 [1,2,0,0,4,0,6,8,7,0,0,5] [] Required := by
  refine priced 10000 [(294,p 0x659314918a40a51c992628f34518828c2),(294,p 0x32c98a48b520890628f2c518828c2),(294,p 0x32c98a48b520890628d2c518828c2),(589,p 0x1964a52478e628b1c318818c2),(1176,p 0x5ad6)] ?_
  decide +kernel

theorem step21645 : Forces 13 101 9 [1,2,0,0,4,0,6,0,7,8,0,5] [] Required := by
  refine priced 10001 [(455,p 0x64c5a862d25ca41c990628f2c518828c2),(454,p 0x64c5a862d254a41c990628f2c518828c2),(455,p 0x64c5a85ad24c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step49157 : Forces 13 101 10 [1,2,0,0,4,0,6,0,7,0,8,5] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step99857 : Forces 13 101 11 [1,2,9,0,4,0,6,0,7,0,8,5] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step99858 : Forces 13 101 11 [1,2,9,10,4,0,6,0,7,0,8,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step99859 : Forces 13 101 11 [1,2,9,0,4,10,6,0,7,0,8,5] [] Required := by
  refine priced 9 [(1,p 0xc98a495250710830841468a41852082902),(2,p 0xa5284210)] ?_
  decide +kernel

theorem step99860 : Forces 13 101 11 [1,2,9,0,4,0,6,10,7,0,8,5] [] Required := by
  refine priced 10000 [(556,p 0xc98a48b520528e44831468a41852082902),(555,p 0x64c524529044831468a41852082902),(1111,p 0x294a1a318a)] ?_
  decide +kernel

theorem step99861 : Forces 13 101 11 [1,2,9,0,4,0,6,0,7,10,8,5] [] Required := by
  refine priced 11 [(1,p 0x2a520e44831468a41852082902),(1,p 0x26420e3c73142908)] ?_
  decide +kernel

theorem step49158 : Forces 13 101 10 [1,2,9,0,4,0,6,0,7,0,8,5] [] Required := by
  refine splitGap ?_ step99857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step99858⟩, True.intro⟩, step99859⟩, True.intro⟩, step99860⟩, True.intro⟩, step99861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49159 : Forces 13 101 10 [1,2,0,9,4,0,6,0,7,0,8,5] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step49160 : Forces 13 101 10 [1,2,0,0,4,9,6,0,7,0,8,5] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step49161 : Forces 13 101 10 [1,2,0,0,4,0,6,9,7,0,8,5] [] Required := by
  refine priced 11 [(1,p 0x19314918a40b51c992628f34518828c2)] ?_
  decide +kernel

theorem step49162 : Forces 13 101 10 [1,2,0,0,4,0,6,0,7,9,8,5] [] Required := by
  refine priced 10000 [(588,p 0x5ca41c990628f2c518828c2),(294,p 0x54a41c890628f2c518828c2),(589,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step21646 : Forces 13 101 9 [1,2,0,0,4,0,6,0,7,0,8,5] [] Required := by
  refine splitGap ?_ step49157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49158⟩, step49159⟩, True.intro⟩, step49160⟩, True.intro⟩, step49161⟩, True.intro⟩, step49162⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10178 : Forces 13 101 8 [1,2,0,0,4,0,6,0,7,0,0,5] [] Required := by
  refine splitGap ?_ step21640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21641⟩, step21642⟩, True.intro⟩, step21643⟩, True.intro⟩, step21644⟩, True.intro⟩, step21645⟩, step21646⟩, True.intro⟩
  decide +kernel

theorem step10179 : Forces 13 101 8 [1,2,0,0,4,0,6,0,0,7,0,5] [] Required := by
  refine priced 10000 [(833,p 0xc98b5195ca41c890628f2c518828c2),(834,p 0xc98b5154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step21647 : Forces 13 101 9 [1,2,0,0,4,0,6,0,0,0,7,5] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step21648 : Forces 13 101 9 [1,2,8,0,4,0,6,0,0,0,7,5] [] Required := by
  refine priced 9 [(1,p 0x32caa4a0e44831468a41852082902),(2,p 0x154c8420318c)] ?_
  decide +kernel

theorem step21649 : Forces 13 101 9 [1,2,0,8,4,0,6,0,0,0,7,5] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step21650 : Forces 13 101 9 [1,2,0,0,4,8,6,0,0,0,7,5] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step49163 : Forces 13 101 10 [1,2,0,0,4,0,6,8,0,0,7,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step49164 : Forces 13 101 10 [1,2,9,0,4,0,6,8,0,0,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step49165 : Forces 13 101 10 [1,2,0,9,4,0,6,8,0,0,7,5] [] Required := by
  refine priced 9999 [(444,p 0x1964c4a0524e4c831441882c518828c2),(223,p 0x1964b4a0524e44831441882c518828c2),(222,p 0x1964a4a04a4e44831441882c518828c2),(222,p 0x1964a4a04a4e44731439882c518828c2)] ?_
  decide +kernel

theorem step49166 : Forces 13 101 10 [1,2,0,0,4,9,6,8,0,0,7,5] [] Required := by
  refine priced 9999 [(714,p 0x1964c4a0524e252612928f34618828c2),(715,p 0x32992940b1c318818c2),(714,p 0x5294)] ?_
  decide +kernel

theorem step49167 : Forces 13 101 10 [1,2,0,0,4,0,6,8,9,0,7,5] [] Required := by
  refine priced 11 [(1,p 0x19314918a40b51c992628f34518828c2)] ?_
  decide +kernel

theorem step99862 : Forces 13 101 11 [1,2,0,0,4,0,6,8,0,9,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step99863 : Forces 13 101 11 [1,2,10,0,4,0,6,8,0,9,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step99864 : Forces 13 101 11 [1,2,0,10,4,0,6,8,0,9,7,5] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step99865 : Forces 13 101 11 [1,2,0,0,4,10,6,8,0,9,7,5] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step99866 : Forces 13 101 11 [1,2,0,0,4,0,6,8,10,9,7,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step49168 : Forces 13 101 10 [1,2,0,0,4,0,6,8,0,9,7,5] [] Required := by
  refine splitGap ?_ step99862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99863⟩, step99864⟩, True.intro⟩, step99865⟩, True.intro⟩, True.intro⟩, step99866⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21651 : Forces 13 101 9 [1,2,0,0,4,0,6,8,0,0,7,5] [] Required := by
  refine splitGap ?_ step49163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49164⟩, step49165⟩, True.intro⟩, step49166⟩, True.intro⟩, True.intro⟩, step49167⟩, step49168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49169 : Forces 13 101 10 [1,2,0,0,4,0,6,0,8,0,7,5] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step49170 : Forces 13 101 10 [1,2,9,0,4,0,6,0,8,0,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step49171 : Forces 13 101 10 [1,2,0,9,4,0,6,0,8,0,7,5] [] Required := by
  refine priced 9999 [(833,p 0x1931492e520e4c831439882c518828c2),(278,p 0x1931492a4a0e44731439882c518828c2),(556,p 0xa528318c)] ?_
  decide +kernel

theorem step49172 : Forces 13 101 10 [1,2,0,0,4,9,6,0,8,0,7,5] [] Required := by
  refine priced 10002 [(222,p 0x19314932620e29061482913c718838c2),(445,p 0x1931492a4a0e250610828f2c518828c2),(222,p 0x64b524990838b1c318818c2),(667,p 0x64a524990838b1c318818c2)] ?_
  decide +kernel

theorem step49173 : Forces 13 101 10 [1,2,0,0,4,0,6,9,8,0,7,5] [] Required := by
  refine priced 11 [(1,p 0x19314918a40b51c992628f34518828c2)] ?_
  decide +kernel

theorem step49174 : Forces 13 101 10 [1,2,0,0,4,0,6,0,8,9,7,5] [] Required := by
  refine priced 10000 [(833,p 0x5ca41c890628f2c518828c2),(834,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step21652 : Forces 13 101 9 [1,2,0,0,4,0,6,0,8,0,7,5] [] Required := by
  refine splitGap ?_ step49169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49170⟩, step49171⟩, True.intro⟩, step49172⟩, True.intro⟩, step49173⟩, True.intro⟩, step49174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49175 : Forces 13 101 10 [1,2,0,0,4,0,6,0,0,8,7,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step49176 : Forces 13 101 10 [1,2,9,0,4,0,6,0,0,8,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step49177 : Forces 13 101 10 [1,2,0,9,4,0,6,0,0,8,7,5] [] Required := by
  refine priced 51 [(3,p 0xcae520e4c831441882c518828c2),(2,p 0xcaa4a0e44731439882c518828c2),(1,p 0xcaa4a0e447314398824418820c2)] ?_
  decide +kernel

theorem step49178 : Forces 13 101 10 [1,2,0,0,4,9,6,0,0,8,7,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step49179 : Forces 13 101 10 [1,2,0,0,4,0,6,9,0,8,7,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step49180 : Forces 13 101 10 [1,2,0,0,4,0,6,0,9,8,7,5] [] Required := by
  refine priced 10000 [(833,p 0x5ca41c890628f2c518828c2),(834,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step21653 : Forces 13 101 9 [1,2,0,0,4,0,6,0,0,8,7,5] [] Required := by
  refine splitGap ?_ step49175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49176⟩, step49177⟩, True.intro⟩, step49178⟩, True.intro⟩, step49179⟩, step49180⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10180 : Forces 13 101 8 [1,2,0,0,4,0,6,0,0,0,7,5] [] Required := by
  refine splitGap ?_ step21647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21648⟩, step21649⟩, True.intro⟩, step21650⟩, True.intro⟩, step21651⟩, step21652⟩, step21653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4081 : Forces 13 101 7 [1,2,0,0,4,0,6,0,0,0,0,5] [] Required := by
  refine splitGap ?_ step10173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10174⟩, step10175⟩, True.intro⟩, step10176⟩, True.intro⟩, step10177⟩, step10178⟩, step10179⟩, step10180⟩, True.intro⟩
  decide +kernel

theorem step10181 : Forces 13 101 8 [1,2,0,0,4,0,0,6,0,0,0,5] [7] Required := by
  refine priced 18 [(1,p 0x19659312826990628f2c518828c2),(1,p 0x1965925282688e628d24418820c2),(1,p 0x1965325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step10182 : Forces 13 101 8 [1,2,7,0,4,0,0,6,0,0,0,5] [] Required := by
  refine priced 10003 [(417,p 0xcb2c98941544831468c41852082902),(208,p 0xcb2c98941344831468c41852082902),(417,p 0xcb2c94941344831468a41852082902),(1041,p 0x195494a489a318a),(209,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step10183 : Forces 13 101 8 [1,2,0,7,4,0,0,6,0,0,0,5] [] Required := by
  refine priced 9999 [(278,p 0xcb2c9894134c831441882c518828c2),(555,p 0xcb2c9894134c831439882c518828c2),(278,p 0xcb2b94941344831439882c518828c2)] ?_
  decide +kernel

theorem step10184 : Forces 13 101 8 [1,2,0,0,4,7,0,6,0,0,0,5] [] Required := by
  refine priced 10003 [(667,p 0xcb2c98941524e612728f34618830c2),(666,p 0xcb2a9294111ce60e728b1c318818c2),(667,p 0x2e5294)] ?_
  decide +kernel

theorem step21654 : Forces 13 101 9 [1,2,0,0,4,0,7,6,0,0,0,5] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step21655 : Forces 13 101 9 [1,2,8,0,4,0,7,6,0,0,0,5] [] Required := by
  refine priced 10002 [(855,p 0x65964b4a0524e4c831468a41852082902),(256,p 0x32caa4a5044831468a41852082902),(684,p 0x65525291a318a)] ?_
  decide +kernel

theorem step21656 : Forces 13 101 9 [1,2,0,8,4,0,7,6,0,0,0,5] [] Required := by
  refine priced 9997 [(357,p 0x65964c4a0524e4c8314418834518828c2),(357,p 0x65964c4a04a4e4c831439882c518828c2),(357,p 0x65964a4a04a4e44831439882c518828c2),(715,p 0x2e5294)] ?_
  decide +kernel

theorem step21657 : Forces 13 101 9 [1,2,0,0,4,8,7,6,0,0,0,5] [] Required := by
  refine priced 9998 [(360,p 0x65964c4a0624e31261492913c618830c2),(451,p 0x32caa4a50252712930d24418820c2),(540,p 0xcb2992940b1c318818c2),(181,p 0x195494a448e18c4),(630,p 0x19294a1218c6)] ?_
  decide +kernel

theorem step21658 : Forces 13 101 9 [1,2,0,0,4,0,7,6,8,0,0,5] [] Required := by
  refine priced 10000 [(294,p 0x659314918a40a51c992628f34518828c2),(294,p 0x32c98a48b520890628f2c518828c2),(294,p 0x32c98a48b520890628d2c518828c2),(589,p 0x1964a52478e628b1c318818c2),(1176,p 0x5ad6)] ?_
  decide +kernel

theorem step21659 : Forces 13 101 9 [1,2,0,0,4,0,7,6,0,8,0,5] [] Required := by
  refine priced 10000 [(833,p 0x64c5a8c96940a49c890628f2c518828c2),(834,p 0x3262d45494a078e628b1c318818c2)] ?_
  decide +kernel

theorem step21660 : Forces 13 101 9 [1,2,0,0,4,0,7,6,0,0,8,5] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step10185 : Forces 13 101 8 [1,2,0,0,4,0,7,6,0,0,0,5] [] Required := by
  refine splitGap ?_ step21654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21655⟩, step21656⟩, True.intro⟩, step21657⟩, True.intro⟩, True.intro⟩, step21658⟩, step21659⟩, step21660⟩, True.intro⟩
  decide +kernel

theorem step10186 : Forces 13 101 8 [1,2,0,0,4,0,0,6,7,0,0,5] [] Required := by
  refine priced 10003 [(526,p 0xcb2629231482a992628f2c518828c2),(527,p 0xcb26292314826990628d2c518828c2)] ?_
  decide +kernel

theorem step21661 : Forces 13 101 9 [1,2,0,0,4,0,0,6,0,7,0,5] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step21662 : Forces 13 101 9 [1,2,8,0,4,0,0,6,0,7,0,5] [] Required := by
  refine priced 9999 [(690,p 0x64c5a8c9694154c831468a41852082902),(344,p 0x64c5a8b94941344831468a41852082902),(345,p 0x192d6a1294913463142108),(345,p 0x192d6a12948f3463142108),(345,p 0x18b5894a479a318a)] ?_
  decide +kernel

theorem step21663 : Forces 13 101 9 [1,2,0,8,4,0,0,6,0,7,0,5] [] Required := by
  refine priced 9999 [(278,p 0x64c5a8c9894134c831441882c518828c2),(555,p 0x64c5a8c9894134c831439882c518828c2),(278,p 0x64c5a8b94941344831439882c518828c2)] ?_
  decide +kernel

theorem step21664 : Forces 13 101 9 [1,2,0,0,4,8,0,6,0,7,0,5] [] Required := by
  refine priced 10003 [(667,p 0x64c5a8c98941524e612728f34618830c2),(666,p 0x64c5a8a9294111ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step21665 : Forces 13 101 9 [1,2,0,0,4,0,8,6,0,7,0,5] [] Required := by
  refine priced 10000 [(833,p 0x64c5a8c96940a49c890628f2c518828c2),(834,p 0x3262d45494a078e628b1c318818c2)] ?_
  decide +kernel

theorem step21666 : Forces 13 101 9 [1,2,0,0,4,0,0,6,8,7,0,5] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d2316826990628f2c518828c2),(1,p 0x3262d431692688e628d24418820c2),(1,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step49181 : Forces 13 101 10 [1,2,0,0,4,0,0,6,0,7,8,5] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step49182 : Forces 13 101 10 [1,2,9,0,4,0,0,6,0,7,8,5] [] Required := by
  refine priced 10001 [(199,p 0xc9894154c931478c41862083102),(132,p 0xc98941544831468c41852082902),(397,p 0xc96941544831468a41852082902),(133,p 0xc96941344831468a41852082902),(662,p 0x99294113c63142908),(331,p 0x94a489a318a)] ?_
  decide +kernel

theorem step49183 : Forces 13 101 10 [1,2,0,9,4,0,0,6,0,7,8,5] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step49184 : Forces 13 101 10 [1,2,0,0,4,9,0,6,0,7,8,5] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step49185 : Forces 13 101 10 [1,2,0,0,4,0,9,6,0,7,8,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step49186 : Forces 13 101 10 [1,2,0,0,4,0,0,6,9,7,8,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step21667 : Forces 13 101 9 [1,2,0,0,4,0,0,6,0,7,8,5] [] Required := by
  refine splitGap ?_ step49181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49182⟩, step49183⟩, True.intro⟩, step49184⟩, step49185⟩, True.intro⟩, step49186⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10187 : Forces 13 101 8 [1,2,0,0,4,0,0,6,0,7,0,5] [] Required := by
  refine splitGap ?_ step21661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21662⟩, step21663⟩, True.intro⟩, step21664⟩, step21665⟩, True.intro⟩, step21666⟩, True.intro⟩, step21667⟩, True.intro⟩
  decide +kernel

theorem step21668 : Forces 13 101 9 [1,2,0,0,4,0,0,6,0,0,7,5] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step21669 : Forces 13 101 9 [1,2,8,0,4,0,0,6,0,0,7,5] [] Required := by
  refine priced 9 [(1,p 0x32c96941344831468a41852082902),(1,p 0x5494a479a318a)] ?_
  decide +kernel

theorem step21670 : Forces 13 101 9 [1,2,0,8,4,0,0,6,0,0,7,5] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step21671 : Forces 13 101 9 [1,2,0,0,4,8,0,6,0,0,7,5] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step49187 : Forces 13 101 10 [1,2,0,0,4,0,8,6,0,0,7,5] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step49188 : Forces 13 101 10 [1,2,9,0,4,0,8,6,0,0,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step49189 : Forces 13 101 10 [1,2,0,9,4,0,8,6,0,0,7,5] [] Required := by
  refine priced 9999 [(444,p 0x1964c4a0524e4c831441882c518828c2),(223,p 0x1964b4a0524e44831441882c518828c2),(222,p 0x1964a4a04a4e44831441882c518828c2),(222,p 0x1964a4a04a4e44731439882c518828c2)] ?_
  decide +kernel

theorem step49190 : Forces 13 101 10 [1,2,0,0,4,9,8,6,0,0,7,5] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step49191 : Forces 13 101 10 [1,2,0,0,4,0,8,6,9,0,7,5] [] Required := by
  refine priced 11 [(1,p 0x19314918a40b51c992628f34518828c2)] ?_
  decide +kernel

theorem step99867 : Forces 13 101 11 [1,2,0,0,4,0,8,6,0,9,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step99868 : Forces 13 101 11 [1,2,10,0,4,0,8,6,0,9,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step99869 : Forces 13 101 11 [1,2,0,10,4,0,8,6,0,9,7,5] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step99870 : Forces 13 101 11 [1,2,0,0,4,10,8,6,0,9,7,5] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step99871 : Forces 13 101 11 [1,2,0,0,4,0,8,6,10,9,7,5] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step49192 : Forces 13 101 10 [1,2,0,0,4,0,8,6,0,9,7,5] [] Required := by
  refine splitGap ?_ step99867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99868⟩, step99869⟩, True.intro⟩, step99870⟩, True.intro⟩, True.intro⟩, step99871⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21672 : Forces 13 101 9 [1,2,0,0,4,0,8,6,0,0,7,5] [] Required := by
  refine splitGap ?_ step49187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49188⟩, step49189⟩, True.intro⟩, step49190⟩, True.intro⟩, True.intro⟩, step49191⟩, step49192⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21673 : Forces 13 101 9 [1,2,0,0,4,0,0,6,8,0,7,5] [] Required := by
  refine priced 21 [(1,p 0x32629231482e992628d34618830c2),(1,p 0x32629231482a990628d2c518828c2)] ?_
  decide +kernel

theorem step49193 : Forces 13 101 10 [1,2,0,0,4,0,0,6,0,8,7,5] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step49194 : Forces 13 101 10 [1,2,9,0,4,0,0,6,0,8,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step49195 : Forces 13 101 10 [1,2,0,9,4,0,0,6,0,8,7,5] [] Required := by
  refine priced 10003 [(208,p 0xc9894154c8314418834618830c2),(209,p 0xc9894154c831441882c518828c2),(208,p 0xc98941544831441882c518828c2),(208,p 0xc98941344831439882c518828c2),(209,p 0xc94941344831439882c518828c2)] ?_
  decide +kernel

theorem step99872 : Forces 13 101 11 [1,2,0,0,4,9,0,6,0,8,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step99873 : Forces 13 101 11 [1,2,10,0,4,9,0,6,0,8,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step99874 : Forces 13 101 11 [1,2,0,10,4,9,0,6,0,8,7,5] [] Required := by
  refine priced 9997 [(833,p 0x64c4a0a92730839441c834618830c2),(834,p 0x94a439ce)] ?_
  decide +kernel

theorem step99875 : Forces 13 101 11 [1,2,0,0,4,9,10,6,0,8,7,5] [] Required := by
  refine priced 10006 [(556,p 0x64c4a05a4e252612929134618830c2),(555,p 0xa92940b1c318818c2),(556,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step99876 : Forces 13 101 11 [1,2,0,0,4,9,0,6,10,8,7,5] [] Required := by
  refine priced 9999 [(833,p 0x1324e610728f2c518828c2),(834,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step49196 : Forces 13 101 10 [1,2,0,0,4,9,0,6,0,8,7,5] [] Required := by
  refine splitGap ?_ step99872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99873⟩, step99874⟩, True.intro⟩, True.intro⟩, step99875⟩, True.intro⟩, step99876⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49197 : Forces 13 101 10 [1,2,0,0,4,0,9,6,0,8,7,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step49198 : Forces 13 101 10 [1,2,0,0,4,0,0,6,9,8,7,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step21674 : Forces 13 101 9 [1,2,0,0,4,0,0,6,0,8,7,5] [] Required := by
  refine splitGap ?_ step49193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49194⟩, step49195⟩, True.intro⟩, step49196⟩, step49197⟩, True.intro⟩, step49198⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10188 : Forces 13 101 8 [1,2,0,0,4,0,0,6,0,0,7,5] [] Required := by
  refine splitGap ?_ step21668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21669⟩, step21670⟩, True.intro⟩, step21671⟩, step21672⟩, True.intro⟩, step21673⟩, step21674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4082 : Forces 13 101 7 [1,2,0,0,4,0,0,6,0,0,0,5] [] Required := by
  refine splitGap ?_ step10181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10182⟩, step10183⟩, True.intro⟩, step10184⟩, step10185⟩, True.intro⟩, step10186⟩, step10187⟩, step10188⟩, True.intro⟩
  decide +kernel

end Pure13L101
