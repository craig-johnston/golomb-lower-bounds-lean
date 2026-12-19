import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step19856 : Forces 13 101 8 [2,1,0,0,6,0,5,0,0,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c990628f2c518828c2),(1,p 0x196594c941c88e628d24418820c2),(1,p 0x196534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step19857 : Forces 13 101 8 [2,1,7,0,6,0,5,0,0,0,0,4] [] Required := by
  refine priced 10000 [(119,p 0xcb2cb2620e54931478e41872083902),(476,p 0xcb2caa520e44831468a41852082902),(476,p 0xcb2ba64a0e44731458a41842082102),(239,p 0x65955321071e398a2c420c2104),(1309,p 0x6554c8420318c)] ?_
  decide +kernel

theorem step19858 : Forces 13 101 8 [2,1,0,7,6,0,5,0,0,0,0,4] [] Required := by
  refine priced 10002 [(95,p 0xcb2cb2620e54931449883c718838c2),(572,p 0xcb2cb24a0e4c831439882c518828c2),(381,p 0xcb2caa4a0e44831439882c518828c2),(952,p 0x2e5294)] ?_
  decide +kernel

theorem step19859 : Forces 13 101 8 [2,1,0,0,6,7,5,0,0,0,0,4] [] Required := by
  refine priced 10003 [(521,p 0xcb2cb2620e29061482913c718838c2),(104,p 0x32cae890838b1c318818c2),(312,p 0x32caa890838b1c318818c2),(1,p 0x32baa89083891c318818c2),(312,p 0xcaea9084091c318818c2)] ?_
  decide +kernel

theorem step44738 : Forces 13 101 9 [2,1,0,0,6,0,5,7,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step44739 : Forces 13 101 9 [2,1,8,0,6,0,5,7,0,0,0,4] [] Required := by
  refine priced 9 [(1,p 0x65964a4a0524e4c831468a41852082902),(1,p 0x5ca528318c)] ?_
  decide +kernel

theorem step44740 : Forces 13 101 9 [2,1,0,8,6,0,5,7,0,0,0,4] [] Required := by
  refine priced 10001 [(556,p 0x65964c4a0524e4c831441882c518828c2),(555,p 0x65964a4a04a4e44831439882c518828c2),(556,p 0x2e5294)] ?_
  decide +kernel

theorem step44741 : Forces 13 101 9 [2,1,0,0,6,8,5,7,0,0,0,4] [] Required := by
  refine priced 10006 [(90,p 0x65964c4a0624e312616929334618830c2),(451,p 0x65964c4a0524e292612929134618830c2),(1171,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step44742 : Forces 13 101 9 [2,1,0,0,6,0,5,7,8,0,0,4] [] Required := by
  refine priced 9996 [(345,p 0x659314918a40b51c992628f2c518828c2),(345,p 0x659314916a40a51c992628f2c518828c2),(344,p 0x659314916a40a51c992628d2c518828c2),(345,p 0x2d6b0e18c4)] ?_
  decide +kernel

theorem step92219 : Forces 13 101 10 [2,1,0,0,6,0,5,7,0,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step92220 : Forces 13 101 10 [2,1,9,0,6,0,5,7,0,8,0,4] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step92221 : Forces 13 101 10 [2,1,0,9,6,0,5,7,0,8,0,4] [] Required := by
  refine priced 10005 [(152,p 0x3262d464c4a0524e4c8314418834618830c2),(606,p 0x3262d464c4a04a4e4c831439882c518828c2),(151,p 0x3262d464b4a04a4e4c831439882c518828c2),(152,p 0x3262d45ca4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step92222 : Forces 13 101 10 [2,1,0,0,6,9,5,7,0,8,0,4] [] Required := by
  refine priced 10000 [(476,p 0x3262d464c4a05a4e292612929134618830c2),(476,p 0x64c5a8a92940d1c318818c2),(953,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step92223 : Forces 13 101 10 [2,1,0,0,6,0,5,7,9,8,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step155469 : Forces 13 101 11 [2,1,0,0,6,0,5,7,0,8,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step155470 : Forces 13 101 11 [2,1,10,0,6,0,5,7,0,8,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step155471 : Forces 13 101 11 [2,1,0,10,6,0,5,7,0,8,9,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step155472 : Forces 13 101 11 [2,1,0,0,6,10,5,7,0,8,9,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step155473 : Forces 13 101 11 [2,1,0,0,6,0,5,7,10,8,9,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step92224 : Forces 13 101 10 [2,1,0,0,6,0,5,7,0,8,9,4] [] Required := by
  refine splitGap ?_ step155469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155470⟩, step155471⟩, True.intro⟩, step155472⟩, True.intro⟩, True.intro⟩, step155473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44743 : Forces 13 101 9 [2,1,0,0,6,0,5,7,0,8,0,4] [] Required := by
  refine splitGap ?_ step92219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92220⟩, step92221⟩, True.intro⟩, step92222⟩, True.intro⟩, True.intro⟩, step92223⟩, True.intro⟩, step92224⟩, True.intro⟩
  decide +kernel

theorem step44744 : Forces 13 101 9 [2,1,0,0,6,0,5,7,0,0,8,4] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step19860 : Forces 13 101 8 [2,1,0,0,6,0,5,7,0,0,0,4] [] Required := by
  refine splitGap ?_ step44738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44739⟩, step44740⟩, True.intro⟩, step44741⟩, True.intro⟩, True.intro⟩, step44742⟩, step44743⟩, step44744⟩, True.intro⟩
  decide +kernel

theorem step44745 : Forces 13 101 9 [2,1,0,0,6,0,5,0,7,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step44746 : Forces 13 101 9 [2,1,8,0,6,0,5,0,7,0,0,4] [] Required := by
  refine priced 10000 [(556,p 0x65931492a520e4c831468a41852082902),(277,p 0x65931492a4a0e4c831468a41852082902),(278,p 0x65931492a4a0e44731468a41852082902),(1111,p 0xc94a508420318c),(556,p 0x64a528318c)] ?_
  decide +kernel

theorem step44747 : Forces 13 101 9 [2,1,0,8,6,0,5,0,7,0,0,4] [] Required := by
  refine priced 10002 [(128,p 0x659314932620e54a31449883c718838c2),(577,p 0x6593149324a0e4c831439882c518828c2),(321,p 0x65931492a4a0e44731439882c518828c2)] ?_
  decide +kernel

theorem step44748 : Forces 13 101 9 [2,1,0,0,6,8,5,0,7,0,0,4] [] Required := by
  refine priced 10002 [(222,p 0x659314932620e29061482913c718838c2),(445,p 0x65931492a4a0e250610828f2c518828c2),(222,p 0x1964b524990838b1c318818c2),(667,p 0x1964a524990838b1c318818c2)] ?_
  decide +kernel

theorem step44749 : Forces 13 101 9 [2,1,0,0,6,0,5,8,7,0,0,4] [] Required := by
  refine priced 9996 [(345,p 0x659314918a40b51c992628f2c518828c2),(345,p 0x659314916a40a51c992628f2c518828c2),(344,p 0x659314916a40a51c992628d2c518828c2),(345,p 0x2d6b0e18c4)] ?_
  decide +kernel

theorem step44750 : Forces 13 101 9 [2,1,0,0,6,0,5,0,7,8,0,4] [] Required := by
  refine priced 10000 [(614,p 0x64c5a862d25ca41c990628f2c518828c2),(88,p 0x64c5a862d254a41c88e628f2c518828c2),(87,p 0x64c5a862d254a41c88e628d2c518828c2),(88,p 0x64c5a862d254941c88e628d2c518828c2),(702,p 0x64c5a85ad24c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step92225 : Forces 13 101 10 [2,1,0,0,6,0,5,0,7,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step92226 : Forces 13 101 10 [2,1,9,0,6,0,5,0,7,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step92227 : Forces 13 101 10 [2,1,0,9,6,0,5,0,7,0,8,4] [] Required := by
  refine priced 10001 [(769,p 0x1931492e520e4c831439882c518828c2),(385,p 0x1931492a4a0e44731439882c518820c2),(384,p 0xa528318c)] ?_
  decide +kernel

theorem step155474 : Forces 13 101 11 [2,1,0,0,6,9,5,0,7,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step155475 : Forces 13 101 11 [2,1,10,0,6,9,5,0,7,0,8,4] [] Required := by
  refine priced 10 [(1,p 0xc98a495250712830841478a41852082902),(2,p 0xa5284210)] ?_
  decide +kernel

theorem step155476 : Forces 13 101 11 [2,1,0,10,6,9,5,0,7,0,8,4] [] Required := by
  refine priced 8 [(1,p 0x64c524a928389418420a2c518820c2)] ?_
  decide +kernel

theorem step155477 : Forces 13 101 11 [2,1,0,0,6,9,5,10,7,0,8,4] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step237363 : Forces 13 101 12 [2,1,0,0,6,9,5,0,7,10,8,4] [11] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step237364 : Forces 13 101 12 [2,1,11,0,6,9,5,0,7,10,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step237365 : Forces 13 101 12 [2,1,0,11,6,9,5,0,7,10,8,4] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step237366 : Forces 13 101 12 [2,1,0,0,6,9,5,11,7,10,8,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step155478 : Forces 13 101 11 [2,1,0,0,6,9,5,0,7,10,8,4] [] Required := by
  refine splitGap ?_ step237363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237364⟩, step237365⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237366⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92228 : Forces 13 101 10 [2,1,0,0,6,9,5,0,7,0,8,4] [] Required := by
  refine splitGap ?_ step155474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155475⟩, step155476⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155477⟩, True.intro⟩, step155478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92229 : Forces 13 101 10 [2,1,0,0,6,0,5,9,7,0,8,4] [] Required := by
  refine priced 41 [(1,p 0x19314918a40a51c992628f34618828c2),(3,p 0x19314918a40a51c992628d2c518828c2),(1,p 0xa52868c628b1c318818c2)] ?_
  decide +kernel

theorem step155479 : Forces 13 101 11 [2,1,0,0,6,0,5,0,7,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step155480 : Forces 13 101 11 [2,1,10,0,6,0,5,0,7,9,8,4] [] Required := by
  refine priced 10001 [(455,p 0x2a520e44731468a41852082902),(454,p 0x26420e3c731458841842082102),(1818,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step155481 : Forces 13 101 11 [2,1,0,10,6,0,5,0,7,9,8,4] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step155482 : Forces 13 101 11 [2,1,0,0,6,10,5,0,7,9,8,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step155483 : Forces 13 101 11 [2,1,0,0,6,0,5,10,7,9,8,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step92230 : Forces 13 101 10 [2,1,0,0,6,0,5,0,7,9,8,4] [] Required := by
  refine splitGap ?_ step155479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155480⟩, step155481⟩, True.intro⟩, step155482⟩, True.intro⟩, step155483⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44751 : Forces 13 101 9 [2,1,0,0,6,0,5,0,7,0,8,4] [] Required := by
  refine splitGap ?_ step92225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92226⟩, step92227⟩, True.intro⟩, step92228⟩, True.intro⟩, step92229⟩, True.intro⟩, step92230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19861 : Forces 13 101 8 [2,1,0,0,6,0,5,0,7,0,0,4] [] Required := by
  refine splitGap ?_ step44745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44746⟩, step44747⟩, True.intro⟩, step44748⟩, True.intro⟩, step44749⟩, True.intro⟩, step44750⟩, step44751⟩, True.intro⟩
  decide +kernel

theorem step44752 : Forces 13 101 9 [2,1,0,0,6,0,5,0,0,7,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step44753 : Forces 13 101 9 [2,1,8,0,6,0,5,0,0,7,0,4] [] Required := by
  refine priced 20 [(2,p 0x64c5a8caa520e44831468a41852082902),(1,p 0x64c5a8aa2420e3c73142908),(2,p 0x62d64c8420318c)] ?_
  decide +kernel

theorem step44754 : Forces 13 101 9 [2,1,0,8,6,0,5,0,0,7,0,4] [] Required := by
  refine priced 51 [(3,p 0x64c5a8cae520e4c831441882c518828c2),(2,p 0x64c5a8caa4a0e44731439882c518828c2),(1,p 0x64c5a8caa4a0e447314398824418820c2)] ?_
  decide +kernel

theorem step44755 : Forces 13 101 9 [2,1,0,0,6,8,5,0,0,7,0,4] [] Required := by
  refine priced 10003 [(115,p 0x64c5a8cb2620e31061682933c718838c2),(345,p 0x64c5a8cb25a0e29061482913c718838c2),(1034,p 0x19316a2a890838b1c318818c2),(460,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step92231 : Forces 13 101 10 [2,1,0,0,6,0,5,8,0,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step92232 : Forces 13 101 10 [2,1,9,0,6,0,5,8,0,7,0,4] [] Required := by
  refine priced 9 [(1,p 0x3262d45ca4a0524e44831468a41852082902),(2,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step92233 : Forces 13 101 10 [2,1,0,9,6,0,5,8,0,7,0,4] [] Required := by
  refine priced 10005 [(152,p 0x3262d464c4a0524e4c8314418834618830c2),(606,p 0x3262d464c4a04a4e4c831439882c518828c2),(151,p 0x3262d464b4a04a4e4c831439882c518828c2),(152,p 0x3262d45ca4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step92234 : Forces 13 101 10 [2,1,0,0,6,9,5,8,0,7,0,4] [] Required := by
  refine priced 10000 [(476,p 0x3262d464c4a05a4e292612929134618830c2),(476,p 0x64c5a8a92940d1c318818c2),(953,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step92235 : Forces 13 101 10 [2,1,0,0,6,0,5,8,9,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step92236 : Forces 13 101 10 [2,1,0,0,6,0,5,8,0,7,9,4] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step44756 : Forces 13 101 9 [2,1,0,0,6,0,5,8,0,7,0,4] [] Required := by
  refine splitGap ?_ step92231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92232⟩, step92233⟩, True.intro⟩, step92234⟩, True.intro⟩, True.intro⟩, step92235⟩, True.intro⟩, step92236⟩, True.intro⟩
  decide +kernel

theorem step44757 : Forces 13 101 9 [2,1,0,0,6,0,5,0,8,7,0,4] [] Required := by
  refine priced 10000 [(614,p 0x64c5a862d25ca41c990628f2c518828c2),(88,p 0x64c5a862d254a41c88e628f2c518828c2),(87,p 0x64c5a862d254a41c88e628d2c518828c2),(88,p 0x64c5a862d254941c88e628d2c518828c2),(702,p 0x64c5a85ad24c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step92237 : Forces 13 101 10 [2,1,0,0,6,0,5,0,0,7,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step92238 : Forces 13 101 10 [2,1,9,0,6,0,5,0,0,7,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step92239 : Forces 13 101 10 [2,1,0,9,6,0,5,0,0,7,8,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step92240 : Forces 13 101 10 [2,1,0,0,6,9,5,0,0,7,8,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step155484 : Forces 13 101 11 [2,1,0,0,6,0,5,9,0,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step155485 : Forces 13 101 11 [2,1,10,0,6,0,5,9,0,7,8,4] [] Required := by
  refine priced 2 [(1,p 0x1294873182108),(1,p 0x94a42108)] ?_
  decide +kernel

theorem step155486 : Forces 13 101 11 [2,1,0,10,6,0,5,9,0,7,8,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step155487 : Forces 13 101 11 [2,1,0,0,6,10,5,9,0,7,8,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step155488 : Forces 13 101 11 [2,1,0,0,6,0,5,9,10,7,8,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step92241 : Forces 13 101 10 [2,1,0,0,6,0,5,9,0,7,8,4] [] Required := by
  refine splitGap ?_ step155484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155485⟩, step155486⟩, True.intro⟩, step155487⟩, True.intro⟩, True.intro⟩, step155488⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155489 : Forces 13 101 11 [2,1,0,0,6,0,5,0,9,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step155490 : Forces 13 101 11 [2,1,10,0,6,0,5,0,9,7,8,4] [] Required := by
  refine priced 10001 [(455,p 0x2a520e44731468a41852082902),(454,p 0x26420e3c731458841842082102),(1818,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step155491 : Forces 13 101 11 [2,1,0,10,6,0,5,0,9,7,8,4] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step155492 : Forces 13 101 11 [2,1,0,0,6,10,5,0,9,7,8,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step155493 : Forces 13 101 11 [2,1,0,0,6,0,5,10,9,7,8,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step92242 : Forces 13 101 10 [2,1,0,0,6,0,5,0,9,7,8,4] [] Required := by
  refine splitGap ?_ step155489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155490⟩, step155491⟩, True.intro⟩, step155492⟩, True.intro⟩, step155493⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44758 : Forces 13 101 9 [2,1,0,0,6,0,5,0,0,7,8,4] [] Required := by
  refine splitGap ?_ step92237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92238⟩, step92239⟩, True.intro⟩, step92240⟩, True.intro⟩, step92241⟩, step92242⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19862 : Forces 13 101 8 [2,1,0,0,6,0,5,0,0,7,0,4] [] Required := by
  refine splitGap ?_ step44752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44753⟩, step44754⟩, True.intro⟩, step44755⟩, True.intro⟩, step44756⟩, step44757⟩, True.intro⟩, step44758⟩, True.intro⟩
  decide +kernel

theorem step44759 : Forces 13 101 9 [2,1,0,0,6,0,5,0,0,0,7,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step44760 : Forces 13 101 9 [2,1,8,0,6,0,5,0,0,0,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step44761 : Forces 13 101 9 [2,1,0,8,6,0,5,0,0,0,7,4] [] Required := by
  refine priced 17 [(1,p 0x32cae520e4c831439882c518828c2),(1,p 0x32caa4a0e44831439882c518820c2)] ?_
  decide +kernel

theorem step92243 : Forces 13 101 10 [2,1,0,0,6,8,5,0,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step92244 : Forces 13 101 10 [2,1,9,0,6,8,5,0,0,0,7,4] [] Required := by
  refine priced 2 [(1,p 0x55344841c2908),(1,p 0x2a4a52)] ?_
  decide +kernel

theorem step92245 : Forces 13 101 10 [2,1,0,9,6,8,5,0,0,0,7,4] [] Required := by
  refine priced 33 [(1,p 0x196592d0714830941442083c718838c2),(1,p 0x6594c941c420c24418820c2),(2,p 0x6574c841c420c24418820c2),(5,p 0xaa64210)] ?_
  decide +kernel

theorem step92246 : Forces 13 101 10 [2,1,0,0,6,8,5,9,0,0,7,4] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step155494 : Forces 13 101 11 [2,1,0,0,6,8,5,0,9,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step155495 : Forces 13 101 11 [2,1,10,0,6,8,5,0,9,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155496 : Forces 13 101 11 [2,1,0,10,6,8,5,0,9,0,7,4] [] Required := by
  refine priced 8 [(1,p 0x64c524a928389418420a2c518820c2)] ?_
  decide +kernel

theorem step155497 : Forces 13 101 11 [2,1,0,0,6,8,5,10,9,0,7,4] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step155498 : Forces 13 101 11 [2,1,0,0,6,8,5,0,9,10,7,4] [] Required := by
  refine collision 4 7 8 10 19 ?_
  decide +kernel

theorem step92247 : Forces 13 101 10 [2,1,0,0,6,8,5,0,9,0,7,4] [] Required := by
  refine splitGap ?_ step155494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155495⟩, step155496⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155497⟩, True.intro⟩, step155498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92248 : Forces 13 101 10 [2,1,0,0,6,8,5,0,0,9,7,4] [] Required := by
  refine priced 10000 [(1667,p 0x5d3210710830d1c318818c2),(1666,p 0x2a890838b1c318818c2)] ?_
  decide +kernel

theorem step44762 : Forces 13 101 9 [2,1,0,0,6,8,5,0,0,0,7,4] [] Required := by
  refine splitGap ?_ step92243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92244⟩, step92245⟩, True.intro⟩, True.intro⟩, True.intro⟩, step92246⟩, step92247⟩, step92248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92249 : Forces 13 101 10 [2,1,0,0,6,0,5,8,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step92250 : Forces 13 101 10 [2,1,9,0,6,0,5,8,0,0,7,4] [] Required := by
  refine priced 10002 [(968,p 0x1964a4a04a4e44831468a41852082902),(645,p 0xca64a503c63142908),(645,p 0x1525291a318a),(645,p 0x2a4a52),(645,p 0x4a52)] ?_
  decide +kernel

theorem step92251 : Forces 13 101 10 [2,1,0,9,6,0,5,8,0,0,7,4] [] Required := by
  refine priced 10001 [(556,p 0x1964c4a0524e4c831441882c518828c2),(555,p 0x1964a4a04a4e44831439882c518828c2),(556,p 0x5294)] ?_
  decide +kernel

theorem step92252 : Forces 13 101 10 [2,1,0,0,6,9,5,8,0,0,7,4] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e252612929134618830c2),(555,p 0x32a92940b1c318818c2),(556,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step92253 : Forces 13 101 10 [2,1,0,0,6,0,5,8,9,0,7,4] [] Required := by
  refine priced 10001 [(309,p 0x19314918a40b51c992628f2c518828c2),(413,p 0x19314916a40a51c992628f2c518828c2),(309,p 0x19314916a40a51c990628d2c518828c2),(103,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step155499 : Forces 13 101 11 [2,1,0,0,6,0,5,8,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step155500 : Forces 13 101 11 [2,1,10,0,6,0,5,8,0,9,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155501 : Forces 13 101 11 [2,1,0,10,6,0,5,8,0,9,7,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step155502 : Forces 13 101 11 [2,1,0,0,6,10,5,8,0,9,7,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step155503 : Forces 13 101 11 [2,1,0,0,6,0,5,8,10,9,7,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step92254 : Forces 13 101 10 [2,1,0,0,6,0,5,8,0,9,7,4] [] Required := by
  refine splitGap ?_ step155499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155500⟩, step155501⟩, True.intro⟩, step155502⟩, True.intro⟩, True.intro⟩, step155503⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44763 : Forces 13 101 9 [2,1,0,0,6,0,5,8,0,0,7,4] [] Required := by
  refine splitGap ?_ step92249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92250⟩, step92251⟩, True.intro⟩, step92252⟩, True.intro⟩, True.intro⟩, step92253⟩, step92254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92255 : Forces 13 101 10 [2,1,0,0,6,0,5,0,8,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step92256 : Forces 13 101 10 [2,1,9,0,6,0,5,0,8,0,7,4] [] Required := by
  refine priced 9 [(1,p 0x1931492a4a0e44831468a41852082902),(2,p 0x14a508420318c)] ?_
  decide +kernel

theorem step92257 : Forces 13 101 10 [2,1,0,9,6,0,5,0,8,0,7,4] [] Required := by
  refine priced 10001 [(769,p 0x1931492e520e4c831439882c518828c2),(385,p 0x1931492a4a0e44731439882c518820c2),(384,p 0xa528318c)] ?_
  decide +kernel

theorem step155504 : Forces 13 101 11 [2,1,0,0,6,9,5,0,8,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step155505 : Forces 13 101 11 [2,1,10,0,6,9,5,0,8,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155506 : Forces 13 101 11 [2,1,0,10,6,9,5,0,8,0,7,4] [] Required := by
  refine priced 33 [(1,p 0xc98a49931071483094144a083c718838c2),(2,p 0x64c524a928389418420a2c518828c2),(6,p 0x5294)] ?_
  decide +kernel

theorem step155507 : Forces 13 101 11 [2,1,0,0,6,9,5,10,8,0,7,4] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step332826 : Forces 13 101 13 [2,1,0,0,6,9,5,0,8,10,7,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step332827 : Forces 13 101 13 [2,1,12,0,6,9,5,0,8,10,7,4] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step332828 : Forces 13 101 13 [2,1,0,12,6,9,5,0,8,10,7,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step332829 : Forces 13 101 13 [2,1,0,0,6,9,5,12,8,10,7,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step237367 : Forces 13 101 12 [2,1,0,0,6,9,5,0,8,10,7,4] [] Required := by
  refine splitGap ?_ step332826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332827⟩, step332828⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332829⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155508 : Forces 13 101 11 [2,1,0,0,6,9,5,0,8,10,7,4] [] Required := by
  refine advance 10 12 ?_ step237367
  decide +kernel

theorem step92258 : Forces 13 101 10 [2,1,0,0,6,9,5,0,8,0,7,4] [] Required := by
  refine splitGap ?_ step155504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155505⟩, step155506⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155507⟩, True.intro⟩, step155508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92259 : Forces 13 101 10 [2,1,0,0,6,0,5,9,8,0,7,4] [] Required := by
  refine priced 10001 [(309,p 0x19314918a40b51c992628f2c518828c2),(413,p 0x19314916a40a51c992628f2c518828c2),(309,p 0x19314916a40a51c990628d2c518828c2),(103,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step155509 : Forces 13 101 11 [2,1,0,0,6,0,5,0,8,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step155510 : Forces 13 101 11 [2,1,10,0,6,0,5,0,8,9,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155511 : Forces 13 101 11 [2,1,0,10,6,0,5,0,8,9,7,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step155512 : Forces 13 101 11 [2,1,0,0,6,10,5,0,8,9,7,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step155513 : Forces 13 101 11 [2,1,0,0,6,0,5,10,8,9,7,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step92260 : Forces 13 101 10 [2,1,0,0,6,0,5,0,8,9,7,4] [] Required := by
  refine splitGap ?_ step155509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155510⟩, step155511⟩, True.intro⟩, step155512⟩, True.intro⟩, step155513⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44764 : Forces 13 101 9 [2,1,0,0,6,0,5,0,8,0,7,4] [] Required := by
  refine splitGap ?_ step92255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92256⟩, step92257⟩, True.intro⟩, step92258⟩, True.intro⟩, step92259⟩, True.intro⟩, step92260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92261 : Forces 13 101 10 [2,1,0,0,6,0,5,0,0,8,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step92262 : Forces 13 101 10 [2,1,9,0,6,0,5,0,0,8,7,4] [] Required := by
  refine priced 9999 [(833,p 0xcaa4a0e44731458a41852082902),(1667,p 0xaa2420e3c63142908),(833,p 0x4c8420318c)] ?_
  decide +kernel

theorem step92263 : Forces 13 101 10 [2,1,0,9,6,0,5,0,0,8,7,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step92264 : Forces 13 101 10 [2,1,0,0,6,9,5,0,0,8,7,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step155514 : Forces 13 101 11 [2,1,0,0,6,0,5,9,0,8,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step155515 : Forces 13 101 11 [2,1,10,0,6,0,5,9,0,8,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step332830 : Forces 13 101 13 [2,1,0,10,6,0,5,9,0,8,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step332831 : Forces 13 101 13 [2,1,12,10,6,0,5,9,0,8,7,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step395826 : Forces 13 101 14 [2,1,0,10,6,12,5,9,0,8,7,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step395827 : Forces 13 101 14 [2,1,13,10,6,12,5,9,0,8,7,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step395828 : Forces 13 101 14 [2,1,0,10,6,12,5,9,13,8,7,4] [] Required := by
  refine collision 4 8 8 12 32 ?_
  decide +kernel

theorem step332832 : Forces 13 101 13 [2,1,0,10,6,12,5,9,0,8,7,4] [] Required := by
  refine splitGap ?_ step395826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395827⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395828⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332833 : Forces 13 101 13 [2,1,0,10,6,0,5,9,12,8,7,4] [] Required := by
  refine priced 9999 [(833,p 0x4c831439882c518828c2),(834,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step237368 : Forces 13 101 12 [2,1,0,10,6,0,5,9,0,8,7,4] [] Required := by
  refine splitGap ?_ step332830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332831⟩, True.intro⟩, True.intro⟩, step332832⟩, True.intro⟩, True.intro⟩, step332833⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155516 : Forces 13 101 11 [2,1,0,10,6,0,5,9,0,8,7,4] [] Required := by
  refine advance 10 12 ?_ step237368
  decide +kernel

theorem step155517 : Forces 13 101 11 [2,1,0,0,6,10,5,9,0,8,7,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step155518 : Forces 13 101 11 [2,1,0,0,6,0,5,9,10,8,7,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step92265 : Forces 13 101 10 [2,1,0,0,6,0,5,9,0,8,7,4] [] Required := by
  refine splitGap ?_ step155514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155515⟩, step155516⟩, True.intro⟩, step155517⟩, True.intro⟩, True.intro⟩, step155518⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155519 : Forces 13 101 11 [2,1,0,0,6,0,5,0,9,8,7,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step155520 : Forces 13 101 11 [2,1,10,0,6,0,5,0,9,8,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step332834 : Forces 13 101 13 [2,1,0,10,6,0,5,0,9,8,7,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step332835 : Forces 13 101 13 [2,1,12,10,6,0,5,0,9,8,7,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step332836 : Forces 13 101 13 [2,1,0,10,6,12,5,0,9,8,7,4] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step332837 : Forces 13 101 13 [2,1,0,10,6,0,5,12,9,8,7,4] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step237369 : Forces 13 101 12 [2,1,0,10,6,0,5,0,9,8,7,4] [] Required := by
  refine splitGap ?_ step332834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332835⟩, True.intro⟩, True.intro⟩, step332836⟩, True.intro⟩, step332837⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155521 : Forces 13 101 11 [2,1,0,10,6,0,5,0,9,8,7,4] [] Required := by
  refine advance 10 12 ?_ step237369
  decide +kernel

theorem step155522 : Forces 13 101 11 [2,1,0,0,6,10,5,0,9,8,7,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step155523 : Forces 13 101 11 [2,1,0,0,6,0,5,10,9,8,7,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step92266 : Forces 13 101 10 [2,1,0,0,6,0,5,0,9,8,7,4] [] Required := by
  refine splitGap ?_ step155519 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155520⟩, step155521⟩, True.intro⟩, step155522⟩, True.intro⟩, step155523⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44765 : Forces 13 101 9 [2,1,0,0,6,0,5,0,0,8,7,4] [] Required := by
  refine splitGap ?_ step92261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92262⟩, step92263⟩, True.intro⟩, step92264⟩, True.intro⟩, step92265⟩, step92266⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19863 : Forces 13 101 8 [2,1,0,0,6,0,5,0,0,0,7,4] [] Required := by
  refine splitGap ?_ step44759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44760⟩, step44761⟩, True.intro⟩, step44762⟩, True.intro⟩, step44763⟩, step44764⟩, step44765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9005 : Forces 13 101 7 [2,1,0,0,6,0,5,0,0,0,0,4] [] Required := by
  refine splitGap ?_ step19856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19857⟩, step19858⟩, True.intro⟩, step19859⟩, True.intro⟩, step19860⟩, step19861⟩, step19862⟩, step19863⟩, True.intro⟩
  decide +kernel

end Pure13L101
