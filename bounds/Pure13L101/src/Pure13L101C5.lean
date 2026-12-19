import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4068 : Forces 13 101 7 [1,2,0,0,4,0,0,0,0,0,5,0] [6] Required := by
  refine priced 18 [(1,p 0x64c62ccb2ca6990628f2c518828c2),(1,p 0x64c62ccb29a688e628d24418820c2),(1,p 0x64c62cca69a278c628b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step4069 : Forces 13 101 7 [1,2,6,0,4,0,0,0,0,0,5,0] [] Required := by
  refine priced 10002 [(286,p 0x3263166596574c931478c41862082902),(285,p 0x3263166595d344831478a41852082902),(286,p 0x3263166595d344831468a41852082902),(572,p 0x3263166554d13c73142908)] ?_
  decide +kernel

theorem step4070 : Forces 13 101 7 [1,2,0,6,4,0,0,0,0,0,5,0] [] Required := by
  refine priced 10002 [(286,p 0x3263166596574c9314398834618828c2),(285,p 0x3263166595d344831439882c518828c2),(286,p 0x3263166595d344831431882c518828c2),(572,p 0x19318b32aa689e398a1c318818c2)] ?_
  decide +kernel

theorem step4071 : Forces 13 101 7 [1,2,0,0,4,6,0,0,0,0,5,0] [] Required := by
  refine priced 10002 [(286,p 0x32631665965724e612728f34618828c2),(285,p 0x3263166595d320e610728f2c518828c2),(286,p 0x3263166595d320e610728d2c518828c2),(572,p 0x3263166554d11ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step4072 : Forces 13 101 7 [1,2,0,0,4,0,6,0,0,0,5,0] [] Required := by
  refine priced 10002 [(286,p 0x32631665964b41c992628f34618828c2),(285,p 0x3263166595c941c890628f2c518828c2),(286,p 0x3263166595c941c890628d2c518828c2),(572,p 0x3263166554c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step4073 : Forces 13 101 7 [1,2,0,0,4,0,0,6,0,0,5,0] [] Required := by
  refine priced 10002 [(286,p 0x32631665931282e992628f34618828c2),(285,p 0x3263166592d2826890628f2c518828c2),(286,p 0x3263166592d2826890628d2c518828c2),(572,p 0x32631665525282278e628b1c318818c2)] ?_
  decide +kernel

theorem step4074 : Forces 13 101 7 [1,2,0,0,4,0,0,0,6,0,5,0] [] Required := by
  refine priced 10002 [(286,p 0x32631664c524cae992628f34618828c2),(285,p 0x32631664c524ba6890628f2c518828c2),(286,p 0x32631664c524ba6890628d2c518828c2),(572,p 0x32631664a5249a278e628b1c318818c2)] ?_
  decide +kernel

theorem step4075 : Forces 13 101 7 [1,2,0,0,4,0,0,0,0,6,5,0] [] Required := by
  refine priced 10002 [(286,p 0x326316318a32cae992628f34618828c2),(285,p 0x326316318a32ba6890628f2c518828c2),(286,p 0x326316318a32ba6890628d2c518828c2),(572,p 0x326316318a2a9a278e628b1c318818c2)] ?_
  decide +kernel

theorem step10165 : Forces 13 101 8 [1,2,0,0,4,0,0,0,0,0,5,6] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f2c518828c2),(1,p 0xcb29a688e628d24418820c2),(1,p 0xca69a278c628b1c318818c2)] ?_
  decide +kernel

theorem step10166 : Forces 13 101 8 [1,2,7,0,4,0,0,0,0,0,5,6] [] Required := by
  refine priced 9 [(1,p 0x65955344831468a41852082902),(1,p 0x2a9a279a318a),(1,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step10167 : Forces 13 101 8 [1,2,0,7,4,0,0,0,0,0,5,6] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step10168 : Forces 13 101 8 [1,2,0,0,4,7,0,0,0,0,5,6] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step21605 : Forces 13 101 9 [1,2,0,0,4,0,7,0,0,0,5,6] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step21606 : Forces 13 101 9 [1,2,8,0,4,0,7,0,0,0,5,6] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step21607 : Forces 13 101 9 [1,2,0,8,4,0,7,0,0,0,5,6] [] Required := by
  refine priced 9999 [(370,p 0x32cb2520e4c831441882c518828c2),(556,p 0x32caa4a0e44831439882c518828c2),(185,p 0x32caa4a0e44731439882c518828c2),(556,p 0x174c8420318c)] ?_
  decide +kernel

theorem step21608 : Forces 13 101 9 [1,2,0,0,4,8,7,0,0,0,5,6] [] Required := by
  refine priced 9999 [(444,p 0x32cb25a0e29061282913c718838c2),(223,p 0xcae990838d1c318818c2),(889,p 0xcaa990838b1c318818c2)] ?_
  decide +kernel

theorem step49115 : Forces 13 101 10 [1,2,0,0,4,0,7,8,0,0,5,6] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step49116 : Forces 13 101 10 [1,2,9,0,4,0,7,8,0,0,5,6] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49117 : Forces 13 101 10 [1,2,0,9,4,0,7,8,0,0,5,6] [] Required := by
  refine priced 9999 [(444,p 0x1964c4a0524e4c831441882c518828c2),(223,p 0x1964b4a0524e44831441882c518828c2),(222,p 0x1964a4a04a4e44831441882c518828c2),(222,p 0x1964a4a04a4e44731439882c518828c2)] ?_
  decide +kernel

theorem step49118 : Forces 13 101 10 [1,2,0,0,4,9,7,8,0,0,5,6] [] Required := by
  refine priced 9999 [(714,p 0x1964c4a0524e252612928f34618828c2),(715,p 0x32992940b1c318818c2),(714,p 0x5294)] ?_
  decide +kernel

theorem step49119 : Forces 13 101 10 [1,2,0,0,4,0,7,8,9,0,5,6] [] Required := by
  refine priced 11 [(1,p 0x19314918a40b51c992628f34518828c2)] ?_
  decide +kernel

theorem step49120 : Forces 13 101 10 [1,2,0,0,4,0,7,8,0,9,5,6] [] Required := by
  refine priced 10000 [(833,p 0xc96940a49c890628f2c518828c2),(834,p 0x5494a078e628b1c318818c2)] ?_
  decide +kernel

theorem step21609 : Forces 13 101 9 [1,2,0,0,4,0,7,8,0,0,5,6] [] Required := by
  refine splitGap ?_ step49115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49116⟩, step49117⟩, True.intro⟩, step49118⟩, True.intro⟩, True.intro⟩, step49119⟩, step49120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49121 : Forces 13 101 10 [1,2,0,0,4,0,7,0,8,0,5,6] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step49122 : Forces 13 101 10 [1,2,9,0,4,0,7,0,8,0,5,6] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49123 : Forces 13 101 10 [1,2,0,9,4,0,7,0,8,0,5,6] [] Required := by
  refine priced 9999 [(833,p 0x193149324a0e4c831439882c518828c2),(278,p 0x1931492a4a0e44731439882c518828c2),(556,p 0xa528318c)] ?_
  decide +kernel

theorem step49124 : Forces 13 101 10 [1,2,0,0,4,9,7,0,8,0,5,6] [] Required := by
  refine priced 10003 [(333,p 0x193149325a0e250612828f34618830c2),(334,p 0x1931492e520e250612828f34618830c2),(666,p 0x64b524990838b1c318818c2)] ?_
  decide +kernel

theorem step49125 : Forces 13 101 10 [1,2,0,0,4,0,7,9,8,0,5,6] [] Required := by
  refine priced 11 [(1,p 0x19314918a40b51c992628f34518828c2)] ?_
  decide +kernel

theorem step49126 : Forces 13 101 10 [1,2,0,0,4,0,7,0,8,9,5,6] [] Required := by
  refine priced 10000 [(833,p 0x64a41c890628f2c518828c2),(834,p 0x44841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step21610 : Forces 13 101 9 [1,2,0,0,4,0,7,0,8,0,5,6] [] Required := by
  refine splitGap ?_ step49121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49122⟩, step49123⟩, True.intro⟩, step49124⟩, True.intro⟩, step49125⟩, True.intro⟩, step49126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21611 : Forces 13 101 9 [1,2,0,0,4,0,7,0,0,8,5,6] [] Required := by
  refine priced 10000 [(833,p 0x195ca41c890628f2c518828c2),(834,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step10169 : Forces 13 101 8 [1,2,0,0,4,0,7,0,0,0,5,6] [] Required := by
  refine splitGap ?_ step21605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21606⟩, step21607⟩, True.intro⟩, step21608⟩, True.intro⟩, step21609⟩, step21610⟩, step21611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21612 : Forces 13 101 9 [1,2,0,0,4,0,0,7,0,0,5,6] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step21613 : Forces 13 101 9 [1,2,8,0,4,0,0,7,0,0,5,6] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step21614 : Forces 13 101 9 [1,2,0,8,4,0,0,7,0,0,5,6] [] Required := by
  refine priced 10000 [(270,p 0x32c9894134c8314418834518828c2),(541,p 0x32c9894134c831439882c518828c2),(270,p 0x32c94941344831439882c518828c2)] ?_
  decide +kernel

theorem step49127 : Forces 13 101 10 [1,2,0,0,4,8,0,7,0,0,5,6] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step49128 : Forces 13 101 10 [1,2,9,0,4,8,0,7,0,0,5,6] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49129 : Forces 13 101 10 [1,2,0,9,4,8,0,7,0,0,5,6] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730839441c834618830c2),(834,p 0xa52839ce)] ?_
  decide +kernel

theorem step49130 : Forces 13 101 10 [1,2,0,0,4,8,9,7,0,0,5,6] [] Required := by
  refine priced 9999 [(714,p 0x1964c4a0524e252612928f34618828c2),(715,p 0x32992940b1c318818c2),(714,p 0x5294)] ?_
  decide +kernel

theorem step49131 : Forces 13 101 10 [1,2,0,0,4,8,0,7,9,0,5,6] [] Required := by
  refine priced 21 [(1,p 0x19314918a41724e612728d34618830c2),(1,p 0x19314918a41524e612728d2c518828c2)] ?_
  decide +kernel

theorem step99837 : Forces 13 101 11 [1,2,0,0,4,8,0,7,0,9,5,6] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step99838 : Forces 13 101 11 [1,2,10,0,4,8,0,7,0,9,5,6] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step99839 : Forces 13 101 11 [1,2,0,10,4,8,0,7,0,9,5,6] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step99840 : Forces 13 101 11 [1,2,0,0,4,8,10,7,0,9,5,6] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step99841 : Forces 13 101 11 [1,2,0,0,4,8,0,7,10,9,5,6] [] Required := by
  refine priced 10002 [(75,p 0x1524e610728f34518828c2),(298,p 0x1524e610728f2c518828c2),(75,p 0x1324e610728f2c518828c2),(74,p 0x1320e610728f2c518828c2),(299,p 0x1320e610728d2c518828c2),(75,p 0x1120e610728d2c518818c2),(149,p 0x111ce60e728d1c318818c2),(373,p 0x111ce60e728b1c318818c2),(149,p 0x78e730b1c318818c2),(75,p 0x39ce)] ?_
  decide +kernel

theorem step49132 : Forces 13 101 10 [1,2,0,0,4,8,0,7,0,9,5,6] [] Required := by
  refine splitGap ?_ step99837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99838⟩, step99839⟩, True.intro⟩, True.intro⟩, step99840⟩, True.intro⟩, step99841⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21615 : Forces 13 101 9 [1,2,0,0,4,8,0,7,0,0,5,6] [] Required := by
  refine splitGap ?_ step49127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49128⟩, step49129⟩, True.intro⟩, True.intro⟩, step49130⟩, True.intro⟩, step49131⟩, step49132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49133 : Forces 13 101 10 [1,2,0,0,4,0,8,7,0,0,5,6] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step49134 : Forces 13 101 10 [1,2,9,0,4,0,8,7,0,0,5,6] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49135 : Forces 13 101 10 [1,2,0,9,4,0,8,7,0,0,5,6] [] Required := by
  refine priced 9999 [(444,p 0x1964c4a0524e4c831441882c518828c2),(223,p 0x1964b4a0524e44831441882c518828c2),(222,p 0x1964a4a04a4e44831441882c518828c2),(222,p 0x1964a4a04a4e44731439882c518828c2)] ?_
  decide +kernel

theorem step49136 : Forces 13 101 10 [1,2,0,0,4,9,8,7,0,0,5,6] [] Required := by
  refine priced 9999 [(714,p 0x1964c4a0524e252612928f34618828c2),(715,p 0x32992940b1c318818c2),(714,p 0x5294)] ?_
  decide +kernel

theorem step49137 : Forces 13 101 10 [1,2,0,0,4,0,8,7,9,0,5,6] [] Required := by
  refine priced 11 [(1,p 0x19314918a40b51c992628f34518828c2)] ?_
  decide +kernel

theorem step99842 : Forces 13 101 11 [1,2,0,0,4,0,8,7,0,9,5,6] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step99843 : Forces 13 101 11 [1,2,10,0,4,0,8,7,0,9,5,6] [] Required := by
  refine priced 10003 [(526,p 0x64c4a0524e44831468c41852082902),(527,p 0x64a4a04a4e44831468a41852082902),(1052,p 0x25291a318a)] ?_
  decide +kernel

theorem step99844 : Forces 13 101 11 [1,2,0,10,4,0,8,7,0,9,5,6] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step99845 : Forces 13 101 11 [1,2,0,0,4,10,8,7,0,9,5,6] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step99846 : Forces 13 101 11 [1,2,0,0,4,0,8,7,10,9,5,6] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step49138 : Forces 13 101 10 [1,2,0,0,4,0,8,7,0,9,5,6] [] Required := by
  refine splitGap ?_ step99842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99843⟩, step99844⟩, True.intro⟩, step99845⟩, True.intro⟩, True.intro⟩, step99846⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21616 : Forces 13 101 9 [1,2,0,0,4,0,8,7,0,0,5,6] [] Required := by
  refine splitGap ?_ step49133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49134⟩, step49135⟩, True.intro⟩, step49136⟩, True.intro⟩, True.intro⟩, step49137⟩, step49138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21617 : Forces 13 101 9 [1,2,0,0,4,0,0,7,8,0,5,6] [] Required := by
  refine priced 21 [(1,p 0x32629231482e992628d34618830c2),(1,p 0x32629231482a990628d2c518828c2)] ?_
  decide +kernel

theorem step49139 : Forces 13 101 10 [1,2,0,0,4,0,0,7,0,8,5,6] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step49140 : Forces 13 101 10 [1,2,9,0,4,0,0,7,0,8,5,6] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49141 : Forces 13 101 10 [1,2,0,9,4,0,0,7,0,8,5,6] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step49142 : Forces 13 101 10 [1,2,0,0,4,9,0,7,0,8,5,6] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step99847 : Forces 13 101 11 [1,2,0,0,4,0,9,7,0,8,5,6] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step99848 : Forces 13 101 11 [1,2,10,0,4,0,9,7,0,8,5,6] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step99849 : Forces 13 101 11 [1,2,0,10,4,0,9,7,0,8,5,6] [] Required := by
  refine priced 10000 [(741,p 0x64c4a0524e44831439882c518828c2),(370,p 0x64a4a04a4e44831439882c518828c2),(1111,p 0x318c)] ?_
  decide +kernel

theorem step99850 : Forces 13 101 11 [1,2,0,0,4,10,9,7,0,8,5,6] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step99851 : Forces 13 101 11 [1,2,0,0,4,0,9,7,10,8,5,6] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step49143 : Forces 13 101 10 [1,2,0,0,4,0,9,7,0,8,5,6] [] Required := by
  refine splitGap ?_ step99847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99848⟩, step99849⟩, True.intro⟩, step99850⟩, True.intro⟩, True.intro⟩, step99851⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49144 : Forces 13 101 10 [1,2,0,0,4,0,0,7,9,8,5,6] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step21618 : Forces 13 101 9 [1,2,0,0,4,0,0,7,0,8,5,6] [] Required := by
  refine splitGap ?_ step49139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49140⟩, step49141⟩, True.intro⟩, step49142⟩, step49143⟩, True.intro⟩, step49144⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10170 : Forces 13 101 8 [1,2,0,0,4,0,0,7,0,0,5,6] [] Required := by
  refine splitGap ?_ step21612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21613⟩, step21614⟩, True.intro⟩, step21615⟩, step21616⟩, True.intro⟩, step21617⟩, step21618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21619 : Forces 13 101 9 [1,2,0,0,4,0,0,0,7,0,5,6] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step21620 : Forces 13 101 9 [1,2,8,0,4,0,0,0,7,0,5,6] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step21621 : Forces 13 101 9 [1,2,0,8,4,0,0,0,7,0,5,6] [] Required := by
  refine priced 9998 [(89,p 0x3262926534c8314418834618830c2),(90,p 0x3262926534c8314398834518828c2),(714,p 0x3262926534c831439882c518828c2),(89,p 0x32629255344831439882c518828c2),(89,p 0x3262924d144731439882c518828c2),(179,p 0x294a1e318c)] ?_
  decide +kernel

theorem step21622 : Forces 13 101 9 [1,2,0,0,4,8,0,0,7,0,5,6] [] Required := by
  refine priced 99 [(6,p 0x32629265724e612728f34618830c2),(1,p 0x32629265524e612728f34618830c2),(4,p 0x325a924cf1ce60e728b1c318818c2),(1,p 0x1729492239ce1c318818c2)] ?_
  decide +kernel

theorem step49145 : Forces 13 101 10 [1,2,0,0,4,0,8,0,7,0,5,6] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step49146 : Forces 13 101 10 [1,2,9,0,4,0,8,0,7,0,5,6] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49147 : Forces 13 101 10 [1,2,0,9,4,0,8,0,7,0,5,6] [] Required := by
  refine priced 9999 [(833,p 0x193149324a0e4c831439882c518828c2),(278,p 0x1931492a4a0e44731439882c518828c2),(556,p 0xa528318c)] ?_
  decide +kernel

theorem step49148 : Forces 13 101 10 [1,2,0,0,4,9,8,0,7,0,5,6] [] Required := by
  refine priced 10003 [(333,p 0x193149325a0e250612828f34618830c2),(334,p 0x1931492e520e250612828f34618830c2),(666,p 0x64b524990838b1c318818c2)] ?_
  decide +kernel

theorem step49149 : Forces 13 101 10 [1,2,0,0,4,0,8,9,7,0,5,6] [] Required := by
  refine priced 11 [(1,p 0x19314918a40b51c992628f34518828c2)] ?_
  decide +kernel

theorem step49150 : Forces 13 101 10 [1,2,0,0,4,0,8,0,7,9,5,6] [] Required := by
  refine priced 10000 [(833,p 0x64a41c890628f2c518828c2),(834,p 0x44841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step21623 : Forces 13 101 9 [1,2,0,0,4,0,8,0,7,0,5,6] [] Required := by
  refine splitGap ?_ step49145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49146⟩, step49147⟩, True.intro⟩, step49148⟩, True.intro⟩, step49149⟩, True.intro⟩, step49150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21624 : Forces 13 101 9 [1,2,0,0,4,0,0,8,7,0,5,6] [] Required := by
  refine priced 21 [(1,p 0x32629231482e992628d34618830c2),(1,p 0x32629231482a990628d2c518828c2)] ?_
  decide +kernel

theorem step21625 : Forces 13 101 9 [1,2,0,0,4,0,0,0,7,8,5,6] [] Required := by
  refine priced 10000 [(294,p 0xcaa992628f34518828c2),(294,p 0xba6890628f2c518828c2),(294,p 0xba6890628d2c518828c2),(589,p 0x9a278e628b1c318818c2)] ?_
  decide +kernel

theorem step10171 : Forces 13 101 8 [1,2,0,0,4,0,0,0,7,0,5,6] [] Required := by
  refine splitGap ?_ step21619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21620⟩, step21621⟩, True.intro⟩, step21622⟩, step21623⟩, step21624⟩, True.intro⟩, step21625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21626 : Forces 13 101 9 [1,2,0,0,4,0,0,0,0,7,5,6] [8] Required := by
  refine priced 18 [(1,p 0x32ca6990628f2c518828c2),(1,p 0x329a688e628d24418820c2),(1,p 0x269a278c628b1c318818c2)] ?_
  decide +kernel

theorem step21627 : Forces 13 101 9 [1,2,8,0,4,0,0,0,0,7,5,6] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step21628 : Forces 13 101 9 [1,2,0,8,4,0,0,0,0,7,5,6] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step21629 : Forces 13 101 9 [1,2,0,0,4,8,0,0,0,7,5,6] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step21630 : Forces 13 101 9 [1,2,0,0,4,0,8,0,0,7,5,6] [] Required := by
  refine priced 10000 [(833,p 0x195ca41c890628f2c518828c2),(834,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step49151 : Forces 13 101 10 [1,2,0,0,4,0,0,8,0,7,5,6] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step49152 : Forces 13 101 10 [1,2,9,0,4,0,0,8,0,7,5,6] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49153 : Forces 13 101 10 [1,2,0,9,4,0,0,8,0,7,5,6] [] Required := by
  refine priced 10003 [(208,p 0xc9894154c8314418834618830c2),(209,p 0xc9894154c831441882c518828c2),(208,p 0xc98941544831441882c518828c2),(208,p 0xc98941344831439882c518828c2),(209,p 0xc94941344831439882c518828c2)] ?_
  decide +kernel

theorem step99852 : Forces 13 101 11 [1,2,0,0,4,9,0,8,0,7,5,6] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step99853 : Forces 13 101 11 [1,2,10,0,4,9,0,8,0,7,5,6] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step99854 : Forces 13 101 11 [1,2,0,10,4,9,0,8,0,7,5,6] [] Required := by
  refine priced 9997 [(833,p 0x64c4a0a92730839441c834618830c2),(834,p 0x94a439ce)] ?_
  decide +kernel

theorem step99855 : Forces 13 101 11 [1,2,0,0,4,9,10,8,0,7,5,6] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step99856 : Forces 13 101 11 [1,2,0,0,4,9,0,8,10,7,5,6] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step49154 : Forces 13 101 10 [1,2,0,0,4,9,0,8,0,7,5,6] [] Required := by
  refine splitGap ?_ step99852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99853⟩, step99854⟩, True.intro⟩, True.intro⟩, step99855⟩, True.intro⟩, step99856⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49155 : Forces 13 101 10 [1,2,0,0,4,0,9,8,0,7,5,6] [] Required := by
  refine priced 10000 [(833,p 0xc96940a49c890628f2c518828c2),(834,p 0x5494a078e628b1c318818c2)] ?_
  decide +kernel

theorem step49156 : Forces 13 101 10 [1,2,0,0,4,0,0,8,9,7,5,6] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step21631 : Forces 13 101 9 [1,2,0,0,4,0,0,8,0,7,5,6] [] Required := by
  refine splitGap ?_ step49151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49152⟩, step49153⟩, True.intro⟩, step49154⟩, step49155⟩, True.intro⟩, step49156⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21632 : Forces 13 101 9 [1,2,0,0,4,0,0,0,8,7,5,6] [] Required := by
  refine priced 10002 [(75,p 0xcaa990628f34518828c2),(298,p 0xcaa990628f2c518828c2),(75,p 0xca6990628f2c518828c2),(74,p 0xca6890628f2c518828c2),(299,p 0xca6890628d2c518828c2),(75,p 0xaa2890628d2c518818c2),(149,p 0x9a278e628d1c318818c2),(373,p 0x8a278e628b1c318818c2),(149,p 0x89e78c628b1c318818c2),(75,p 0x39ce)] ?_
  decide +kernel

theorem step10172 : Forces 13 101 8 [1,2,0,0,4,0,0,0,0,7,5,6] [] Required := by
  refine splitGap ?_ step21626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21627⟩, step21628⟩, True.intro⟩, step21629⟩, step21630⟩, step21631⟩, step21632⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4076 : Forces 13 101 7 [1,2,0,0,4,0,0,0,0,0,5,6] [] Required := by
  refine splitGap ?_ step10165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10166⟩, step10167⟩, True.intro⟩, step10168⟩, step10169⟩, step10170⟩, step10171⟩, step10172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1440 : Forces 13 101 6 [1,2,0,0,4,0,0,0,0,0,5,0] [] Required := by
  refine splitGap ?_ step4068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4069⟩, step4070⟩, True.intro⟩, step4071⟩, step4072⟩, step4073⟩, step4074⟩, step4075⟩, True.intro⟩, step4076⟩
  decide +kernel

theorem step4077 : Forces 13 101 7 [1,2,0,0,4,0,0,0,0,0,0,5] [6] Required := by
  refine priced 18 [(1,p 0x32cb2ca6990628f2c518828c2),(1,p 0x32cb29a688e628d24418820c2),(1,p 0x32ca69a278c628b1c318818c2)] ?_
  decide +kernel

theorem step4078 : Forces 13 101 7 [1,2,6,0,4,0,0,0,0,0,0,5] [] Required := by
  refine priced 9999 [(139,p 0x196596554c831478c41862083102),(139,p 0x196595554c831478c41862082902),(416,p 0x1965955544831468a41852082902),(278,p 0x196554d13c631448841842082102),(1667,p 0x6554d13c63182108),(555,p 0x32aa689e318c),(834,p 0xaa689e318c)] ?_
  decide +kernel

theorem step4079 : Forces 13 101 7 [1,2,0,6,4,0,0,0,0,0,0,5] [] Required := by
  refine priced 9999 [(297,p 0x196596534c8314418834518828c2),(446,p 0x196596534c831439882c518828c2),(298,p 0x1965955344831439882c518828c2),(37,p 0x196595533c731439882c518828c2),(112,p 0x65929291e318c)] ?_
  decide +kernel

theorem step4080 : Forces 13 101 7 [1,2,0,0,4,6,0,0,0,0,0,5] [] Required := by
  refine priced 10003 [(667,p 0x1965965524e612728f34618830c2),(666,p 0x196554d11ce60e728b1c318818c2),(667,p 0x2e5294)] ?_
  decide +kernel

end Pure13L101
