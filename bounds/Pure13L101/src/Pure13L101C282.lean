import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4957 : Forces 13 101 7 [1,0,4,0,2,0,0,0,5,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x1964c524ca6990628f1483162882),(1,p 0x1964c5249a688e628d1083122082),(1,p 0x19314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step4958 : Forces 13 101 7 [1,6,4,0,2,0,0,0,5,0,0,3] [] Required := by
  refine priced 10002 [(128,p 0xcb262926554c931478c41852082902),(64,p 0xcb2629265544831468a41852082902),(834,p 0xcb2629255344831468a41852082902),(64,p 0xcb2629255344831458a41852082902),(961,p 0x19294a2279a318a),(577,p 0x19294a2239ce),(257,p 0xa52839ce)] ?_
  decide +kernel

theorem step4959 : Forces 13 101 7 [1,0,4,6,2,0,0,0,5,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x6593149329a6418a1cc4162882),(1,p 0x6593149269a2398a18c4122082),(1,p 0xc98a51344f18c50e1882)] ?_
  decide +kernel

theorem step4960 : Forces 13 101 7 [1,0,4,0,2,6,0,0,5,0,0,3] [] Required := by
  refine priced 10003 [(522,p 0xcb2629265524e612728f1c831a3082),(150,p 0xcb2629265524e612728d1883162882),(298,p 0xcb262924d11ce60e728b14830e1882),(448,p 0xcae52924cf1ce60e1882),(149,p 0xc94a5111ce70e1882)] ?_
  decide +kernel

theorem step4961 : Forces 13 101 7 [1,0,4,0,2,0,6,0,5,0,0,3] [] Required := by
  refine priced 9999 [(526,p 0xcb262925ca41c992628f1883162882),(1053,p 0xcb25a924c941c78e628b14830e1882),(789,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step4962 : Forces 13 101 7 [1,0,4,0,2,0,0,6,5,0,0,3] [] Required := by
  refine priced 10002 [(1000,p 0xcb2629231482a990628d1883162882),(167,p 0x62d64d11cc50e1882)] ?_
  decide +kernel

theorem step4963 : Forces 13 101 7 [1,0,4,0,2,0,0,0,5,6,0,3] [] Required := by
  refine priced 50 [(1,p 0xc98b50c5a4cb2a94628f1c831a3082),(2,p 0xc98b50c5a4caa990628d1883162882),(4,p 0xc98b50c5a49a278e628b14830e1882)] ?_
  decide +kernel

theorem step11727 : Forces 13 101 8 [1,0,4,0,2,0,0,0,5,0,6,3] [7] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step109102 : Forces 13 101 11 [1,7,4,0,2,0,0,0,5,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step109103 : Forces 13 101 11 [1,7,4,10,2,0,0,0,5,0,6,3] [] Required := by
  refine collision 0 3 3 5 12 ?_
  decide +kernel

theorem step109104 : Forces 13 101 11 [1,7,4,0,2,10,0,0,5,0,6,3] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step353974 : Forces 13 101 14 [1,7,4,0,2,0,10,0,5,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step353975 : Forces 13 101 14 [1,7,4,13,2,0,10,0,5,0,6,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step353976 : Forces 13 101 14 [1,7,4,0,2,13,10,0,5,0,6,3] [] Required := by
  refine priced 9 [(1,p 0x32629254941c68a41852082902),(2,p 0xa5284210)] ?_
  decide +kernel

theorem step406383 : Forces 13 101 15 [1,7,4,0,2,0,10,13,5,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step406384 : Forces 13 101 15 [1,7,4,14,2,0,10,13,5,0,6,3] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step433146 : Forces 13 101 16 [1,7,4,0,2,14,10,13,5,0,6,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step433147 : Forces 13 101 16 [1,7,4,15,2,14,10,13,5,0,6,3] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step433148 : Forces 13 101 16 [1,7,4,0,2,14,10,13,5,15,6,3] [] Required := by
  refine collision 5 7 9 12 24 ?_
  decide +kernel

theorem step406385 : Forces 13 101 15 [1,7,4,0,2,14,10,13,5,0,6,3] [] Required := by
  refine splitGap ?_ step433146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433147⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433148⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406386 : Forces 13 101 15 [1,7,4,0,2,0,10,13,5,14,6,3] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step353977 : Forces 13 101 14 [1,7,4,0,2,0,10,13,5,0,6,3] [] Required := by
  refine splitGap ?_ step406383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406384⟩, True.intro⟩, step406385⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353978 : Forces 13 101 14 [1,7,4,0,2,0,10,0,5,13,6,3] [] Required := by
  refine priced 10002 [(1667,p 0x264a0e3c731458a41842082102),(3333,p 0x8420318c)] ?_
  decide +kernel

theorem step263833 : Forces 13 101 13 [1,7,4,0,2,0,10,0,5,0,6,3] [] Required := by
  refine splitGap ?_ step353974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step353975⟩, True.intro⟩, step353976⟩, True.intro⟩, step353977⟩, True.intro⟩, step353978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175834 : Forces 13 101 12 [1,7,4,0,2,0,10,0,5,0,6,3] [] Required := by
  refine advance 0 3 ?_ step263833
  decide +kernel

theorem step109105 : Forces 13 101 11 [1,7,4,0,2,0,10,0,5,0,6,3] [] Required := by
  refine advance 1 3 ?_ step175834
  decide +kernel

theorem step109106 : Forces 13 101 11 [1,7,4,0,2,0,0,10,5,0,6,3] [] Required := by
  refine priced 20 [(1,p 0x19314918a4174c931468c41852082902),(1,p 0x19314918a4134c931468c41852082902)] ?_
  decide +kernel

theorem step109107 : Forces 13 101 11 [1,7,4,0,2,0,0,0,5,10,6,3] [] Required := by
  refine priced 10003 [(145,p 0x5d33c731468c41852082902),(290,p 0x5d33c731468a41852082902),(145,p 0x4d13c731468a41852082902),(2319,p 0x4d13c63142908)] ?_
  decide +kernel

theorem step56961 : Forces 13 101 10 [1,7,4,0,2,0,0,0,5,0,6,3] [] Required := by
  refine splitGap ?_ step109102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109103⟩, True.intro⟩, step109104⟩, step109105⟩, step109106⟩, True.intro⟩, step109107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25922 : Forces 13 101 9 [1,7,4,0,2,0,0,0,5,0,6,3] [] Required := by
  refine advance 10 12 ?_ step56961
  decide +kernel

theorem step11728 : Forces 13 101 8 [1,7,4,0,2,0,0,0,5,0,6,3] [] Required := by
  refine advance 0 2 ?_ step25922
  decide +kernel

theorem step11729 : Forces 13 101 8 [1,0,4,7,2,0,0,0,5,0,6,3] [] Required := by
  refine collision 3 5 10 12 9 ?_
  decide +kernel

theorem step11730 : Forces 13 101 8 [1,0,4,0,2,7,0,0,5,0,6,3] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step25923 : Forces 13 101 9 [1,0,4,0,2,0,7,0,5,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step25924 : Forces 13 101 9 [1,8,4,0,2,0,7,0,5,0,6,3] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step25925 : Forces 13 101 9 [1,0,4,8,2,0,7,0,5,0,6,3] [] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step25926 : Forces 13 101 9 [1,0,4,0,2,8,7,0,5,0,6,3] [] Required := by
  refine priced 33 [(1,p 0x193149325a0e250612828f1c831a3082),(1,p 0x19314932520e250612828f1883162882),(2,p 0x64c524992838b14830e1882)] ?_
  decide +kernel

theorem step25927 : Forces 13 101 9 [1,0,4,0,2,0,7,8,5,0,6,3] [] Required := by
  refine priced 9998 [(833,p 0x19314918a40c51c99262911883162882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step25928 : Forces 13 101 9 [1,0,4,0,2,0,7,0,5,8,6,3] [] Required := by
  refine priced 33 [(1,p 0x64b41c992628f1c831a3082),(1,p 0x64a41c992628f1883162882),(2,p 0x4c941c78e628b14830e1882)] ?_
  decide +kernel

theorem step11731 : Forces 13 101 8 [1,0,4,0,2,0,7,0,5,0,6,3] [] Required := by
  refine splitGap ?_ step25923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step25924⟩, True.intro⟩, step25925⟩, True.intro⟩, step25926⟩, True.intro⟩, step25927⟩, True.intro⟩, step25928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11732 : Forces 13 101 8 [1,0,4,0,2,0,0,7,5,0,6,3] [] Required := by
  refine priced 10 [(1,p 0x32629231482a992628d1883162882)] ?_
  decide +kernel

theorem step11733 : Forces 13 101 8 [1,0,4,0,2,0,0,0,5,7,6,3] [] Required := by
  refine priced 10003 [(556,p 0xca6990628d1883162882),(555,p 0x9a688e628b1483122082),(556,p 0x9a278e628910830e1882)] ?_
  decide +kernel

theorem step4964 : Forces 13 101 7 [1,0,4,0,2,0,0,0,5,0,6,3] [] Required := by
  refine splitGap ?_ step11727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11728⟩, True.intro⟩, step11729⟩, True.intro⟩, step11730⟩, step11731⟩, step11732⟩, True.intro⟩, step11733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1820 : Forces 13 101 6 [1,0,4,0,2,0,0,0,5,0,0,3] [] Required := by
  refine splitGap ?_ step4957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4958⟩, True.intro⟩, step4959⟩, True.intro⟩, step4960⟩, step4961⟩, step4962⟩, True.intro⟩, step4963⟩, step4964⟩, True.intro⟩
  decide +kernel

theorem step1821 : Forces 13 101 6 [1,0,4,0,2,0,0,0,0,5,0,3] [] Required := by
  refine priced 40 [(3,p 0x19316a32caa890628d1883162882),(2,p 0x19316a2a9a278e628b14830e1882),(2,p 0x64c5a8aa289e398a10840e1882)] ?_
  decide +kernel

theorem step4965 : Forces 13 101 7 [1,0,4,0,2,0,0,0,0,0,5,3] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f1483162882),(1,p 0xcb29a688e628d1083122082),(1,p 0x329a689e318a14840e1882)] ?_
  decide +kernel

theorem step4966 : Forces 13 101 7 [1,6,4,0,2,0,0,0,0,0,5,3] [] Required := by
  refine priced 10002 [(128,p 0x6596554c931478c41852082902),(64,p 0x65965544831468a41852082902),(834,p 0x65955344831468a41852082902),(64,p 0x65955344831458a41852082902),(961,p 0x2a9a279a318a),(577,p 0x2a9a239ce),(257,p 0xa52839ce)] ?_
  decide +kernel

theorem step4967 : Forces 13 101 7 [1,0,4,6,2,0,0,0,0,0,5,3] [] Required := by
  refine collision 3 5 10 12 8 ?_
  decide +kernel

theorem step4968 : Forces 13 101 7 [1,0,4,0,2,6,0,0,0,0,5,3] [] Required := by
  refine collision 4 6 10 12 8 ?_
  decide +kernel

theorem step11734 : Forces 13 101 8 [1,0,4,0,2,0,6,0,0,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step11735 : Forces 13 101 8 [1,7,4,0,2,0,6,0,0,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step11736 : Forces 13 101 8 [1,0,4,7,2,0,6,0,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x19659250726418a1cc4162882),(1,p 0x19653250722398a18c4122082),(1,p 0xca6990838f18c50e1882)] ?_
  decide +kernel

theorem step11737 : Forces 13 101 8 [1,0,4,0,2,7,6,0,0,0,5,3] [] Required := by
  refine priced 10002 [(417,p 0x32caa4a0e250612828f1c83162882),(1041,p 0x195d3250710830b14830e1882),(417,p 0xcaa890838910830e1882),(208,p 0x55321080e1882)] ?_
  decide +kernel

theorem step56962 : Forces 13 101 10 [1,0,4,0,2,0,6,7,0,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step56963 : Forces 13 101 10 [1,9,4,0,2,0,6,7,0,0,5,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step56964 : Forces 13 101 10 [1,0,4,9,2,0,6,7,0,0,5,3] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step56965 : Forces 13 101 10 [1,0,4,0,2,9,6,7,0,0,5,3] [] Required := by
  refine priced 4 [(1,p 0x655252812938b14830e1882)] ?_
  decide +kernel

theorem step56966 : Forces 13 101 10 [1,0,4,0,2,0,6,7,9,0,5,3] [] Required := by
  refine priced 10005 [(312,p 0x19314918a40b51c992628f1c83162882),(313,p 0x19314918a40b51c992628d1883162882),(313,p 0x19314918a40a51c992628d1883162882)] ?_
  decide +kernel

theorem step109108 : Forces 13 101 11 [1,0,4,0,2,0,6,7,0,9,5,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step109109 : Forces 13 101 11 [1,10,4,0,2,0,6,7,0,9,5,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step109110 : Forces 13 101 11 [1,0,4,10,2,0,6,7,0,9,5,3] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step109111 : Forces 13 101 11 [1,0,4,0,2,10,6,7,0,9,5,3] [] Required := by
  refine priced 16 [(1,p 0x19292812938b14830e1882),(3,p 0xa92940b14830e1882)] ?_
  decide +kernel

theorem step109112 : Forces 13 101 11 [1,0,4,0,2,0,6,7,10,9,5,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step56967 : Forces 13 101 10 [1,0,4,0,2,0,6,7,0,9,5,3] [] Required := by
  refine splitGap ?_ step109108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step109109⟩, True.intro⟩, step109110⟩, True.intro⟩, step109111⟩, True.intro⟩, True.intro⟩, step109112⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25929 : Forces 13 101 9 [1,0,4,0,2,0,6,7,0,0,5,3] [] Required := by
  refine splitGap ?_ step56962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step56963⟩, True.intro⟩, step56964⟩, True.intro⟩, step56965⟩, True.intro⟩, True.intro⟩, step56966⟩, step56967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11738 : Forces 13 101 8 [1,0,4,0,2,0,6,7,0,0,5,3] [] Required := by
  refine advance 10 12 ?_ step25929
  decide +kernel

theorem step56968 : Forces 13 101 10 [1,0,4,0,2,0,6,0,7,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step175835 : Forces 13 101 12 [1,9,4,0,2,0,6,0,7,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step175836 : Forces 13 101 12 [1,9,4,11,2,0,6,0,7,0,5,3] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step175837 : Forces 13 101 12 [1,9,4,0,2,11,6,0,7,0,5,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step175838 : Forces 13 101 12 [1,9,4,0,2,0,6,11,7,0,5,3] [] Required := by
  refine priced 23 [(1,p 0xc98a48c520628e4c931478e41852082902),(1,p 0xc98a48c5205a8e4c931478c41852082902)] ?_
  decide +kernel

theorem step175839 : Forces 13 101 12 [1,9,4,0,2,0,6,0,7,11,5,3] [] Required := by
  refine priced 4 [(1,p 0x990838f1cc5162906)] ?_
  decide +kernel

theorem step109113 : Forces 13 101 11 [1,9,4,0,2,0,6,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step175835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175836⟩, True.intro⟩, step175837⟩, True.intro⟩, step175838⟩, True.intro⟩, step175839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56969 : Forces 13 101 10 [1,9,4,0,2,0,6,0,7,0,5,3] [] Required := by
  refine advance 0 2 ?_ step109113
  decide +kernel

theorem step56970 : Forces 13 101 10 [1,0,4,9,2,0,6,0,7,0,5,3] [] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step56971 : Forces 13 101 10 [1,0,4,0,2,9,6,0,7,0,5,3] [] Required := by
  refine priced 10000 [(217,p 0x193149325a0e250612828f1c831a3082),(218,p 0x19314932520e250612828f1c831a3082),(217,p 0x19314932520e250612828f1c83162882),(652,p 0x192d4926420e14840e1882),(653,p 0xa1082)] ?_
  decide +kernel

theorem step56972 : Forces 13 101 10 [1,0,4,0,2,0,6,9,7,0,5,3] [] Required := by
  refine priced 10005 [(312,p 0x19314918a40b51c992628f1c83162882),(313,p 0x19314918a40b51c992628d1883162882),(313,p 0x19314918a40a51c992628d1883162882)] ?_
  decide +kernel

theorem step56973 : Forces 13 101 10 [1,0,4,0,2,0,6,0,7,9,5,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step25930 : Forces 13 101 9 [1,0,4,0,2,0,6,0,7,0,5,3] [] Required := by
  refine splitGap ?_ step56968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step56969⟩, True.intro⟩, step56970⟩, True.intro⟩, step56971⟩, True.intro⟩, step56972⟩, True.intro⟩, step56973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11739 : Forces 13 101 8 [1,0,4,0,2,0,6,0,7,0,5,3] [] Required := by
  refine advance 10 12 ?_ step25930
  decide +kernel

theorem step11740 : Forces 13 101 8 [1,0,4,0,2,0,6,0,0,7,5,3] [] Required := by
  refine priced 10000 [(370,p 0x1964a41c890628d1483162882),(278,p 0x1954941c890628b14830e1882),(93,p 0x174c841c78e628b14830e1882),(1296,p 0x154c841c78e628b14830e1882),(93,p 0x26890838d18c50e1882)] ?_
  decide +kernel

theorem step4969 : Forces 13 101 7 [1,0,4,0,2,0,6,0,0,0,5,3] [] Required := by
  refine splitGap ?_ step11734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11735⟩, True.intro⟩, step11736⟩, True.intro⟩, step11737⟩, True.intro⟩, step11738⟩, step11739⟩, step11740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11741 : Forces 13 101 8 [1,0,4,0,2,0,0,6,0,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step11742 : Forces 13 101 8 [1,7,4,0,2,0,0,6,0,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step11743 : Forces 13 101 8 [1,0,4,7,2,0,0,6,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a09a6418a1cc4162882),(1,p 0x196494a09a2398a18c4122082),(1,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step109114 : Forces 13 101 11 [1,0,4,0,2,7,0,6,0,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step109115 : Forces 13 101 11 [1,10,4,0,2,7,0,6,0,0,5,3] [] Required := by
  refine priced 9997 [(714,p 0x1964c4a0a92730939478e41862083102),(1429,p 0x5494a439ce),(1428,p 0x5294)] ?_
  decide +kernel

theorem step109116 : Forces 13 101 11 [1,0,4,10,2,7,0,6,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step109117 : Forces 13 101 11 [1,0,4,0,2,7,10,6,0,0,5,3] [] Required := by
  refine priced 9998 [(333,p 0x1964c4a0624e31261892932483224082),(1334,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step109118 : Forces 13 101 11 [1,0,4,0,2,7,0,6,10,0,5,3] [] Required := by
  refine priced 10008 [(63,p 0x19314918a41724e612729120831a3082),(125,p 0x19314918a41724e612728d18831a3082),(562,p 0x19314918a41724e612728d1883162882),(63,p 0x19314918a41524e612728d1883162882),(125,p 0x19314918a41320e610728d1883162882)] ?_
  decide +kernel

theorem step175840 : Forces 13 101 12 [1,0,4,0,2,7,0,6,0,10,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step175841 : Forces 13 101 12 [1,11,4,0,2,7,0,6,0,10,5,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step175842 : Forces 13 101 12 [1,0,4,11,2,7,0,6,0,10,5,3] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step175843 : Forces 13 101 12 [1,0,4,0,2,7,11,6,0,10,5,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step175844 : Forces 13 101 12 [1,0,4,0,2,7,0,6,11,10,5,3] [] Required := by
  refine priced 10 [(1,p 0x1524e612728d1883162882)] ?_
  decide +kernel

theorem step109119 : Forces 13 101 11 [1,0,4,0,2,7,0,6,0,10,5,3] [] Required := by
  refine splitGap ?_ step175840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step175841⟩, True.intro⟩, step175842⟩, True.intro⟩, True.intro⟩, step175843⟩, True.intro⟩, step175844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56974 : Forces 13 101 10 [1,0,4,0,2,7,0,6,0,0,5,3] [] Required := by
  refine splitGap ?_ step109114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step109115⟩, True.intro⟩, step109116⟩, True.intro⟩, True.intro⟩, step109117⟩, True.intro⟩, step109118⟩, step109119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25931 : Forces 13 101 9 [1,0,4,0,2,7,0,6,0,0,5,3] [] Required := by
  refine advance 4 6 ?_ step56974
  decide +kernel

theorem step11744 : Forces 13 101 8 [1,0,4,0,2,7,0,6,0,0,5,3] [] Required := by
  refine advance 10 12 ?_ step25931
  decide +kernel

theorem step56975 : Forces 13 101 10 [1,0,4,0,2,0,7,6,0,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step56976 : Forces 13 101 10 [1,9,4,0,2,0,7,6,0,0,5,3] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step56977 : Forces 13 101 10 [1,0,4,9,2,0,7,6,0,0,5,3] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step56978 : Forces 13 101 10 [1,0,4,0,2,9,7,6,0,0,5,3] [] Required := by
  refine priced 4 [(1,p 0x655252812938b14830e1882)] ?_
  decide +kernel

theorem step56979 : Forces 13 101 10 [1,0,4,0,2,0,7,6,9,0,5,3] [] Required := by
  refine priced 10005 [(312,p 0x19314918a40b51c992628f1c83162882),(313,p 0x19314918a40b51c992628d1883162882),(313,p 0x19314918a40a51c992628d1883162882)] ?_
  decide +kernel

theorem step109120 : Forces 13 101 11 [1,0,4,0,2,0,7,6,0,9,5,3] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step109121 : Forces 13 101 11 [1,10,4,0,2,0,7,6,0,9,5,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step109122 : Forces 13 101 11 [1,0,4,10,2,0,7,6,0,9,5,3] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step109123 : Forces 13 101 11 [1,0,4,0,2,10,7,6,0,9,5,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step109124 : Forces 13 101 11 [1,0,4,0,2,0,7,6,10,9,5,3] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step56980 : Forces 13 101 10 [1,0,4,0,2,0,7,6,0,9,5,3] [] Required := by
  refine splitGap ?_ step109120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step109121⟩, True.intro⟩, step109122⟩, True.intro⟩, step109123⟩, True.intro⟩, True.intro⟩, step109124⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25932 : Forces 13 101 9 [1,0,4,0,2,0,7,6,0,0,5,3] [] Required := by
  refine splitGap ?_ step56975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step56976⟩, True.intro⟩, step56977⟩, True.intro⟩, step56978⟩, True.intro⟩, True.intro⟩, step56979⟩, step56980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11745 : Forces 13 101 8 [1,0,4,0,2,0,7,6,0,0,5,3] [] Required := by
  refine advance 10 12 ?_ step25932
  decide +kernel

theorem step11746 : Forces 13 101 8 [1,0,4,0,2,0,0,6,7,0,5,3] [] Required := by
  refine priced 10 [(1,p 0x32629231482a992628d1883162882)] ?_
  decide +kernel

theorem step11747 : Forces 13 101 8 [1,0,4,0,2,0,0,6,0,7,5,3] [] Required := by
  refine priced 80 [(6,p 0x1931282a890628d1883162882),(1,p 0x17292822890628b14830e1882),(4,p 0x1525282288e628b14830e1882),(3,p 0x4a5244d18c50e1882)] ?_
  decide +kernel

theorem step4970 : Forces 13 101 7 [1,0,4,0,2,0,0,6,0,0,5,3] [] Required := by
  refine splitGap ?_ step11741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11742⟩, True.intro⟩, step11743⟩, True.intro⟩, step11744⟩, step11745⟩, True.intro⟩, step11746⟩, step11747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11748 : Forces 13 101 8 [1,0,4,0,2,0,0,0,6,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step11749 : Forces 13 101 8 [1,7,4,0,2,0,0,0,6,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step11750 : Forces 13 101 8 [1,0,4,7,2,0,0,0,6,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x193149329a6418a1cc4162882),(1,p 0x193149269a2398a18c4122082),(1,p 0x18a51344f18c50e1882)] ?_
  decide +kernel

theorem step11751 : Forces 13 101 8 [1,0,4,0,2,7,0,0,6,0,5,3] [] Required := by
  refine priced 10002 [(385,p 0x32629265524e612728f1c831a3082),(256,p 0x32629265524e612728d1883162882),(256,p 0x3262924d31ce60e728b14830e1882),(257,p 0x3262924d11ce60e728b14830e1882),(513,p 0x14a5111ce70e1882)] ?_
  decide +kernel

theorem step56981 : Forces 13 101 10 [1,0,4,0,2,0,7,0,6,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step175845 : Forces 13 101 12 [1,9,4,0,2,0,7,0,6,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step175846 : Forces 13 101 12 [1,9,4,11,2,0,7,0,6,0,5,3] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step175847 : Forces 13 101 12 [1,9,4,0,2,11,7,0,6,0,5,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step175848 : Forces 13 101 12 [1,9,4,0,2,0,7,11,6,0,5,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e4c931468c41852082902)] ?_
  decide +kernel

theorem step175849 : Forces 13 101 12 [1,9,4,0,2,0,7,0,6,11,5,3] [] Required := by
  refine priced 4 [(1,p 0x990838f1cc5162906)] ?_
  decide +kernel

theorem step109125 : Forces 13 101 11 [1,9,4,0,2,0,7,0,6,0,5,3] [] Required := by
  refine splitGap ?_ step175845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175846⟩, True.intro⟩, step175847⟩, True.intro⟩, step175848⟩, True.intro⟩, step175849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56982 : Forces 13 101 10 [1,9,4,0,2,0,7,0,6,0,5,3] [] Required := by
  refine advance 0 2 ?_ step109125
  decide +kernel

theorem step56983 : Forces 13 101 10 [1,0,4,9,2,0,7,0,6,0,5,3] [] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step56984 : Forces 13 101 10 [1,0,4,0,2,9,7,0,6,0,5,3] [] Required := by
  refine priced 10000 [(217,p 0x193149325a0e250612828f1c831a3082),(218,p 0x19314932520e250612828f1c831a3082),(217,p 0x19314932520e250612828f1c83162882),(652,p 0x192d4926420e14840e1882),(653,p 0xa1082)] ?_
  decide +kernel

theorem step56985 : Forces 13 101 10 [1,0,4,0,2,0,7,9,6,0,5,3] [] Required := by
  refine priced 10005 [(312,p 0x19314918a40b51c992628f1c83162882),(313,p 0x19314918a40b51c992628d1883162882),(313,p 0x19314918a40a51c992628d1883162882)] ?_
  decide +kernel

theorem step56986 : Forces 13 101 10 [1,0,4,0,2,0,7,0,6,9,5,3] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step25933 : Forces 13 101 9 [1,0,4,0,2,0,7,0,6,0,5,3] [] Required := by
  refine splitGap ?_ step56981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step56982⟩, True.intro⟩, step56983⟩, True.intro⟩, step56984⟩, True.intro⟩, step56985⟩, True.intro⟩, step56986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11752 : Forces 13 101 8 [1,0,4,0,2,0,7,0,6,0,5,3] [] Required := by
  refine advance 10 12 ?_ step25933
  decide +kernel

theorem step11753 : Forces 13 101 8 [1,0,4,0,2,0,0,7,6,0,5,3] [] Required := by
  refine priced 10 [(1,p 0x32629231482a992628d1883162882)] ?_
  decide +kernel

theorem step11754 : Forces 13 101 8 [1,0,4,0,2,0,0,0,6,7,5,3] [] Required := by
  refine priced 10003 [(556,p 0xca6990628d1883162882),(555,p 0x9a688e628b1483122082),(556,p 0x9a278e628910830e1882)] ?_
  decide +kernel

theorem step4971 : Forces 13 101 7 [1,0,4,0,2,0,0,0,6,0,5,3] [] Required := by
  refine splitGap ?_ step11748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11749⟩, True.intro⟩, step11750⟩, True.intro⟩, step11751⟩, step11752⟩, step11753⟩, True.intro⟩, step11754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4972 : Forces 13 101 7 [1,0,4,0,2,0,0,0,0,6,5,3] [] Required := by
  refine priced 10000 [(536,p 0x32caa890628d1883162882),(89,p 0x32aa288e628b14830e1882),(446,p 0x2e9a288e628b14830e1882),(179,p 0x2e9a278e628b14830e1882),(446,p 0x2a9a278e628b14830e1882),(268,p 0x4d144d18c50e1882)] ?_
  decide +kernel

theorem step1822 : Forces 13 101 6 [1,0,4,0,2,0,0,0,0,0,5,3] [] Required := by
  refine splitGap ?_ step4965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4966⟩, True.intro⟩, step4967⟩, True.intro⟩, step4968⟩, step4969⟩, step4970⟩, step4971⟩, step4972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step545 : Forces 13 101 5 [1,0,0,4,2,0,0,0,0,0,0,3] [] Required := by
  refine priced 10000 [(270,p 0x32cb2cae990628831079a3082),(361,p 0x32cb2ca699062873105962882),(270,p 0x32cb2ca689062873105962882),(90,p 0x32cb29a688e62873105962882),(180,p 0x32c92948f18c60a1082),(30,p 0x3262941ce70a1082),(180,p 0x3252941ce70a1082)] ?_
  decide +kernel

theorem step546 : Forces 13 101 5 [1,0,0,0,2,4,0,0,0,0,0,3] [] Required := by
  refine priced 10001 [(72,p 0x32cb2caa49cc24e51e79a3082),(363,p 0x32cb2caa49cc24e51e69a3082),(72,p 0x32cb2ca649cc24e51e69a3082),(145,p 0x32cb2aa241cc20e51a58e1882),(73,p 0x32cae9a241cc20e51a48e1882),(724,p 0x32caa9a239cc1ce51a38e1882),(73,p 0x32caa99e39cc1ce51638e1882),(435,p 0x6554c842038a1082)] ?_
  decide +kernel

theorem step1823 : Forces 13 101 6 [1,0,0,0,2,0,4,0,0,0,0,3] [5] Required := by
  refine priced 18 [(1,p 0x32cb2c92839320c51e5962882),(1,p 0x32cb299283911cc51a4922082),(1,p 0x32ca6990838f18c51638e1882)] ?_
  decide +kernel

theorem step11755 : Forces 13 101 8 [1,5,0,0,2,0,4,0,0,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c990628f2c518828c2),(1,p 0x196594c941c88e628d24418820c2),(1,p 0x196534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step25934 : Forces 13 101 9 [1,5,7,0,2,0,4,0,0,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c831478a41852082902),(1,p 0xcb2ca64a0e44731468841842082102),(1,p 0xcb29a6420e3c63142908)] ?_
  decide +kernel

theorem step25935 : Forces 13 101 9 [1,5,7,8,2,0,4,0,0,0,0,3] [] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4c83143988),(1,p 0xcb2ca64a0e4473143188),(1,p 0x6594d321071e318a)] ?_
  decide +kernel

theorem step25936 : Forces 13 101 9 [1,5,7,0,2,8,4,0,0,0,0,3] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step25937 : Forces 13 101 9 [1,5,7,0,2,0,4,8,0,0,0,3] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step56987 : Forces 13 101 10 [1,5,7,0,2,0,4,0,8,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step56988 : Forces 13 101 10 [1,5,7,9,2,0,4,0,8,0,0,3] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step56989 : Forces 13 101 10 [1,5,7,0,2,9,4,0,8,0,0,3] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step56990 : Forces 13 101 10 [1,5,7,0,2,0,4,9,8,0,0,3] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step56991 : Forces 13 101 10 [1,5,7,0,2,0,4,0,8,9,0,3] [] Required := by
  refine priced 11 [(1,p 0x3262d431692a520e44831468a41852082902),(1,p 0x19316a26420e3c73142908)] ?_
  decide +kernel

theorem step56992 : Forces 13 101 10 [1,5,7,0,2,0,4,0,8,0,9,3] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step25938 : Forces 13 101 9 [1,5,7,0,2,0,4,0,8,0,0,3] [] Required := by
  refine splitGap ?_ step56987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56988⟩, True.intro⟩, step56989⟩, True.intro⟩, step56990⟩, True.intro⟩, step56991⟩, step56992⟩, True.intro⟩
  decide +kernel

theorem step25939 : Forces 13 101 9 [1,5,7,0,2,0,4,0,0,8,0,3] [] Required := by
  refine priced 11 [(1,p 0x64c5a8caa520e44831468a41852082902),(1,p 0x64c5a8aa6420e3c73142908)] ?_
  decide +kernel

theorem step56993 : Forces 13 101 10 [1,5,7,0,2,0,4,0,0,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step56994 : Forces 13 101 10 [1,5,7,9,2,0,4,0,0,0,8,3] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step56995 : Forces 13 101 10 [1,5,7,0,2,9,4,0,0,0,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step56996 : Forces 13 101 10 [1,5,7,0,2,0,4,9,0,0,8,3] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step109126 : Forces 13 101 11 [1,5,7,0,2,0,4,0,9,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step109127 : Forces 13 101 11 [1,5,7,10,2,0,4,0,9,0,8,3] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step109128 : Forces 13 101 11 [1,5,7,0,2,10,4,0,9,0,8,3] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step433149 : Forces 13 101 16 [1,5,7,0,2,0,4,10,9,0,8,3] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step433150 : Forces 13 101 16 [1,5,7,15,2,0,4,10,9,0,8,3] [] Required := by
  refine priced 7 [(1,p 0x64c52452904473143188)] ?_
  decide +kernel

theorem step433151 : Forces 13 101 16 [1,5,7,0,2,15,4,10,9,0,8,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step433152 : Forces 13 101 16 [1,5,7,0,2,0,4,10,9,15,8,3] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step406387 : Forces 13 101 15 [1,5,7,0,2,0,4,10,9,0,8,3] [] Required := by
  refine splitGap ?_ step433149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433150⟩, True.intro⟩, step433151⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353979 : Forces 13 101 14 [1,5,7,0,2,0,4,10,9,0,8,3] [] Required := by
  refine advance 6 8 ?_ step406387
  decide +kernel

theorem step263834 : Forces 13 101 13 [1,5,7,0,2,0,4,10,9,0,8,3] [] Required := by
  refine advance 0 3 ?_ step353979
  decide +kernel

theorem step175850 : Forces 13 101 12 [1,5,7,0,2,0,4,10,9,0,8,3] [] Required := by
  refine advance 1 3 ?_ step263834
  decide +kernel

theorem step109129 : Forces 13 101 11 [1,5,7,0,2,0,4,10,9,0,8,3] [] Required := by
  refine advance 10 12 ?_ step175850
  decide +kernel

theorem step406388 : Forces 13 101 15 [1,5,7,0,2,0,4,0,9,10,8,3] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step406389 : Forces 13 101 15 [1,5,7,14,2,0,4,0,9,10,8,3] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step406390 : Forces 13 101 15 [1,5,7,0,2,14,4,0,9,10,8,3] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step406391 : Forces 13 101 15 [1,5,7,0,2,0,4,14,9,10,8,3] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step353980 : Forces 13 101 14 [1,5,7,0,2,0,4,0,9,10,8,3] [] Required := by
  refine splitGap ?_ step406388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406389⟩, True.intro⟩, step406390⟩, True.intro⟩, step406391⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263835 : Forces 13 101 13 [1,5,7,0,2,0,4,0,9,10,8,3] [] Required := by
  refine advance 0 3 ?_ step353980
  decide +kernel

theorem step175851 : Forces 13 101 12 [1,5,7,0,2,0,4,0,9,10,8,3] [] Required := by
  refine advance 1 3 ?_ step263835
  decide +kernel

theorem step109130 : Forces 13 101 11 [1,5,7,0,2,0,4,0,9,10,8,3] [] Required := by
  refine advance 10 12 ?_ step175851
  decide +kernel

theorem step56997 : Forces 13 101 10 [1,5,7,0,2,0,4,0,9,0,8,3] [] Required := by
  refine splitGap ?_ step109126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109127⟩, True.intro⟩, step109128⟩, True.intro⟩, step109129⟩, True.intro⟩, step109130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109131 : Forces 13 101 11 [1,5,7,0,2,0,4,0,0,9,8,3] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step109132 : Forces 13 101 11 [1,5,7,10,2,0,4,0,0,9,8,3] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step109133 : Forces 13 101 11 [1,5,7,0,2,10,4,0,0,9,8,3] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step433153 : Forces 13 101 16 [1,5,7,0,2,0,4,10,0,9,8,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step433154 : Forces 13 101 16 [1,5,7,15,2,0,4,10,0,9,8,3] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step433155 : Forces 13 101 16 [1,5,7,0,2,15,4,10,0,9,8,3] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step444860 : Forces 13 101 17 [1,5,7,0,2,0,4,10,15,9,8,3] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step444861 : Forces 13 101 17 [1,5,7,16,2,0,4,10,15,9,8,3] [] Required := by
  refine collision 2 5 7 9 25 ?_
  decide +kernel

theorem step444862 : Forces 13 101 17 [1,5,7,0,2,16,4,10,15,9,8,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step433156 : Forces 13 101 16 [1,5,7,0,2,0,4,10,15,9,8,3] [] Required := by
  refine splitGap ?_ step444860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444861⟩, True.intro⟩, step444862⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406392 : Forces 13 101 15 [1,5,7,0,2,0,4,10,0,9,8,3] [] Required := by
  refine splitGap ?_ step433153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433154⟩, True.intro⟩, step433155⟩, True.intro⟩, True.intro⟩, step433156⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353981 : Forces 13 101 14 [1,5,7,0,2,0,4,10,0,9,8,3] [] Required := by
  refine advance 6 8 ?_ step406392
  decide +kernel

theorem step263836 : Forces 13 101 13 [1,5,7,0,2,0,4,10,0,9,8,3] [] Required := by
  refine advance 0 3 ?_ step353981
  decide +kernel

theorem step175852 : Forces 13 101 12 [1,5,7,0,2,0,4,10,0,9,8,3] [] Required := by
  refine advance 1 3 ?_ step263836
  decide +kernel

theorem step109134 : Forces 13 101 11 [1,5,7,0,2,0,4,10,0,9,8,3] [] Required := by
  refine advance 10 12 ?_ step175852
  decide +kernel

theorem step406393 : Forces 13 101 15 [1,5,7,0,2,0,4,0,10,9,8,3] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step406394 : Forces 13 101 15 [1,5,7,14,2,0,4,0,10,9,8,3] [] Required := by
  refine collision 0 4 8 11 27 ?_
  decide +kernel

theorem step406395 : Forces 13 101 15 [1,5,7,0,2,14,4,0,10,9,8,3] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step433157 : Forces 13 101 16 [1,5,7,0,2,0,4,14,10,9,8,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step433158 : Forces 13 101 16 [1,5,7,15,2,0,4,14,10,9,8,3] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step433159 : Forces 13 101 16 [1,5,7,0,2,15,4,14,10,9,8,3] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step406396 : Forces 13 101 15 [1,5,7,0,2,0,4,14,10,9,8,3] [] Required := by
  refine splitGap ?_ step433157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433158⟩, True.intro⟩, step433159⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353982 : Forces 13 101 14 [1,5,7,0,2,0,4,0,10,9,8,3] [] Required := by
  refine splitGap ?_ step406393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406394⟩, True.intro⟩, step406395⟩, True.intro⟩, step406396⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263837 : Forces 13 101 13 [1,5,7,0,2,0,4,0,10,9,8,3] [] Required := by
  refine advance 0 3 ?_ step353982
  decide +kernel

theorem step175853 : Forces 13 101 12 [1,5,7,0,2,0,4,0,10,9,8,3] [] Required := by
  refine advance 1 3 ?_ step263837
  decide +kernel

theorem step109135 : Forces 13 101 11 [1,5,7,0,2,0,4,0,10,9,8,3] [] Required := by
  refine advance 10 12 ?_ step175853
  decide +kernel

theorem step56998 : Forces 13 101 10 [1,5,7,0,2,0,4,0,0,9,8,3] [] Required := by
  refine splitGap ?_ step109131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109132⟩, True.intro⟩, step109133⟩, True.intro⟩, step109134⟩, step109135⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25940 : Forces 13 101 9 [1,5,7,0,2,0,4,0,0,0,8,3] [] Required := by
  refine splitGap ?_ step56993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56994⟩, True.intro⟩, step56995⟩, True.intro⟩, step56996⟩, step56997⟩, step56998⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11756 : Forces 13 101 8 [1,5,7,0,2,0,4,0,0,0,0,3] [] Required := by
  refine splitGap ?_ step25934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step25935⟩, True.intro⟩, step25936⟩, True.intro⟩, step25937⟩, step25938⟩, step25939⟩, step25940⟩, True.intro⟩
  decide +kernel

theorem step11757 : Forces 13 101 8 [1,5,0,7,2,0,4,0,0,0,0,3] [] Required := by
  refine priced 9 [(1,p 0xcb2caa520e4c831439882c518828c2),(1,p 0x2e5294)] ?_
  decide +kernel

theorem step11758 : Forces 13 101 8 [1,5,0,0,2,7,4,0,0,0,0,3] [] Required := by
  refine priced 10005 [(417,p 0xcb2cb25a0e29061282913c718838c2),(416,p 0x32caa990838d1c318818c2),(834,p 0x32caa990838b1c318818c2),(416,p 0xb5ac4a52)] ?_
  decide +kernel

end Pure13L101
