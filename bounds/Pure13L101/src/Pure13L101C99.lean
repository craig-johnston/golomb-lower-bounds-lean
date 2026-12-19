import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step23243 : Forces 13 101 9 [1,2,0,0,5,0,6,0,7,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step23244 : Forces 13 101 9 [1,2,8,0,5,0,6,0,7,0,0,4] [] Required := by
  refine priced 10000 [(370,p 0x65931492a520e4c831468a41852082902),(741,p 0x65931492a4a0e44831468a41852082902),(1482,p 0xc94a508420318c),(370,p 0x5ca528318c)] ?_
  decide +kernel

theorem step23245 : Forces 13 101 9 [1,2,0,8,5,0,6,0,7,0,0,4] [] Required := by
  refine priced 9999 [(833,p 0x65931492e520e4c831439882c518828c2),(278,p 0x65931492a4a0e44731439882c518828c2),(556,p 0x5ca528318c)] ?_
  decide +kernel

theorem step51918 : Forces 13 101 10 [1,2,0,0,5,8,6,0,7,0,0,4] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step51919 : Forces 13 101 10 [1,2,9,0,5,8,6,0,7,0,0,4] [] Required := by
  refine priced 9997 [(526,p 0x32c98a499310714830a41478e41872083902),(527,p 0xcae52924c841c2108),(1052,p 0x64a5282108)] ?_
  decide +kernel

theorem step51920 : Forces 13 101 10 [1,2,0,9,5,8,6,0,7,0,0,4] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step51921 : Forces 13 101 10 [1,2,0,0,5,8,6,9,7,0,0,4] [] Required := by
  refine priced 18 [(1,p 0x659314918a40f2c518828c2),(1,p 0x32c98a48d24418820c2),(1,p 0xc98a50b1c318818c2)] ?_
  decide +kernel

theorem step102897 : Forces 13 101 11 [1,2,0,0,5,8,6,0,7,9,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step102898 : Forces 13 101 11 [1,2,10,0,5,8,6,0,7,9,0,4] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step102899 : Forces 13 101 11 [1,2,0,10,5,8,6,0,7,9,0,4] [] Required := by
  refine priced 9 [(1,p 0xc98b50c5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step102900 : Forces 13 101 11 [1,2,0,0,5,8,6,10,7,9,0,4] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step102901 : Forces 13 101 11 [1,2,0,0,5,8,6,0,7,9,10,4] [] Required := by
  refine collision 5 7 10 12 14 ?_
  decide +kernel

theorem step51922 : Forces 13 101 10 [1,2,0,0,5,8,6,0,7,9,0,4] [] Required := by
  refine splitGap ?_ step102897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102898⟩, step102899⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102900⟩, True.intro⟩, True.intro⟩, step102901⟩, True.intro⟩
  decide +kernel

theorem step51923 : Forces 13 101 10 [1,2,0,0,5,8,6,0,7,0,9,4] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step23246 : Forces 13 101 9 [1,2,0,0,5,8,6,0,7,0,0,4] [] Required := by
  refine splitGap ?_ step51918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51919⟩, step51920⟩, True.intro⟩, True.intro⟩, True.intro⟩, step51921⟩, True.intro⟩, step51922⟩, step51923⟩, True.intro⟩
  decide +kernel

theorem step23247 : Forces 13 101 9 [1,2,0,0,5,0,6,8,7,0,0,4] [] Required := by
  refine priced 9 [(1,p 0x659314916a40a51c992628d2c518828c2)] ?_
  decide +kernel

theorem step51924 : Forces 13 101 10 [1,2,0,0,5,0,6,0,7,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step102902 : Forces 13 101 11 [1,2,9,0,5,0,6,0,7,8,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step102903 : Forces 13 101 11 [1,2,9,10,5,0,6,0,7,8,0,4] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step102904 : Forces 13 101 11 [1,2,9,0,5,10,6,0,7,8,0,4] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step102905 : Forces 13 101 11 [1,2,9,0,5,0,6,10,7,8,0,4] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step102906 : Forces 13 101 11 [1,2,9,0,5,0,6,0,7,8,10,4] [] Required := by
  refine priced 10001 [(556,p 0x2a520e44731468a41852082902),(555,p 0x2a4a0e3c731458841842082102),(1111,p 0x26420e3c73142908)] ?_
  decide +kernel

theorem step51925 : Forces 13 101 10 [1,2,9,0,5,0,6,0,7,8,0,4] [] Required := by
  refine splitGap ?_ step102902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step102903⟩, True.intro⟩, step102904⟩, True.intro⟩, step102905⟩, True.intro⟩, True.intro⟩, step102906⟩, True.intro⟩
  decide +kernel

theorem step51926 : Forces 13 101 10 [1,2,0,9,5,0,6,0,7,8,0,4] [] Required := by
  refine priced 9999 [(833,p 0x3262d431692e520e4c831439882c518828c2),(278,p 0x3262d431692a4a0e44731439882c518828c2),(556,p 0xb5ac318c)] ?_
  decide +kernel

theorem step51927 : Forces 13 101 10 [1,2,0,0,5,9,6,0,7,8,0,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step51928 : Forces 13 101 10 [1,2,0,0,5,0,6,9,7,8,0,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step102907 : Forces 13 101 11 [1,2,0,0,5,0,6,0,7,8,9,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step102908 : Forces 13 101 11 [1,2,10,0,5,0,6,0,7,8,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step102909 : Forces 13 101 11 [1,2,0,10,5,0,6,0,7,8,9,4] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step102910 : Forces 13 101 11 [1,2,0,0,5,10,6,0,7,8,9,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step102911 : Forces 13 101 11 [1,2,0,0,5,0,6,10,7,8,9,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step51929 : Forces 13 101 10 [1,2,0,0,5,0,6,0,7,8,9,4] [] Required := by
  refine splitGap ?_ step102907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102908⟩, step102909⟩, True.intro⟩, step102910⟩, True.intro⟩, step102911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23248 : Forces 13 101 9 [1,2,0,0,5,0,6,0,7,8,0,4] [] Required := by
  refine splitGap ?_ step51924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51925⟩, step51926⟩, True.intro⟩, step51927⟩, True.intro⟩, step51928⟩, True.intro⟩, True.intro⟩, step51929⟩, True.intro⟩
  decide +kernel

theorem step51930 : Forces 13 101 10 [1,2,0,0,5,0,6,0,7,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step51931 : Forces 13 101 10 [1,2,9,0,5,0,6,0,7,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step51932 : Forces 13 101 10 [1,2,0,9,5,0,6,0,7,0,8,4] [] Required := by
  refine priced 9999 [(833,p 0x1931492e520e4c831439882c518828c2),(278,p 0x1931492a4a0e44731439882c518828c2),(556,p 0xa528318c)] ?_
  decide +kernel

theorem step102912 : Forces 13 101 11 [1,2,0,0,5,9,6,0,7,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step102913 : Forces 13 101 11 [1,2,10,0,5,9,6,0,7,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step102914 : Forces 13 101 11 [1,2,0,10,5,9,6,0,7,0,8,4] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step102915 : Forces 13 101 11 [1,2,0,0,5,9,6,10,7,0,8,4] [] Required := by
  refine priced 9999 [(476,p 0x326292314816a38f2c518828c2),(476,p 0x326292314814a38f2c518828c2),(477,p 0x91c318818c2)] ?_
  decide +kernel

theorem step168903 : Forces 13 101 12 [1,2,0,0,5,9,6,0,7,10,8,4] [11] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step168904 : Forces 13 101 12 [1,2,11,0,5,9,6,0,7,10,8,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step168905 : Forces 13 101 12 [1,2,0,11,5,9,6,0,7,10,8,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step168906 : Forces 13 101 12 [1,2,0,0,5,9,6,11,7,10,8,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step102916 : Forces 13 101 11 [1,2,0,0,5,9,6,0,7,10,8,4] [] Required := by
  refine splitGap ?_ step168903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168904⟩, step168905⟩, True.intro⟩, True.intro⟩, True.intro⟩, step168906⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51933 : Forces 13 101 10 [1,2,0,0,5,9,6,0,7,0,8,4] [] Required := by
  refine splitGap ?_ step102912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102913⟩, step102914⟩, True.intro⟩, True.intro⟩, True.intro⟩, step102915⟩, True.intro⟩, step102916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51934 : Forces 13 101 10 [1,2,0,0,5,0,6,9,7,0,8,4] [] Required := by
  refine priced 9996 [(290,p 0x19314918a40b51c992628f2c518828c2),(435,p 0x19314916a40a51c992628f2c518828c2),(289,p 0x19314916a40a51c992628d2c518828c2),(145,p 0x294a0c63091c318818c2),(145,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step102917 : Forces 13 101 11 [1,2,0,0,5,0,6,0,7,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step102918 : Forces 13 101 11 [1,2,10,0,5,0,6,0,7,9,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step168907 : Forces 13 101 12 [1,2,0,10,5,0,6,0,7,9,8,4] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step168908 : Forces 13 101 12 [1,2,11,10,5,0,6,0,7,9,8,4] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step168909 : Forces 13 101 12 [1,2,0,10,5,11,6,0,7,9,8,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step168910 : Forces 13 101 12 [1,2,0,10,5,0,6,11,7,9,8,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step102919 : Forces 13 101 11 [1,2,0,10,5,0,6,0,7,9,8,4] [] Required := by
  refine splitGap ?_ step168907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168908⟩, True.intro⟩, True.intro⟩, step168909⟩, True.intro⟩, step168910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step102920 : Forces 13 101 11 [1,2,0,0,5,10,6,0,7,9,8,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step102921 : Forces 13 101 11 [1,2,0,0,5,0,6,10,7,9,8,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step51935 : Forces 13 101 10 [1,2,0,0,5,0,6,0,7,9,8,4] [] Required := by
  refine splitGap ?_ step102917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102918⟩, step102919⟩, True.intro⟩, step102920⟩, True.intro⟩, step102921⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23249 : Forces 13 101 9 [1,2,0,0,5,0,6,0,7,0,8,4] [] Required := by
  refine splitGap ?_ step51930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51931⟩, step51932⟩, True.intro⟩, step51933⟩, True.intro⟩, step51934⟩, True.intro⟩, step51935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10738 : Forces 13 101 8 [1,2,0,0,5,0,6,0,7,0,0,4] [] Required := by
  refine splitGap ?_ step23243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23244⟩, step23245⟩, True.intro⟩, step23246⟩, True.intro⟩, step23247⟩, True.intro⟩, step23248⟩, step23249⟩, True.intro⟩
  decide +kernel

theorem step23250 : Forces 13 101 9 [1,2,0,0,5,0,6,0,0,7,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step23251 : Forces 13 101 9 [1,2,8,0,5,0,6,0,0,7,0,4] [] Required := by
  refine priced 10 [(1,p 0x64c5a8caa520e44831468a41852082902),(1,p 0x64c5a8aa2420e3c63142108)] ?_
  decide +kernel

theorem step23252 : Forces 13 101 9 [1,2,0,8,5,0,6,0,0,7,0,4] [] Required := by
  refine priced 10000 [(370,p 0x64c5a8cae520e4c831441882c518828c2),(371,p 0x64c5a8cae520e4c831439882c518828c2),(370,p 0x64c5a8caa4a0e44731439882c518828c2),(370,p 0xb5ac318c)] ?_
  decide +kernel

theorem step23253 : Forces 13 101 9 [1,2,0,0,5,8,6,0,0,7,0,4] [] Required := by
  refine priced 9999 [(370,p 0x64c5a8cb2620e29061482913c718838c2),(371,p 0x19316a2e990838d1c318818c2),(370,p 0x19316a2a990838d1c318818c2),(741,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step51936 : Forces 13 101 10 [1,2,0,0,5,0,6,8,0,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step51937 : Forces 13 101 10 [1,2,9,0,5,0,6,8,0,7,0,4] [] Required := by
  refine priced 10003 [(1053,p 0x3262d464a4a0524e44831468a41852082902),(526,p 0x64b5a84a523c63142108),(1053,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step51938 : Forces 13 101 10 [1,2,0,9,5,0,6,8,0,7,0,4] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step51939 : Forces 13 101 10 [1,2,0,0,5,9,6,8,0,7,0,4] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step51940 : Forces 13 101 10 [1,2,0,0,5,0,6,8,9,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step102922 : Forces 13 101 11 [1,2,0,0,5,0,6,8,0,7,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step102923 : Forces 13 101 11 [1,2,10,0,5,0,6,8,0,7,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step102924 : Forces 13 101 11 [1,2,0,10,5,0,6,8,0,7,9,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step102925 : Forces 13 101 11 [1,2,0,0,5,10,6,8,0,7,9,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step102926 : Forces 13 101 11 [1,2,0,0,5,0,6,8,10,7,9,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step51941 : Forces 13 101 10 [1,2,0,0,5,0,6,8,0,7,9,4] [] Required := by
  refine splitGap ?_ step102922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102923⟩, step102924⟩, True.intro⟩, step102925⟩, True.intro⟩, True.intro⟩, step102926⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23254 : Forces 13 101 9 [1,2,0,0,5,0,6,8,0,7,0,4] [] Required := by
  refine splitGap ?_ step51936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51937⟩, step51938⟩, True.intro⟩, step51939⟩, True.intro⟩, True.intro⟩, step51940⟩, True.intro⟩, step51941⟩, True.intro⟩
  decide +kernel

theorem step51942 : Forces 13 101 10 [1,2,0,0,5,0,6,0,8,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step51943 : Forces 13 101 10 [1,2,9,0,5,0,6,0,8,7,0,4] [] Required := by
  refine priced 10000 [(286,p 0x3262d431692e520e44831468a41852082902),(571,p 0x3262d431692a520e44731468a41852082902),(1143,p 0x19316a26420e3c73142908)] ?_
  decide +kernel

theorem step51944 : Forces 13 101 10 [1,2,0,9,5,0,6,0,8,7,0,4] [] Required := by
  refine priced 9999 [(833,p 0x3262d431692e520e4c831439882c518828c2),(278,p 0x3262d431692a4a0e44731439882c518828c2),(556,p 0xb5ac318c)] ?_
  decide +kernel

theorem step51945 : Forces 13 101 10 [1,2,0,0,5,9,6,0,8,7,0,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step51946 : Forces 13 101 10 [1,2,0,0,5,0,6,9,8,7,0,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step102927 : Forces 13 101 11 [1,2,0,0,5,0,6,0,8,7,9,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step102928 : Forces 13 101 11 [1,2,10,0,5,0,6,0,8,7,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step102929 : Forces 13 101 11 [1,2,0,10,5,0,6,0,8,7,9,4] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step102930 : Forces 13 101 11 [1,2,0,0,5,10,6,0,8,7,9,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step102931 : Forces 13 101 11 [1,2,0,0,5,0,6,10,8,7,9,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step51947 : Forces 13 101 10 [1,2,0,0,5,0,6,0,8,7,9,4] [] Required := by
  refine splitGap ?_ step102927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102928⟩, step102929⟩, True.intro⟩, step102930⟩, True.intro⟩, step102931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23255 : Forces 13 101 9 [1,2,0,0,5,0,6,0,8,7,0,4] [] Required := by
  refine splitGap ?_ step51942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51943⟩, step51944⟩, True.intro⟩, step51945⟩, True.intro⟩, step51946⟩, True.intro⟩, True.intro⟩, step51947⟩, True.intro⟩
  decide +kernel

theorem step51948 : Forces 13 101 10 [1,2,0,0,5,0,6,0,0,7,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step51949 : Forces 13 101 10 [1,2,9,0,5,0,6,0,0,7,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step102932 : Forces 13 101 11 [1,2,0,9,5,0,6,0,0,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step102933 : Forces 13 101 11 [1,2,10,9,5,0,6,0,0,7,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step102934 : Forces 13 101 11 [1,2,0,9,5,10,6,0,0,7,8,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step102935 : Forces 13 101 11 [1,2,0,9,5,0,6,10,0,7,8,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step168911 : Forces 13 101 12 [1,2,0,9,5,0,6,0,10,7,8,4] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step168912 : Forces 13 101 12 [1,2,11,9,5,0,6,0,10,7,8,4] [] Required := by
  refine collision 2 5 8 11 25 ?_
  decide +kernel

theorem step168913 : Forces 13 101 12 [1,2,0,9,5,11,6,0,10,7,8,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step168914 : Forces 13 101 12 [1,2,0,9,5,0,6,11,10,7,8,4] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step102936 : Forces 13 101 11 [1,2,0,9,5,0,6,0,10,7,8,4] [] Required := by
  refine splitGap ?_ step168911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step168912⟩, True.intro⟩, True.intro⟩, step168913⟩, True.intro⟩, step168914⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51950 : Forces 13 101 10 [1,2,0,9,5,0,6,0,0,7,8,4] [] Required := by
  refine splitGap ?_ step102932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102933⟩, True.intro⟩, True.intro⟩, step102934⟩, True.intro⟩, step102935⟩, step102936⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51951 : Forces 13 101 10 [1,2,0,0,5,9,6,0,0,7,8,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step51952 : Forces 13 101 10 [1,2,0,0,5,0,6,9,0,7,8,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step102937 : Forces 13 101 11 [1,2,0,0,5,0,6,0,9,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step102938 : Forces 13 101 11 [1,2,10,0,5,0,6,0,9,7,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step102939 : Forces 13 101 11 [1,2,0,10,5,0,6,0,9,7,8,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step102940 : Forces 13 101 11 [1,2,0,0,5,10,6,0,9,7,8,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step102941 : Forces 13 101 11 [1,2,0,0,5,0,6,10,9,7,8,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step51953 : Forces 13 101 10 [1,2,0,0,5,0,6,0,9,7,8,4] [] Required := by
  refine splitGap ?_ step102937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step102938⟩, step102939⟩, True.intro⟩, step102940⟩, True.intro⟩, step102941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23256 : Forces 13 101 9 [1,2,0,0,5,0,6,0,0,7,8,4] [] Required := by
  refine splitGap ?_ step51948 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51949⟩, step51950⟩, True.intro⟩, step51951⟩, True.intro⟩, step51952⟩, step51953⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10739 : Forces 13 101 8 [1,2,0,0,5,0,6,0,0,7,0,4] [] Required := by
  refine splitGap ?_ step23250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23251⟩, step23252⟩, True.intro⟩, step23253⟩, True.intro⟩, step23254⟩, step23255⟩, True.intro⟩, step23256⟩, True.intro⟩
  decide +kernel

end Pure13L101
