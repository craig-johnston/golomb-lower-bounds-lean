import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step19968 : Forces 13 101 8 [2,1,0,0,0,0,6,0,5,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x1964c524c92839344f2c518828c2),(1,p 0x1964c52499283913cd24418820c2),(1,p 0x64c528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step19969 : Forces 13 101 8 [2,1,7,0,0,0,6,0,5,0,0,4] [] Required := by
  refine priced 9999 [(588,p 0xcb2629254a41c9a278a41852082902),(588,p 0xcb25a924c941c79e58841842082102),(589,p 0xcae52924c841c7962108),(588,p 0xc94a5084207962108),(588,p 0xb5ac294a)] ?_
  decide +kernel

theorem step19970 : Forces 13 101 8 [2,1,0,7,0,0,6,0,5,0,0,4] [] Required := by
  refine priced 9999 [(370,p 0xcb262925ca41c9a239482c518828c2),(371,p 0xcb2629254a41c99e39482c518828c2),(185,p 0xcb2629254a41c99e394824418820c2),(370,p 0xcb262924c941c89e314824418820c2)] ?_
  decide +kernel

theorem step45116 : Forces 13 101 9 [2,1,0,0,7,0,6,0,5,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step45117 : Forces 13 101 9 [2,1,8,0,7,0,6,0,5,0,0,4] [] Required := by
  refine priced 10000 [(556,p 0x65931492a520e4c831468a41852082902),(277,p 0x65931492a4a0e4c831468a41852082902),(278,p 0x65931492a4a0e44731468a41852082902),(1111,p 0xc94a508420318c),(556,p 0x64a528318c)] ?_
  decide +kernel

theorem step45118 : Forces 13 101 9 [2,1,0,8,7,0,6,0,5,0,0,4] [] Required := by
  refine priced 10002 [(128,p 0x659314932620e54a31449883c718838c2),(577,p 0x6593149324a0e4c831439882c518828c2),(321,p 0x65931492a4a0e44731439882c518828c2)] ?_
  decide +kernel

theorem step93041 : Forces 13 101 10 [2,1,0,0,7,8,6,0,5,0,0,4] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step93042 : Forces 13 101 10 [2,1,9,0,7,8,6,0,5,0,0,4] [] Required := by
  refine priced 10003 [(488,p 0x32c98a497290712830941478e41872083902),(1219,p 0xcae52924c841c2108),(976,p 0x32a94a4884202108)] ?_
  decide +kernel

theorem step93043 : Forces 13 101 10 [2,1,0,9,7,8,6,0,5,0,0,4] [] Required := by
  refine priced 10000 [(667,p 0x1964c524c928389418420a2c518828c2),(666,p 0xcb262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step93044 : Forces 13 101 10 [2,1,0,0,7,8,6,9,5,0,0,4] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step93045 : Forces 13 101 10 [2,1,0,0,7,8,6,0,5,9,0,4] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step156025 : Forces 13 101 11 [2,1,0,0,7,8,6,0,5,0,9,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step156026 : Forces 13 101 11 [2,1,10,0,7,8,6,0,5,0,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step156027 : Forces 13 101 11 [2,1,0,10,7,8,6,0,5,0,9,4] [] Required := by
  refine priced 10002 [(417,p 0x64c524c9483894184a0a34618830c2),(833,p 0x32629254941c420c24418820c2)] ?_
  decide +kernel

theorem step156028 : Forces 13 101 11 [2,1,0,0,7,8,6,10,5,0,9,4] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step156029 : Forces 13 101 11 [2,1,0,0,7,8,6,0,5,10,9,4] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step93046 : Forces 13 101 10 [2,1,0,0,7,8,6,0,5,0,9,4] [] Required := by
  refine splitGap ?_ step156025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156026⟩, step156027⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156028⟩, True.intro⟩, step156029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45119 : Forces 13 101 9 [2,1,0,0,7,8,6,0,5,0,0,4] [] Required := by
  refine splitGap ?_ step93041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93042⟩, step93043⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93044⟩, True.intro⟩, step93045⟩, step93046⟩, True.intro⟩
  decide +kernel

theorem step45120 : Forces 13 101 9 [2,1,0,0,7,0,6,8,5,0,0,4] [] Required := by
  refine priced 9996 [(345,p 0x659314918a40b51c992628f2c518828c2),(345,p 0x659314916a40a51c992628f2c518828c2),(344,p 0x659314916a40a51c992628d2c518828c2),(345,p 0x2d6b0e18c4)] ?_
  decide +kernel

theorem step45121 : Forces 13 101 9 [2,1,0,0,7,0,6,0,5,8,0,4] [] Required := by
  refine priced 10003 [(575,p 0x64c5a862d25ca41c990628f2c518828c2),(230,p 0x64c5a862d254a41c88e628f2c518828c2),(115,p 0x64c5a862d254941c78e628b24418820c2),(689,p 0x64c5a85ad24c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step93047 : Forces 13 101 10 [2,1,0,0,7,0,6,0,5,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step93048 : Forces 13 101 10 [2,1,9,0,7,0,6,0,5,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step93049 : Forces 13 101 10 [2,1,0,9,7,0,6,0,5,0,8,4] [] Required := by
  refine priced 10001 [(769,p 0x1931492e520e4c831439882c518828c2),(385,p 0x1931492a4a0e44731439882c518820c2),(384,p 0xa528318c)] ?_
  decide +kernel

theorem step156030 : Forces 13 101 11 [2,1,0,0,7,9,6,0,5,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step156031 : Forces 13 101 11 [2,1,10,0,7,9,6,0,5,0,8,4] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step156032 : Forces 13 101 11 [2,1,0,10,7,9,6,0,5,0,8,4] [] Required := by
  refine priced 10001 [(417,p 0x64c524c948389418420a2c518828c2),(416,p 0x32629254941c4a0c2c518828c2),(417,p 0x32629254941c420c24418820c2)] ?_
  decide +kernel

theorem step156033 : Forces 13 101 11 [2,1,0,0,7,9,6,10,5,0,8,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step156034 : Forces 13 101 11 [2,1,0,0,7,9,6,0,5,10,8,4] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step93050 : Forces 13 101 10 [2,1,0,0,7,9,6,0,5,0,8,4] [] Required := by
  refine splitGap ?_ step156030 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156031⟩, step156032⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156033⟩, True.intro⟩, step156034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93051 : Forces 13 101 10 [2,1,0,0,7,0,6,9,5,0,8,4] [] Required := by
  refine priced 9999 [(635,p 0x19314918a40b51c992628f2c518828c2),(317,p 0x19314916a40a51c990628f2c518828c2),(159,p 0xa52878c62891c318818c2),(318,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step93052 : Forces 13 101 10 [2,1,0,0,7,0,6,0,5,9,8,4] [] Required := by
  refine priced 10003 [(556,p 0x5ca41c990628f2c518828c2),(555,p 0x54941c78e628d24418820c2),(556,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step45122 : Forces 13 101 9 [2,1,0,0,7,0,6,0,5,0,8,4] [] Required := by
  refine splitGap ?_ step93047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93048⟩, step93049⟩, True.intro⟩, step93050⟩, True.intro⟩, step93051⟩, True.intro⟩, step93052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19971 : Forces 13 101 8 [2,1,0,0,7,0,6,0,5,0,0,4] [] Required := by
  refine splitGap ?_ step45116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45117⟩, step45118⟩, True.intro⟩, step45119⟩, True.intro⟩, step45120⟩, True.intro⟩, step45121⟩, step45122⟩, True.intro⟩
  decide +kernel

theorem step45123 : Forces 13 101 9 [2,1,0,0,0,7,6,0,5,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step45124 : Forces 13 101 9 [2,1,8,0,0,7,6,0,5,0,0,4] [] Required := by
  refine priced 10000 [(172,p 0x659314932520e29062678e41872083102),(1380,p 0x6592d49264a0e21061e58841842082102),(345,p 0xcaa529221081a2108),(172,p 0x32529421081a2108),(345,p 0xc94a508420314a)] ?_
  decide +kernel

theorem step45125 : Forces 13 101 9 [2,1,0,8,0,7,6,0,5,0,0,4] [] Required := by
  refine priced 9996 [(222,p 0x659314932620e2d062649483c718838c2),(222,p 0x65931492a4a0e25061e394824418820c2),(667,p 0x6593149264a0e21061e314824418820c2),(222,p 0x6592d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step93053 : Forces 13 101 10 [2,1,0,0,8,7,6,0,5,0,0,4] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step93054 : Forces 13 101 10 [2,1,9,0,8,7,6,0,5,0,0,4] [] Required := by
  refine priced 10003 [(488,p 0x32c98a497290712830941478e41872083902),(1219,p 0xcae52924c841c2108),(976,p 0x32a94a4884202108)] ?_
  decide +kernel

theorem step93055 : Forces 13 101 10 [2,1,0,9,8,7,6,0,5,0,0,4] [] Required := by
  refine priced 10000 [(667,p 0x1964c524c928389418420a2c518828c2),(666,p 0xcb262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step93056 : Forces 13 101 10 [2,1,0,0,8,7,6,9,5,0,0,4] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step93057 : Forces 13 101 10 [2,1,0,0,8,7,6,0,5,9,0,4] [] Required := by
  refine priced 6 [(1,p 0x19316a18b495250710830d24418820c2)] ?_
  decide +kernel

theorem step93058 : Forces 13 101 10 [2,1,0,0,8,7,6,0,5,0,9,4] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step45126 : Forces 13 101 9 [2,1,0,0,8,7,6,0,5,0,0,4] [] Required := by
  refine splitGap ?_ step93053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93054⟩, step93055⟩, True.intro⟩, True.intro⟩, True.intro⟩, step93056⟩, True.intro⟩, step93057⟩, step93058⟩, True.intro⟩
  decide +kernel

theorem step45127 : Forces 13 101 9 [2,1,0,0,0,7,6,8,5,0,0,4] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step45128 : Forces 13 101 9 [2,1,0,0,0,7,6,0,5,8,0,4] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step93059 : Forces 13 101 10 [2,1,0,0,0,7,6,0,5,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step93060 : Forces 13 101 10 [2,1,9,0,0,7,6,0,5,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step93061 : Forces 13 101 10 [2,1,0,9,0,7,6,0,5,0,8,4] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step156035 : Forces 13 101 11 [2,1,0,0,9,7,6,0,5,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step156036 : Forces 13 101 11 [2,1,10,0,9,7,6,0,5,0,8,4] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step156037 : Forces 13 101 11 [2,1,0,10,9,7,6,0,5,0,8,4] [] Required := by
  refine priced 10002 [(417,p 0x64c524c9483894184a0a34618830c2),(833,p 0x32629254941c420c24418820c2)] ?_
  decide +kernel

theorem step156038 : Forces 13 101 11 [2,1,0,0,9,7,6,10,5,0,8,4] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step156039 : Forces 13 101 11 [2,1,0,0,9,7,6,0,5,10,8,4] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step93062 : Forces 13 101 10 [2,1,0,0,9,7,6,0,5,0,8,4] [] Required := by
  refine splitGap ?_ step156035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156036⟩, step156037⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156038⟩, True.intro⟩, step156039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93063 : Forces 13 101 10 [2,1,0,0,0,7,6,9,5,0,8,4] [] Required := by
  refine priced 9997 [(175,p 0x19314918a40b51c528c4d134618830c2),(1053,p 0x64c524529044d24418820c2),(526,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step93064 : Forces 13 101 10 [2,1,0,0,0,7,6,0,5,9,8,4] [] Required := by
  refine priced 11 [(1,p 0x54941c420c3cd24418820c2),(1,p 0x4c941c420c3cd24418818c2)] ?_
  decide +kernel

theorem step45129 : Forces 13 101 9 [2,1,0,0,0,7,6,0,5,0,8,4] [] Required := by
  refine splitGap ?_ step93059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93060⟩, step93061⟩, step93062⟩, True.intro⟩, True.intro⟩, step93063⟩, True.intro⟩, step93064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19972 : Forces 13 101 8 [2,1,0,0,0,7,6,0,5,0,0,4] [] Required := by
  refine splitGap ?_ step45123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45124⟩, step45125⟩, step45126⟩, True.intro⟩, True.intro⟩, step45127⟩, True.intro⟩, step45128⟩, step45129⟩, True.intro⟩
  decide +kernel

theorem step19973 : Forces 13 101 8 [2,1,0,0,0,0,6,7,5,0,0,4] [] Required := by
  refine priced 10000 [(180,p 0xcb26292314816a3954cf2c518828c2),(541,p 0x659314918a41344f2c518828c2),(180,p 0x659314918a41344d2c518828c2),(180,p 0x6592d4914a4133cb24418820c2),(90,p 0xc94a5112c91c318818c2),(180,p 0xc94a50f2c91c318818c2)] ?_
  decide +kernel

theorem step19974 : Forces 13 101 8 [2,1,0,0,0,0,6,0,5,7,0,4] [] Required := by
  refine priced 10002 [(143,p 0xc98b50c5a4c98839554f3c718838c2),(286,p 0xc98b50c5a4a9483913cd24418820c2),(714,p 0xc98b50c5a4a92838f3cd24418820c2),(286,p 0xc98b50c5a4a92838f3cd24418818c2),(142,p 0xc98b50c5a4a92838f3cb1c318818c2)] ?_
  decide +kernel

theorem step45130 : Forces 13 101 9 [2,1,0,0,0,0,6,0,5,0,7,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step45131 : Forces 13 101 9 [2,1,8,0,0,0,6,0,5,0,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step45132 : Forces 13 101 9 [2,1,0,8,0,0,6,0,5,0,7,4] [] Required := by
  refine priced 10000 [(435,p 0x3262925ca41c9a239482c518828c2),(435,p 0x32629254941c99e39482c518820c2),(434,p 0x32629254941c89e314824418820c2)] ?_
  decide +kernel

theorem step93065 : Forces 13 101 10 [2,1,0,0,8,0,6,0,5,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step395952 : Forces 13 101 14 [2,1,9,0,8,0,6,0,5,0,7,4] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step395953 : Forces 13 101 14 [2,1,9,13,8,0,6,0,5,0,7,4] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step429078 : Forces 13 101 15 [2,1,9,0,8,13,6,0,5,0,7,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step429079 : Forces 13 101 15 [2,1,9,14,8,13,6,0,5,0,7,4] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e)] ?_
  decide +kernel

theorem step429080 : Forces 13 101 15 [2,1,9,0,8,13,6,14,5,0,7,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step429081 : Forces 13 101 15 [2,1,9,0,8,13,6,0,5,14,7,4] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step395954 : Forces 13 101 14 [2,1,9,0,8,13,6,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step429078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step429079⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429080⟩, True.intro⟩, step429081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395955 : Forces 13 101 14 [2,1,9,0,8,0,6,13,5,0,7,4] [] Required := by
  refine priced 7 [(1,p 0x64c524529044731458a41852082102)] ?_
  decide +kernel

theorem step395956 : Forces 13 101 14 [2,1,9,0,8,0,6,0,5,13,7,4] [] Required := by
  refine priced 10002 [(1667,p 0x2a4a0e3c731458a41842082102),(1666,p 0x8420318c)] ?_
  decide +kernel

theorem step333245 : Forces 13 101 13 [2,1,9,0,8,0,6,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step395952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step395953⟩, True.intro⟩, step395954⟩, True.intro⟩, step395955⟩, True.intro⟩, step395956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237893 : Forces 13 101 12 [2,1,9,0,8,0,6,0,5,0,7,4] [] Required := by
  refine advance 0 3 ?_ step333245
  decide +kernel

theorem step156040 : Forces 13 101 11 [2,1,9,0,8,0,6,0,5,0,7,4] [] Required := by
  refine advance 10 12 ?_ step237893
  decide +kernel

theorem step93066 : Forces 13 101 10 [2,1,9,0,8,0,6,0,5,0,7,4] [] Required := by
  refine advance 1 3 ?_ step156040
  decide +kernel

theorem step93067 : Forces 13 101 10 [2,1,0,9,8,0,6,0,5,0,7,4] [] Required := by
  refine priced 10001 [(769,p 0x1931492e520e4c831439882c518828c2),(385,p 0x1931492a4a0e44731439882c518820c2),(384,p 0xa528318c)] ?_
  decide +kernel

theorem step156041 : Forces 13 101 11 [2,1,0,0,8,9,6,0,5,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step156042 : Forces 13 101 11 [2,1,10,0,8,9,6,0,5,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step333246 : Forces 13 101 13 [2,1,0,10,8,9,6,0,5,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333247 : Forces 13 101 13 [2,1,12,10,8,9,6,0,5,0,7,4] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step333248 : Forces 13 101 13 [2,1,0,10,8,9,6,12,5,0,7,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step333249 : Forces 13 101 13 [2,1,0,10,8,9,6,0,5,12,7,4] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step237894 : Forces 13 101 12 [2,1,0,10,8,9,6,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step333246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333247⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333248⟩, True.intro⟩, step333249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156043 : Forces 13 101 11 [2,1,0,10,8,9,6,0,5,0,7,4] [] Required := by
  refine advance 10 12 ?_ step237894
  decide +kernel

theorem step156044 : Forces 13 101 11 [2,1,0,0,8,9,6,10,5,0,7,4] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step156045 : Forces 13 101 11 [2,1,0,0,8,9,6,0,5,10,7,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step93068 : Forces 13 101 10 [2,1,0,0,8,9,6,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step156041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156042⟩, step156043⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156044⟩, True.intro⟩, step156045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93069 : Forces 13 101 10 [2,1,0,0,8,0,6,9,5,0,7,4] [] Required := by
  refine priced 9999 [(635,p 0x19314918a40b51c992628f2c518828c2),(317,p 0x19314916a40a51c990628f2c518828c2),(159,p 0xa52878c62891c318818c2),(318,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step93070 : Forces 13 101 10 [2,1,0,0,8,0,6,0,5,9,7,4] [] Required := by
  refine priced 10003 [(556,p 0x5ca41c990628f2c518828c2),(555,p 0x54941c78e628d24418820c2),(556,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step45133 : Forces 13 101 9 [2,1,0,0,8,0,6,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step93065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93066⟩, step93067⟩, True.intro⟩, step93068⟩, True.intro⟩, step93069⟩, True.intro⟩, step93070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93071 : Forces 13 101 10 [2,1,0,0,0,8,6,0,5,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step93072 : Forces 13 101 10 [2,1,9,0,0,8,6,0,5,0,7,4] [] Required := by
  refine priced 10002 [(1429,p 0x193149264a0e21061e68841842082102),(1428,p 0x52942108162108),(1429,p 0x8420294a)] ?_
  decide +kernel

theorem step93073 : Forces 13 101 10 [2,1,0,9,0,8,6,0,5,0,7,4] [] Required := by
  refine priced 9997 [(370,p 0x1931492a4a0e25062239482c518828c2),(741,p 0x1931492a4a0e25061e394824418820c2),(370,p 0x193149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step156046 : Forces 13 101 11 [2,1,0,0,9,8,6,0,5,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step156047 : Forces 13 101 11 [2,1,10,0,9,8,6,0,5,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step333250 : Forces 13 101 13 [2,1,0,10,9,8,6,0,5,0,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333251 : Forces 13 101 13 [2,1,12,10,9,8,6,0,5,0,7,4] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step333252 : Forces 13 101 13 [2,1,0,10,9,8,6,12,5,0,7,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step333253 : Forces 13 101 13 [2,1,0,10,9,8,6,0,5,12,7,4] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step237895 : Forces 13 101 12 [2,1,0,10,9,8,6,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step333250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333251⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333252⟩, True.intro⟩, step333253⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step156048 : Forces 13 101 11 [2,1,0,10,9,8,6,0,5,0,7,4] [] Required := by
  refine advance 10 12 ?_ step237895
  decide +kernel

theorem step156049 : Forces 13 101 11 [2,1,0,0,9,8,6,10,5,0,7,4] [] Required := by
  refine priced 9996 [(312,p 0x326292314816a38f34618828c2),(625,p 0x326292314814a38f2c518828c2),(313,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step156050 : Forces 13 101 11 [2,1,0,0,9,8,6,0,5,10,7,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step93074 : Forces 13 101 10 [2,1,0,0,9,8,6,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step156046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step156047⟩, step156048⟩, True.intro⟩, True.intro⟩, True.intro⟩, step156049⟩, True.intro⟩, step156050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93075 : Forces 13 101 10 [2,1,0,0,0,8,6,9,5,0,7,4] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step93076 : Forces 13 101 10 [2,1,0,0,0,8,6,0,5,9,7,4] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step45134 : Forces 13 101 9 [2,1,0,0,0,8,6,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step93071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93072⟩, step93073⟩, step93074⟩, True.intro⟩, True.intro⟩, step93075⟩, True.intro⟩, step93076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45135 : Forces 13 101 9 [2,1,0,0,0,0,6,8,5,0,7,4] [] Required := by
  refine priced 9999 [(278,p 0x326292314816a3934cf2c518828c2),(139,p 0x326292314816a39344f2c518828c2),(416,p 0x3262922d4814a39344f2c518828c2),(278,p 0xc96a4933cb24418820c2),(278,p 0x14a50f2c91c318818c2)] ?_
  decide +kernel

theorem step45136 : Forces 13 101 9 [2,1,0,0,0,0,6,0,5,8,7,4] [] Required := by
  refine priced 9 [(1,p 0xa9283913cd24418820c2),(1,p 0x990838f34b1c318818c2),(1,p 0x162108)] ?_
  decide +kernel

theorem step19975 : Forces 13 101 8 [2,1,0,0,0,0,6,0,5,0,7,4] [] Required := by
  refine splitGap ?_ step45130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45131⟩, step45132⟩, step45133⟩, step45134⟩, True.intro⟩, step45135⟩, True.intro⟩, step45136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9025 : Forces 13 101 7 [2,1,0,0,0,0,6,0,5,0,0,4] [] Required := by
  refine splitGap ?_ step19968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19969⟩, step19970⟩, step19971⟩, step19972⟩, True.intro⟩, step19973⟩, True.intro⟩, step19974⟩, step19975⟩, True.intro⟩
  decide +kernel

theorem step9026 : Forces 13 101 7 [2,1,0,0,0,0,0,6,5,0,0,4] [] Required := by
  refine priced 10001 [(119,p 0x1964c52462906554d334618830c2),(60,p 0x1964c52462905534cf34618830c2),(758,p 0x1964c524629055344d2c518828c2),(90,p 0xcae52924d134b24418820c2),(163,p 0x62d63cd2c91c318818c2),(730,p 0xb5ac318c)] ?_
  decide +kernel

theorem step9027 : Forces 13 101 7 [2,1,0,0,0,0,0,0,5,6,0,4] [] Required := by
  refine priced 10003 [(33,p 0x19316a18b49955344f34618830c2),(228,p 0x19316a18b49755344f2c518828c2),(195,p 0x19316a18b4955513cd2c518828c2),(98,p 0x19316a18b4954d13cd2c518820c2),(749,p 0x19316a18b4954d13cd24418818c2),(98,p 0x19316a18b49544f3cd24418818c2),(260,p 0x19316a16b4933cf34b1c318818c2),(33,p 0x79a294a)] ?_
  decide +kernel

theorem step19976 : Forces 13 101 8 [2,1,0,0,0,0,0,0,5,0,6,4] [7] Required := by
  refine priced 18 [(1,p 0xc98a4994d344f2c518828c2),(1,p 0xc98a4934d13cd24418820c2),(1,p 0x18a51344f34b1c318818c2)] ?_
  decide +kernel

theorem step19977 : Forces 13 101 8 [2,1,7,0,0,0,0,0,5,0,6,4] [] Required := by
  refine collision 0 3 10 12 10 ?_
  decide +kernel

theorem step45137 : Forces 13 101 9 [2,1,0,7,0,0,0,0,5,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca69a239482c518828c2),(1,p 0x64c5249a689e314824418820c2),(1,p 0xc5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step45138 : Forces 13 101 9 [2,1,8,7,0,0,0,0,5,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x3262926534d11ca40a51852882942),(1,p 0x64c5249a689e3148),(1,p 0xc5289a279a2948)] ?_
  decide +kernel

theorem step45139 : Forces 13 101 9 [2,1,0,7,8,0,0,0,5,0,6,4] [] Required := by
  refine priced 9999 [(370,p 0x3262926554c831439882c518828c2),(741,p 0x3262925d34c731439882c518828c2),(370,p 0x294a1e318c)] ?_
  decide +kernel

theorem step93077 : Forces 13 101 10 [2,1,0,7,0,8,0,0,5,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step93078 : Forces 13 101 10 [2,1,9,7,0,8,0,0,5,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237896 : Forces 13 101 12 [2,1,0,7,9,8,0,0,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step237897 : Forces 13 101 12 [2,1,11,7,9,8,0,0,5,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step333254 : Forces 13 101 13 [2,1,0,7,9,8,11,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333255 : Forces 13 101 13 [2,1,12,7,9,8,11,0,5,0,6,4] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step333256 : Forces 13 101 13 [2,1,0,7,9,8,11,12,5,0,6,4] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step333257 : Forces 13 101 13 [2,1,0,7,9,8,11,0,5,12,6,4] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step237898 : Forces 13 101 12 [2,1,0,7,9,8,11,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step333254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333255⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333256⟩, True.intro⟩, step333257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237899 : Forces 13 101 12 [2,1,0,7,9,8,0,11,5,0,6,4] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step237900 : Forces 13 101 12 [2,1,0,7,9,8,0,0,5,11,6,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step156051 : Forces 13 101 11 [2,1,0,7,9,8,0,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step237896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237897⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237898⟩, step237899⟩, True.intro⟩, step237900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93079 : Forces 13 101 10 [2,1,0,7,9,8,0,0,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step156051
  decide +kernel

theorem step237901 : Forces 13 101 12 [2,1,0,7,0,8,9,0,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step237902 : Forces 13 101 12 [2,1,11,7,0,8,9,0,5,0,6,4] [] Required := by
  refine priced 8 [(1,p 0x193149264a0e21061e3148),(1,p 0x16a51321071a2948)] ?_
  decide +kernel

theorem step333258 : Forces 13 101 13 [2,1,0,7,11,8,9,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333259 : Forces 13 101 13 [2,1,12,7,11,8,9,0,5,0,6,4] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step333260 : Forces 13 101 13 [2,1,0,7,11,8,9,12,5,0,6,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step333261 : Forces 13 101 13 [2,1,0,7,11,8,9,0,5,12,6,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step237903 : Forces 13 101 12 [2,1,0,7,11,8,9,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step333258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333259⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333260⟩, True.intro⟩, step333261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333262 : Forces 13 101 13 [2,1,0,7,0,8,9,11,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step333263 : Forces 13 101 13 [2,1,12,7,0,8,9,11,5,0,6,4] [] Required := by
  refine collision 1 4 6 8 20 ?_
  decide +kernel

theorem step333264 : Forces 13 101 13 [2,1,0,7,12,8,9,11,5,0,6,4] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step333265 : Forces 13 101 13 [2,1,0,7,0,8,9,11,5,12,6,4] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step237904 : Forces 13 101 12 [2,1,0,7,0,8,9,11,5,0,6,4] [] Required := by
  refine splitGap ?_ step333262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333263⟩, True.intro⟩, step333264⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237905 : Forces 13 101 12 [2,1,0,7,0,8,9,0,5,11,6,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step156052 : Forces 13 101 11 [2,1,0,7,0,8,9,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step237901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237902⟩, True.intro⟩, step237903⟩, True.intro⟩, True.intro⟩, step237904⟩, True.intro⟩, step237905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93080 : Forces 13 101 10 [2,1,0,7,0,8,9,0,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step156052
  decide +kernel

theorem step237906 : Forces 13 101 12 [2,1,0,7,0,8,0,9,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step237907 : Forces 13 101 12 [2,1,11,7,0,8,0,9,5,0,6,4] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step237908 : Forces 13 101 12 [2,1,0,7,11,8,0,9,5,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step333266 : Forces 13 101 13 [2,1,0,7,0,8,11,9,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step333267 : Forces 13 101 13 [2,1,12,7,0,8,11,9,5,0,6,4] [] Required := by
  refine collision 1 4 6 8 20 ?_
  decide +kernel

theorem step333268 : Forces 13 101 13 [2,1,0,7,12,8,11,9,5,0,6,4] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step333269 : Forces 13 101 13 [2,1,0,7,0,8,11,9,5,12,6,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step237909 : Forces 13 101 12 [2,1,0,7,0,8,11,9,5,0,6,4] [] Required := by
  refine splitGap ?_ step333266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333267⟩, True.intro⟩, step333268⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237910 : Forces 13 101 12 [2,1,0,7,0,8,0,9,5,11,6,4] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step156053 : Forces 13 101 11 [2,1,0,7,0,8,0,9,5,0,6,4] [] Required := by
  refine splitGap ?_ step237906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237907⟩, True.intro⟩, step237908⟩, True.intro⟩, step237909⟩, True.intro⟩, True.intro⟩, step237910⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93081 : Forces 13 101 10 [2,1,0,7,0,8,0,9,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step156053
  decide +kernel

theorem step93082 : Forces 13 101 10 [2,1,0,7,0,8,0,0,5,9,6,4] [] Required := by
  refine priced 10002 [(1667,p 0x55320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step45140 : Forces 13 101 9 [2,1,0,7,0,8,0,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step93077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93078⟩, True.intro⟩, step93079⟩, True.intro⟩, step93080⟩, step93081⟩, True.intro⟩, step93082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93083 : Forces 13 101 10 [2,1,0,7,0,0,8,0,5,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step93084 : Forces 13 101 10 [2,1,9,7,0,0,8,0,5,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step93085 : Forces 13 101 10 [2,1,0,7,9,0,8,0,5,0,6,4] [] Required := by
  refine priced 9 [(1,p 0x1931492e520e4c731439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step237911 : Forces 13 101 12 [2,1,0,7,0,9,8,0,5,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step237912 : Forces 13 101 12 [2,1,11,7,0,9,8,0,5,0,6,4] [] Required := by
  refine priced 8 [(1,p 0x193149264a0e21061e3148),(1,p 0x16a51321071a2948)] ?_
  decide +kernel

theorem step333270 : Forces 13 101 13 [2,1,0,7,11,9,8,0,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step333271 : Forces 13 101 13 [2,1,12,7,11,9,8,0,5,0,6,4] [] Required := by
  refine collision 1 4 4 6 20 ?_
  decide +kernel

theorem step333272 : Forces 13 101 13 [2,1,0,7,11,9,8,12,5,0,6,4] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step333273 : Forces 13 101 13 [2,1,0,7,11,9,8,0,5,12,6,4] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step237913 : Forces 13 101 12 [2,1,0,7,11,9,8,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step333270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333271⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333272⟩, True.intro⟩, step333273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step333274 : Forces 13 101 13 [2,1,0,7,0,9,8,11,5,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step333275 : Forces 13 101 13 [2,1,12,7,0,9,8,11,5,0,6,4] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step333276 : Forces 13 101 13 [2,1,0,7,12,9,8,11,5,0,6,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step333277 : Forces 13 101 13 [2,1,0,7,0,9,8,11,5,12,6,4] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step237914 : Forces 13 101 12 [2,1,0,7,0,9,8,11,5,0,6,4] [] Required := by
  refine splitGap ?_ step333274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step333275⟩, True.intro⟩, step333276⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step333277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237915 : Forces 13 101 12 [2,1,0,7,0,9,8,0,5,11,6,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step156054 : Forces 13 101 11 [2,1,0,7,0,9,8,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step237911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237912⟩, True.intro⟩, step237913⟩, True.intro⟩, True.intro⟩, step237914⟩, True.intro⟩, step237915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93086 : Forces 13 101 10 [2,1,0,7,0,9,8,0,5,0,6,4] [] Required := by
  refine advance 10 12 ?_ step156054
  decide +kernel

theorem step93087 : Forces 13 101 10 [2,1,0,7,0,0,8,9,5,0,6,4] [] Required := by
  refine priced 10002 [(794,p 0x19314916a40a51c9a239482c518828c2),(317,p 0xc98a48a52099e314824418820c2),(159,p 0x64a52489a294824418820c2)] ?_
  decide +kernel

theorem step93088 : Forces 13 101 10 [2,1,0,7,0,0,8,0,5,9,6,4] [] Required := by
  refine priced 9999 [(345,p 0x5ca41c99e39482c518828c2),(345,p 0x5ca41c89e39482c518820c2),(689,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step45141 : Forces 13 101 9 [2,1,0,7,0,0,8,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step93083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93084⟩, True.intro⟩, step93085⟩, step93086⟩, True.intro⟩, step93087⟩, True.intro⟩, step93088⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45142 : Forces 13 101 9 [2,1,0,7,0,0,0,8,5,0,6,4] [] Required := by
  refine priced 9998 [(725,p 0x32629231482a9a239482c518828c2),(289,p 0x3262922d482699e31482c518828c2),(145,p 0x1729492689a294824418820c2)] ?_
  decide +kernel

theorem step45143 : Forces 13 101 9 [2,1,0,7,0,0,0,0,5,8,6,4] [] Required := by
  refine priced 9999 [(690,p 0xcaa99e39482c518828c2),(344,p 0xaa689e394824418820c2),(345,p 0x9a279e314824418818c2)] ?_
  decide +kernel

theorem step19978 : Forces 13 101 8 [2,1,0,7,0,0,0,0,5,0,6,4] [] Required := by
  refine splitGap ?_ step45137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45138⟩, True.intro⟩, step45139⟩, step45140⟩, step45141⟩, step45142⟩, True.intro⟩, step45143⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
