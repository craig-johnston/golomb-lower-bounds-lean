import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10437 : Forces 13 101 8 [1,2,0,0,6,0,0,0,4,0,0,5] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca6990628f2c518828c2),(1,p 0x1964c5249a688e628d24418820c2),(1,p 0x64c5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step10438 : Forces 13 101 8 [1,2,7,0,6,0,0,0,4,0,0,5] [] Required := by
  refine priced 10002 [(617,p 0xcb262925534c831468a41852082902),(247,p 0xcb262925533c731468a41852082902),(371,p 0xcb262925533c731458a41842082102),(370,p 0x65529492679e318a),(617,p 0x64a52899e318c),(618,p 0x2d6b1e318c)] ?_
  decide +kernel

theorem step10439 : Forces 13 101 8 [1,2,0,7,6,0,0,0,4,0,0,5] [] Required := by
  refine priced 10002 [(24,p 0xcb262926554c931441883c718838c2),(901,p 0xcb262926534c831439882c518828c2),(170,p 0xcb262925513c731439882c518828c2),(231,p 0x1954a52479a318a)] ?_
  decide +kernel

theorem step10440 : Forces 13 101 8 [1,2,0,0,6,7,0,0,4,0,0,5] [] Required := by
  refine priced 99 [(3,p 0xcb2629265728e612728f34618830c2),(4,p 0xcb2629265524e612728f34618830c2),(4,p 0xcb25a924cf1ce60e728b1c318818c2),(1,p 0x195ca52489e39cc1c318818c2),(2,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step22270 : Forces 13 101 9 [1,2,0,0,6,0,7,0,4,0,0,5] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step22271 : Forces 13 101 9 [1,2,8,0,6,0,7,0,4,0,0,5] [] Required := by
  refine priced 9 [(1,p 0x65931492a520e4c831468a41852082902),(1,p 0x64a528318c)] ?_
  decide +kernel

theorem step22272 : Forces 13 101 9 [1,2,0,8,6,0,7,0,4,0,0,5] [] Required := by
  refine priced 9997 [(145,p 0x6593149325a0e54931441883c718838c2),(652,p 0x6593149324a0e4c831439882c518828c2),(217,p 0x65931492a4a0e44731439882c518828c2)] ?_
  decide +kernel

theorem step22273 : Forces 13 101 9 [1,2,0,0,6,8,7,0,4,0,0,5] [] Required := by
  refine priced 5002 [(294,p 0x6593149325a0e290612828f3c618830c2),(33,p 0x65931492e520e250612828f34618830c2),(196,p 0x6592d4912840b1c318818c2),(65,p 0x65729491284091c318818c2)] ?_
  decide +kernel

theorem step22274 : Forces 13 101 9 [1,2,0,0,6,0,7,8,4,0,0,5] [] Required := by
  refine priced 10 [(1,p 0x659314916a40a51c992628f2c518828c2),(1,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step22275 : Forces 13 101 9 [1,2,0,0,6,0,7,0,4,8,0,5] [] Required := by
  refine priced 10001 [(833,p 0x64c5a862d25ca41c890628f2c518828c2),(834,p 0x64c5a85ad24c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step50207 : Forces 13 101 10 [1,2,0,0,6,0,7,0,4,0,8,5] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step100855 : Forces 13 101 11 [1,2,9,0,6,0,7,0,4,0,8,5] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step100856 : Forces 13 101 11 [1,2,9,10,6,0,7,0,4,0,8,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step404013 : Forces 13 101 15 [1,2,9,0,6,10,7,0,4,0,8,5] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step404014 : Forces 13 101 15 [1,2,9,14,6,10,7,0,4,0,8,5] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step404015 : Forces 13 101 15 [1,2,9,0,6,10,7,14,4,0,8,5] [] Required := by
  refine priced 11 [(1,p 0x19314918a40a51c78c41852082902)] ?_
  decide +kernel

theorem step432228 : Forces 13 101 16 [1,2,9,0,6,10,7,0,4,14,8,5] [15] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step432229 : Forces 13 101 16 [1,2,9,15,6,10,7,0,4,14,8,5] [] Required := by
  refine collision 0 4 9 12 27 ?_
  decide +kernel

theorem step432230 : Forces 13 101 16 [1,2,9,0,6,10,7,15,4,14,8,5] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step404016 : Forces 13 101 15 [1,2,9,0,6,10,7,0,4,14,8,5] [] Required := by
  refine splitGap ?_ step432228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432229⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432230⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349146 : Forces 13 101 14 [1,2,9,0,6,10,7,0,4,0,8,5] [] Required := by
  refine splitGap ?_ step404013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step404014⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404015⟩, True.intro⟩, step404016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253271 : Forces 13 101 13 [1,2,9,0,6,10,7,0,4,0,8,5] [] Required := by
  refine advance 10 12 ?_ step349146
  decide +kernel

theorem step165918 : Forces 13 101 12 [1,2,9,0,6,10,7,0,4,0,8,5] [] Required := by
  refine advance 0 3 ?_ step253271
  decide +kernel

theorem step100857 : Forces 13 101 11 [1,2,9,0,6,10,7,0,4,0,8,5] [] Required := by
  refine advance 1 3 ?_ step165918
  decide +kernel

theorem step100858 : Forces 13 101 11 [1,2,9,0,6,0,7,10,4,0,8,5] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c5205a8e4c931478a41852082902),(527,p 0xc98a48a520528e4c931468a41852082902)] ?_
  decide +kernel

theorem step100859 : Forces 13 101 11 [1,2,9,0,6,0,7,0,4,10,8,5] [] Required := by
  refine priced 10001 [(1667,p 0x264a0e3c731458841842082102),(833,p 0x264a0e3c73142908)] ?_
  decide +kernel

theorem step50208 : Forces 13 101 10 [1,2,9,0,6,0,7,0,4,0,8,5] [] Required := by
  refine splitGap ?_ step100855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100856⟩, True.intro⟩, step100857⟩, True.intro⟩, step100858⟩, True.intro⟩, step100859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50209 : Forces 13 101 10 [1,2,0,9,6,0,7,0,4,0,8,5] [] Required := by
  refine priced 9999 [(833,p 0x1931492e520e4c831439882c518828c2),(278,p 0x1931492a4a0e44731439882c518828c2),(556,p 0xa528318c)] ?_
  decide +kernel

theorem step100860 : Forces 13 101 11 [1,2,0,0,6,9,7,0,4,0,8,5] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step100861 : Forces 13 101 11 [1,2,10,0,6,9,7,0,4,0,8,5] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step100862 : Forces 13 101 11 [1,2,0,10,6,9,7,0,4,0,8,5] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step100863 : Forces 13 101 11 [1,2,0,0,6,9,7,10,4,0,8,5] [] Required := by
  refine priced 10004 [(333,p 0xc98a48c520628e314614a29134618830c2),(334,p 0x64c52462902d4714a31134618830c2),(666,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step100864 : Forces 13 101 11 [1,2,0,0,6,9,7,0,4,10,8,5] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step50210 : Forces 13 101 10 [1,2,0,0,6,9,7,0,4,0,8,5] [] Required := by
  refine splitGap ?_ step100860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100861⟩, step100862⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100863⟩, True.intro⟩, step100864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50211 : Forces 13 101 10 [1,2,0,0,6,0,7,9,4,0,8,5] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step50212 : Forces 13 101 10 [1,2,0,0,6,0,7,0,4,9,8,5] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step22276 : Forces 13 101 9 [1,2,0,0,6,0,7,0,4,0,8,5] [] Required := by
  refine splitGap ?_ step50207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50208⟩, step50209⟩, True.intro⟩, step50210⟩, True.intro⟩, step50211⟩, True.intro⟩, step50212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10441 : Forces 13 101 8 [1,2,0,0,6,0,7,0,4,0,0,5] [] Required := by
  refine splitGap ?_ step22270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22271⟩, step22272⟩, True.intro⟩, step22273⟩, True.intro⟩, step22274⟩, True.intro⟩, step22275⟩, step22276⟩, True.intro⟩
  decide +kernel

theorem step10442 : Forces 13 101 8 [1,2,0,0,6,0,0,7,4,0,0,5] [] Required := by
  refine priced 10003 [(526,p 0xcb2629231482a992628f2c518828c2),(527,p 0xcb26292314826990628d2c518828c2)] ?_
  decide +kernel

theorem step10443 : Forces 13 101 8 [1,2,0,0,6,0,0,0,4,7,0,5] [] Required := by
  refine priced 10002 [(57,p 0xc98b50c5a4caa990628f34618830c2),(633,p 0xc98b50c5a4caa990628f2c518828c2),(172,p 0xc98b50c5a4aa678e628d2c518828c2),(172,p 0xc98b50b5a49a278e628b1c318818c2),(518,p 0xc98b50b5a499e78e628b1c318818c2)] ?_
  decide +kernel

theorem step22277 : Forces 13 101 9 [1,2,0,0,6,0,0,0,4,0,7,5] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step22278 : Forces 13 101 9 [1,2,8,0,6,0,0,0,4,0,7,5] [] Required := by
  refine priced 80 [(2,p 0x3262926554c931478c41862083102),(1,p 0x3262925d54c831468a41852082902),(5,p 0x32629255344731468a41852082902),(16,p 0xa52889e318c)] ?_
  decide +kernel

theorem step22279 : Forces 13 101 9 [1,2,0,8,6,0,0,0,4,0,7,5] [] Required := by
  refine priced 10000 [(741,p 0x3262926534c831439882c518828c2),(370,p 0x3262925d344731439882c518828c2),(370,p 0xa52879a318a)] ?_
  decide +kernel

theorem step50213 : Forces 13 101 10 [1,2,0,0,6,8,0,0,4,0,7,5] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step50214 : Forces 13 101 10 [1,2,9,0,6,8,0,0,4,0,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step50215 : Forces 13 101 10 [1,2,0,9,6,8,0,0,4,0,7,5] [] Required := by
  refine priced 9997 [(238,p 0x19314932a94730939441c834618830c2),(476,p 0x19314932a92730939439c834618830c2),(476,p 0xc96a4933c739839ca1c318818c2),(239,p 0xa52839ce)] ?_
  decide +kernel

theorem step100865 : Forces 13 101 11 [1,2,0,0,6,8,9,0,4,0,7,5] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step100866 : Forces 13 101 11 [1,2,10,0,6,8,9,0,4,0,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step100867 : Forces 13 101 11 [1,2,0,10,6,8,9,0,4,0,7,5] [] Required := by
  refine priced 21 [(1,p 0x64c524c9483894184a0a34618830c2),(1,p 0x64c524b928389418420a2c518828c2)] ?_
  decide +kernel

theorem step100868 : Forces 13 101 11 [1,2,0,0,6,8,9,10,4,0,7,5] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step100869 : Forces 13 101 11 [1,2,0,0,6,8,9,0,4,10,7,5] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step50216 : Forces 13 101 10 [1,2,0,0,6,8,9,0,4,0,7,5] [] Required := by
  refine splitGap ?_ step100865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100866⟩, step100867⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100868⟩, True.intro⟩, step100869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50217 : Forces 13 101 10 [1,2,0,0,6,8,0,9,4,0,7,5] [] Required := by
  refine priced 10001 [(241,p 0x19314918a41724e612729134618830c2),(723,p 0x19314918a41524e610728d2c518828c2),(120,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step50218 : Forces 13 101 10 [1,2,0,0,6,8,0,0,4,9,7,5] [] Required := by
  refine priced 9997 [(370,p 0x65524e610728f34618830c2),(1111,p 0x5511ce60e728d1c318818c2),(371,p 0x4cf1ce60e728d1c318818c2),(370,p 0x2678e730b1c318818c2)] ?_
  decide +kernel

theorem step22280 : Forces 13 101 9 [1,2,0,0,6,8,0,0,4,0,7,5] [] Required := by
  refine splitGap ?_ step50213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50214⟩, step50215⟩, True.intro⟩, True.intro⟩, step50216⟩, step50217⟩, True.intro⟩, step50218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50219 : Forces 13 101 10 [1,2,0,0,6,0,8,0,4,0,7,5] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step50220 : Forces 13 101 10 [1,2,9,0,6,0,8,0,4,0,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step50221 : Forces 13 101 10 [1,2,0,9,6,0,8,0,4,0,7,5] [] Required := by
  refine priced 9999 [(833,p 0x1931492e520e4c831439882c518828c2),(278,p 0x1931492a4a0e44731439882c518828c2),(556,p 0xa528318c)] ?_
  decide +kernel

theorem step100870 : Forces 13 101 11 [1,2,0,0,6,9,8,0,4,0,7,5] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step100871 : Forces 13 101 11 [1,2,10,0,6,9,8,0,4,0,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step100872 : Forces 13 101 11 [1,2,0,10,6,9,8,0,4,0,7,5] [] Required := by
  refine priced 21 [(1,p 0x64c524c9483894184a0a34618830c2),(1,p 0x64c524b928389418420a2c518828c2)] ?_
  decide +kernel

theorem step100873 : Forces 13 101 11 [1,2,0,0,6,9,8,10,4,0,7,5] [] Required := by
  refine priced 10004 [(333,p 0xc98a48c520628e314614a29134618830c2),(334,p 0x64c52462902d4714a31134618830c2),(666,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step100874 : Forces 13 101 11 [1,2,0,0,6,9,8,0,4,10,7,5] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step50222 : Forces 13 101 10 [1,2,0,0,6,9,8,0,4,0,7,5] [] Required := by
  refine splitGap ?_ step100870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100871⟩, step100872⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100873⟩, True.intro⟩, step100874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50223 : Forces 13 101 10 [1,2,0,0,6,0,8,9,4,0,7,5] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step50224 : Forces 13 101 10 [1,2,0,0,6,0,8,0,4,9,7,5] [] Required := by
  refine priced 10002 [(111,p 0x64b41c990628f2c518828c2),(556,p 0x5ca41c88e628f2c518828c2),(222,p 0x54a41c88e628f24418820c2),(889,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step22281 : Forces 13 101 9 [1,2,0,0,6,0,8,0,4,0,7,5] [] Required := by
  refine splitGap ?_ step50219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50220⟩, step50221⟩, True.intro⟩, step50222⟩, True.intro⟩, step50223⟩, True.intro⟩, step50224⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22282 : Forces 13 101 9 [1,2,0,0,6,0,0,8,4,0,7,5] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step22283 : Forces 13 101 9 [1,2,0,0,6,0,0,0,4,8,7,5] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step10444 : Forces 13 101 8 [1,2,0,0,6,0,0,0,4,0,7,5] [] Required := by
  refine splitGap ?_ step22277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22278⟩, step22279⟩, True.intro⟩, step22280⟩, step22281⟩, step22282⟩, True.intro⟩, step22283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4179 : Forces 13 101 7 [1,2,0,0,6,0,0,0,4,0,0,5] [] Required := by
  refine splitGap ?_ step10437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10438⟩, step10439⟩, True.intro⟩, step10440⟩, step10441⟩, step10442⟩, True.intro⟩, step10443⟩, step10444⟩, True.intro⟩
  decide +kernel

theorem step10445 : Forces 13 101 8 [1,2,0,0,0,6,0,0,4,0,0,5] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca649cc44f2c518828c2),(1,p 0x1964c5249a641cc3cd24418820c2),(1,p 0x64c5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step10446 : Forces 13 101 8 [1,2,7,0,0,6,0,0,4,0,0,5] [] Required := by
  refine priced 9 [(1,p 0xcb2629255324e61e68c41842082102),(1,p 0xcaa52924cf1ce61a2108)] ?_
  decide +kernel

theorem step10447 : Forces 13 101 8 [1,2,0,7,0,6,0,0,4,0,0,5] [] Required := by
  refine priced 10002 [(256,p 0xcb2629265528e626414834618830c2),(129,p 0xcb2629265524e622394834618830c2),(512,p 0xcb2629255320e61e314824418820c2),(385,p 0xcb262924d320e61e314824418820c2)] ?_
  decide +kernel

theorem step10448 : Forces 13 101 8 [1,2,0,0,7,6,0,0,4,0,0,5] [] Required := by
  refine priced 99 [(3,p 0xcb2629265728e612728f34618830c2),(4,p 0xcb2629265524e612728f34618830c2),(4,p 0xcb25a924cf1ce60e728b1c318818c2),(1,p 0x195ca52489e39cc1c318818c2),(2,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step22284 : Forces 13 101 9 [1,2,0,0,0,6,7,0,4,0,0,5] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step22285 : Forces 13 101 9 [1,2,8,0,0,6,7,0,4,0,0,5] [] Required := by
  refine priced 10000 [(345,p 0x6593149325a0e29062678c41862083102),(689,p 0x6593149264a0e21061e68841842082102),(345,p 0xcaa529225081a2108),(1035,p 0x3252942108162108)] ?_
  decide +kernel

theorem step22286 : Forces 13 101 9 [1,2,0,8,0,6,7,0,4,0,0,5] [] Required := by
  refine priced 40 [(1,p 0x659314932620e31062a49483c718838c2),(4,p 0x6593149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step22287 : Forces 13 101 9 [1,2,0,0,8,6,7,0,4,0,0,5] [] Required := by
  refine priced 5002 [(294,p 0x6593149325a0e290612828f3c618830c2),(33,p 0x65931492e520e250612828f34618830c2),(196,p 0x6592d4912840b1c318818c2),(65,p 0x65729491284091c318818c2)] ?_
  decide +kernel

theorem step22288 : Forces 13 101 9 [1,2,0,0,0,6,7,8,4,0,0,5] [] Required := by
  refine priced 10000 [(435,p 0x32c98a48c520528e4cf34618828c2),(217,p 0x1964c52452903cd2c518820c2),(218,p 0x1964c52452903cd24418820c2),(434,p 0xcb262923cb24418818c2),(1305,p 0x5ad6)] ?_
  decide +kernel

theorem step22289 : Forces 13 101 9 [1,2,0,0,0,6,7,0,4,8,0,5] [] Required := by
  refine priced 10004 [(167,p 0x64c5a862d264c41c5a0c5513c718838c2),(1000,p 0x64c5a862d254941c420c3cd24418820c2),(166,p 0x64c5a862d24c941c420c3cd24418820c2),(167,p 0x64c5a842103c91c318818c2),(500,p 0xb5ac294a)] ?_
  decide +kernel

theorem step22290 : Forces 13 101 9 [1,2,0,0,0,6,7,0,4,0,8,5] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step10449 : Forces 13 101 8 [1,2,0,0,0,6,7,0,4,0,0,5] [] Required := by
  refine splitGap ?_ step22284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22285⟩, step22286⟩, step22287⟩, True.intro⟩, True.intro⟩, step22288⟩, True.intro⟩, step22289⟩, step22290⟩, True.intro⟩
  decide +kernel

theorem step10450 : Forces 13 101 8 [1,2,0,0,0,6,0,7,4,0,0,5] [] Required := by
  refine priced 10003 [(385,p 0xcb2629231482e51cc4cf34618830c2),(288,p 0xcb2629231482a51cc44d34618830c2),(96,p 0xcb2629231482a51cc44d24418820c2),(193,p 0xcb25a9229482649cc34b24418820c2),(192,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step10451 : Forces 13 101 8 [1,2,0,0,0,6,0,0,4,7,0,5] [] Required := by
  refine priced 9999 [(238,p 0xc98b50c5a4caa51cc4cf34618830c2),(79,p 0xc98b50c5a4caa51cc4cf34418820c2),(900,p 0xc98b50c5a4aa241cc3cd24418820c2),(212,p 0xc98b50c5a4aa241cc3cd1c318818c2),(158,p 0xc98b50b5a499e39cc3491c318818c2)] ?_
  decide +kernel

theorem step22291 : Forces 13 101 9 [1,2,0,0,0,6,0,0,4,0,7,5] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step22292 : Forces 13 101 9 [1,2,8,0,0,6,0,0,4,0,7,5] [] Required := by
  refine priced 10000 [(741,p 0x32629255324e61e68a41852082902),(370,p 0x32629255324e61e68841842082102),(1111,p 0x2a52924cf1ce61a2108)] ?_
  decide +kernel

theorem step22293 : Forces 13 101 9 [1,2,0,8,0,6,0,0,4,0,7,5] [] Required := by
  refine priced 10002 [(417,p 0x32629265524e622394834618830c2),(416,p 0x32629255324e61e394824418820c2),(417,p 0x32629255320e61e314824418820c2)] ?_
  decide +kernel

theorem step50225 : Forces 13 101 10 [1,2,0,0,8,6,0,0,4,0,7,5] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step50226 : Forces 13 101 10 [1,2,9,0,8,6,0,0,4,0,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step50227 : Forces 13 101 10 [1,2,0,9,8,6,0,0,4,0,7,5] [] Required := by
  refine priced 9997 [(238,p 0x19314932a94730939441c834618830c2),(476,p 0x19314932a92730939439c834618830c2),(476,p 0xc96a4933c739839ca1c318818c2),(239,p 0xa52839ce)] ?_
  decide +kernel

theorem step100875 : Forces 13 101 11 [1,2,0,0,8,6,9,0,4,0,7,5] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step100876 : Forces 13 101 11 [1,2,10,0,8,6,9,0,4,0,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step100877 : Forces 13 101 11 [1,2,0,10,8,6,9,0,4,0,7,5] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step100878 : Forces 13 101 11 [1,2,0,0,8,6,9,10,4,0,7,5] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step100879 : Forces 13 101 11 [1,2,0,0,8,6,9,0,4,10,7,5] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step50228 : Forces 13 101 10 [1,2,0,0,8,6,9,0,4,0,7,5] [] Required := by
  refine splitGap ?_ step100875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100876⟩, step100877⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100878⟩, True.intro⟩, step100879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50229 : Forces 13 101 10 [1,2,0,0,8,6,0,9,4,0,7,5] [] Required := by
  refine priced 10004 [(725,p 0x19314918a41528e612728f34618830c2),(145,p 0x192d4914a41120e60e728b1c318818c2),(289,p 0x64a52478e73091c318818c2)] ?_
  decide +kernel

theorem step50230 : Forces 13 101 10 [1,2,0,0,8,6,0,0,4,9,7,5] [] Required := by
  refine priced 9997 [(370,p 0x65524e610728f34618830c2),(1111,p 0x5511ce60e728d1c318818c2),(371,p 0x4cf1ce60e728d1c318818c2),(370,p 0x2678e730b1c318818c2)] ?_
  decide +kernel

theorem step22294 : Forces 13 101 9 [1,2,0,0,8,6,0,0,4,0,7,5] [] Required := by
  refine splitGap ?_ step50225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50226⟩, step50227⟩, True.intro⟩, True.intro⟩, step50228⟩, step50229⟩, True.intro⟩, step50230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50231 : Forces 13 101 10 [1,2,0,0,0,6,8,0,4,0,7,5] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step50232 : Forces 13 101 10 [1,2,9,0,0,6,8,0,4,0,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step50233 : Forces 13 101 10 [1,2,0,9,0,6,8,0,4,0,7,5] [] Required := by
  refine priced 10003 [(476,p 0x1931492a4a0e25061e39482c518828c2),(953,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step100880 : Forces 13 101 11 [1,2,0,0,9,6,8,0,4,0,7,5] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step100881 : Forces 13 101 11 [1,2,10,0,9,6,8,0,4,0,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step100882 : Forces 13 101 11 [1,2,0,10,9,6,8,0,4,0,7,5] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step100883 : Forces 13 101 11 [1,2,0,0,9,6,8,10,4,0,7,5] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step100884 : Forces 13 101 11 [1,2,0,0,9,6,8,0,4,10,7,5] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step50234 : Forces 13 101 10 [1,2,0,0,9,6,8,0,4,0,7,5] [] Required := by
  refine splitGap ?_ step100880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100881⟩, step100882⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100883⟩, True.intro⟩, step100884⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50235 : Forces 13 101 10 [1,2,0,0,0,6,8,9,4,0,7,5] [] Required := by
  refine priced 6 [(1,p 0x64b524529044d24418820c2)] ?_
  decide +kernel

theorem step50236 : Forces 13 101 10 [1,2,0,0,0,6,8,0,4,9,7,5] [] Required := by
  refine priced 10002 [(476,p 0x54941c420c3cd24418820c2),(953,p 0x4c941c420c3cd24418820c2),(476,p 0x4c941c420c3cd1c318818c2)] ?_
  decide +kernel

theorem step22295 : Forces 13 101 9 [1,2,0,0,0,6,8,0,4,0,7,5] [] Required := by
  refine splitGap ?_ step50231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50232⟩, step50233⟩, step50234⟩, True.intro⟩, True.intro⟩, step50235⟩, True.intro⟩, step50236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22296 : Forces 13 101 9 [1,2,0,0,0,6,0,8,4,0,7,5] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step22297 : Forces 13 101 9 [1,2,0,0,0,6,0,0,4,8,7,5] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step10452 : Forces 13 101 8 [1,2,0,0,0,6,0,0,4,0,7,5] [] Required := by
  refine splitGap ?_ step22291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22292⟩, step22293⟩, step22294⟩, True.intro⟩, step22295⟩, step22296⟩, True.intro⟩, step22297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4180 : Forces 13 101 7 [1,2,0,0,0,6,0,0,4,0,0,5] [] Required := by
  refine splitGap ?_ step10445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10446⟩, step10447⟩, step10448⟩, True.intro⟩, step10449⟩, step10450⟩, True.intro⟩, step10451⟩, step10452⟩, True.intro⟩
  decide +kernel

end Pure13L101
