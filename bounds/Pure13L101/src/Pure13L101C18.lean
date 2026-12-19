import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10325 : Forces 13 101 8 [1,2,0,0,0,0,4,0,6,0,0,5] [7] Required := by
  refine priced 18 [(1,p 0x1964c524c92839344f2c518828c2),(1,p 0x1964c52499283913cd24418820c2),(1,p 0x64c528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step10326 : Forces 13 101 8 [1,2,7,0,0,0,4,0,6,0,0,5] [] Required := by
  refine priced 100 [(6,p 0xcb2629254a41c9a268a41852082902),(9,p 0xcb25a924c941c79e58841842082102),(1,p 0xcae52924c841c7962108),(4,p 0x32529421081e294a),(3,p 0x62d621081e294a),(2,p 0xb5ac294a)] ?_
  decide +kernel

theorem step10327 : Forces 13 101 8 [1,2,0,7,0,0,4,0,6,0,0,5] [] Required := by
  refine priced 9 [(1,p 0xcb262925ca41c99e39482c518828c2)] ?_
  decide +kernel

theorem step21976 : Forces 13 101 9 [1,2,0,0,7,0,4,0,6,0,0,5] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step21977 : Forces 13 101 9 [1,2,8,0,7,0,4,0,6,0,0,5] [] Required := by
  refine priced 9 [(1,p 0x65931492a520e4c831468a41852082902),(1,p 0x64a528318c)] ?_
  decide +kernel

theorem step21978 : Forces 13 101 9 [1,2,0,8,7,0,4,0,6,0,0,5] [] Required := by
  refine priced 9997 [(145,p 0x6593149325a0e54931441883c718838c2),(652,p 0x6593149324a0e4c831439882c518828c2),(217,p 0x65931492a4a0e44731439882c518828c2)] ?_
  decide +kernel

theorem step21979 : Forces 13 101 9 [1,2,0,0,7,8,4,0,6,0,0,5] [] Required := by
  refine priced 10003 [(458,p 0x659314932620e2d061482913c718838c2),(153,p 0x65931492a4a0e250610828f34518828c2),(534,p 0x65729491084091c318818c2),(458,p 0x2e5294)] ?_
  decide +kernel

theorem step21980 : Forces 13 101 9 [1,2,0,0,7,0,4,8,6,0,0,5] [] Required := by
  refine priced 10 [(1,p 0x659314916a40a51c992628f2c518828c2),(1,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step21981 : Forces 13 101 9 [1,2,0,0,7,0,4,0,6,8,0,5] [] Required := by
  refine priced 10001 [(833,p 0x64c5a862d25ca41c890628f2c518828c2),(834,p 0x64c5a85ad24c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step49673 : Forces 13 101 10 [1,2,0,0,7,0,4,0,6,0,8,5] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step100293 : Forces 13 101 11 [1,2,9,0,7,0,4,0,6,0,8,5] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step100294 : Forces 13 101 11 [1,2,9,10,7,0,4,0,6,0,8,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step100295 : Forces 13 101 11 [1,2,9,0,7,10,4,0,6,0,8,5] [] Required := by
  refine priced 9999 [(952,p 0xc98a495290712830841478a41852082902),(477,p 0x2e52924c841c2108),(952,p 0x5294)] ?_
  decide +kernel

theorem step100296 : Forces 13 101 11 [1,2,9,0,7,0,4,10,6,0,8,5] [] Required := by
  refine priced 10003 [(526,p 0xc98a48c5205a8e4c931478a41852082902),(527,p 0xc98a48a520528e4c931468a41852082902)] ?_
  decide +kernel

theorem step100297 : Forces 13 101 11 [1,2,9,0,7,0,4,0,6,10,8,5] [] Required := by
  refine priced 10001 [(1667,p 0x264a0e3c731458841842082102),(833,p 0x264a0e3c73142908)] ?_
  decide +kernel

theorem step49674 : Forces 13 101 10 [1,2,9,0,7,0,4,0,6,0,8,5] [] Required := by
  refine splitGap ?_ step100293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step100294⟩, True.intro⟩, step100295⟩, True.intro⟩, step100296⟩, True.intro⟩, step100297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49675 : Forces 13 101 10 [1,2,0,9,7,0,4,0,6,0,8,5] [] Required := by
  refine priced 9999 [(833,p 0x1931492e520e4c831439882c518828c2),(278,p 0x1931492a4a0e44731439882c518828c2),(556,p 0xa528318c)] ?_
  decide +kernel

theorem step49676 : Forces 13 101 10 [1,2,0,0,7,9,4,0,6,0,8,5] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step49677 : Forces 13 101 10 [1,2,0,0,7,0,4,9,6,0,8,5] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step49678 : Forces 13 101 10 [1,2,0,0,7,0,4,0,6,9,8,5] [] Required := by
  refine priced 10000 [(686,p 0x5ca41c990628f2c518828c2),(98,p 0x54941c88e628f2c518828c2),(196,p 0x4c941c78e628b24418820c2),(589,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step21982 : Forces 13 101 9 [1,2,0,0,7,0,4,0,6,0,8,5] [] Required := by
  refine splitGap ?_ step49673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49674⟩, step49675⟩, True.intro⟩, step49676⟩, True.intro⟩, step49677⟩, True.intro⟩, step49678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10328 : Forces 13 101 8 [1,2,0,0,7,0,4,0,6,0,0,5] [] Required := by
  refine splitGap ?_ step21976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21977⟩, step21978⟩, True.intro⟩, step21979⟩, True.intro⟩, step21980⟩, True.intro⟩, step21981⟩, step21982⟩, True.intro⟩
  decide +kernel

theorem step21983 : Forces 13 101 9 [1,2,0,0,0,7,4,0,6,0,0,5] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step21984 : Forces 13 101 9 [1,2,8,0,0,7,4,0,6,0,0,5] [] Required := by
  refine collision 0 3 5 7 11 ?_
  decide +kernel

theorem step21985 : Forces 13 101 9 [1,2,0,8,0,7,4,0,6,0,0,5] [] Required := by
  refine priced 40 [(1,p 0x659314932620e31062a49483c718838c2),(4,p 0x6593149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step21986 : Forces 13 101 9 [1,2,0,0,8,7,4,0,6,0,0,5] [] Required := by
  refine priced 10003 [(458,p 0x659314932620e2d061482913c718838c2),(153,p 0x65931492a4a0e250610828f34518828c2),(534,p 0x65729491084091c318818c2),(458,p 0x2e5294)] ?_
  decide +kernel

theorem step21987 : Forces 13 101 9 [1,2,0,0,0,7,4,8,6,0,0,5] [] Required := by
  refine priced 9998 [(360,p 0x659314918a40c51c628c5513c618830c2),(451,p 0xcb252923cd24418820c2),(540,p 0x32629434b1c318818c2),(181,p 0x64a52848e18c4),(630,p 0x19294a1218c6)] ?_
  decide +kernel

theorem step21988 : Forces 13 101 9 [1,2,0,0,0,7,4,0,6,8,0,5] [] Required := by
  refine priced 10004 [(167,p 0x64c5a862d264c41c5a0c5513c718838c2),(1000,p 0x64c5a862d254941c420c3cd24418820c2),(166,p 0x64c5a862d24c941c420c3cd24418820c2),(167,p 0x64c5a842103c91c318818c2),(500,p 0xb5ac294a)] ?_
  decide +kernel

theorem step49679 : Forces 13 101 10 [1,2,0,0,0,7,4,0,6,0,8,5] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step49680 : Forces 13 101 10 [1,2,9,0,0,7,4,0,6,0,8,5] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step49681 : Forces 13 101 10 [1,2,0,9,0,7,4,0,6,0,8,5] [] Required := by
  refine priced 10003 [(476,p 0x1931492a4a0e25061e39482c518828c2),(953,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step100298 : Forces 13 101 11 [1,2,0,0,9,7,4,0,6,0,8,5] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step100299 : Forces 13 101 11 [1,2,10,0,9,7,4,0,6,0,8,5] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step100300 : Forces 13 101 11 [1,2,0,10,9,7,4,0,6,0,8,5] [] Required := by
  refine priced 9997 [(256,p 0xc98a4992d071483094144a083c718838c2),(1026,p 0x3262924c941c420c24418820c2),(769,p 0xa5284210)] ?_
  decide +kernel

theorem step100301 : Forces 13 101 11 [1,2,0,0,9,7,4,10,6,0,8,5] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step100302 : Forces 13 101 11 [1,2,0,0,9,7,4,0,6,10,8,5] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step49682 : Forces 13 101 10 [1,2,0,0,9,7,4,0,6,0,8,5] [] Required := by
  refine splitGap ?_ step100298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100299⟩, step100300⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100301⟩, True.intro⟩, step100302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49683 : Forces 13 101 10 [1,2,0,0,0,7,4,9,6,0,8,5] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step49684 : Forces 13 101 10 [1,2,0,0,0,7,4,0,6,9,8,5] [] Required := by
  refine priced 9999 [(370,p 0x54941c4a0c44f24418820c2),(1111,p 0x4c941c420c3cd24418820c2),(371,p 0x4c841c420c3cb1c318818c2),(370,p 0x294a)] ?_
  decide +kernel

theorem step21989 : Forces 13 101 9 [1,2,0,0,0,7,4,0,6,0,8,5] [] Required := by
  refine splitGap ?_ step49679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49680⟩, step49681⟩, step49682⟩, True.intro⟩, True.intro⟩, step49683⟩, True.intro⟩, step49684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10329 : Forces 13 101 8 [1,2,0,0,0,7,4,0,6,0,0,5] [] Required := by
  refine splitGap ?_ step21983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21984⟩, step21985⟩, step21986⟩, True.intro⟩, True.intro⟩, step21987⟩, True.intro⟩, step21988⟩, step21989⟩, True.intro⟩
  decide +kernel

theorem step10330 : Forces 13 101 8 [1,2,0,0,0,0,4,7,6,0,0,5] [] Required := by
  refine priced 10001 [(286,p 0xcb26292314816a3954cf2c518828c2),(571,p 0x659314918a41344f2c518828c2),(286,p 0x659294914a4133cb24418820c2)] ?_
  decide +kernel

theorem step10331 : Forces 13 101 8 [1,2,0,0,0,0,4,0,6,7,0,5] [] Required := by
  refine priced 10000 [(115,p 0xc98b50c5a4b94839344f2c518828c2),(230,p 0xc98b50c5a4a94839344f2c518828c2),(115,p 0xc98b50c5a4a9483913cd2c518828c2),(115,p 0xc98b50c5a4a9483913cd24418820c2),(345,p 0xc98b50c5a4a9283913cd24418820c2),(344,p 0xc98b50c5a499283913cd24418820c2),(345,p 0xc98b50c5a4992838f3cb1c318818c2),(230,p 0xb5ac294a)] ?_
  decide +kernel

theorem step21990 : Forces 13 101 9 [1,2,0,0,0,0,4,0,6,0,7,5] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step21991 : Forces 13 101 9 [1,2,8,0,0,0,4,0,6,0,7,5] [] Required := by
  refine priced 5 [(1,p 0x325a924c941c89e58841842082102)] ?_
  decide +kernel

theorem step21992 : Forces 13 101 9 [1,2,0,8,0,0,4,0,6,0,7,5] [] Required := by
  refine priced 16 [(1,p 0x3262925ca41c99e39482c518828c2),(1,p 0x32629254941c99e39482c418820c2)] ?_
  decide +kernel

theorem step49685 : Forces 13 101 10 [1,2,0,0,8,0,4,0,6,0,7,5] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step49686 : Forces 13 101 10 [1,2,9,0,8,0,4,0,6,0,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step49687 : Forces 13 101 10 [1,2,0,9,8,0,4,0,6,0,7,5] [] Required := by
  refine priced 9999 [(833,p 0x1931492e520e4c831439882c518828c2),(278,p 0x1931492a4a0e44731439882c518828c2),(556,p 0xa528318c)] ?_
  decide +kernel

theorem step100303 : Forces 13 101 11 [1,2,0,0,8,9,4,0,6,0,7,5] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step100304 : Forces 13 101 11 [1,2,10,0,8,9,4,0,6,0,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step100305 : Forces 13 101 11 [1,2,0,10,8,9,4,0,6,0,7,5] [] Required := by
  refine priced 9999 [(225,p 0xc98a499310718830a4144a083c718838c2),(37,p 0xc98a497290712830941442083c718838c2),(1011,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step100306 : Forces 13 101 11 [1,2,0,0,8,9,4,10,6,0,7,5] [] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step100307 : Forces 13 101 11 [1,2,0,0,8,9,4,0,6,10,7,5] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step49688 : Forces 13 101 10 [1,2,0,0,8,9,4,0,6,0,7,5] [] Required := by
  refine splitGap ?_ step100303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100304⟩, step100305⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100306⟩, True.intro⟩, step100307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49689 : Forces 13 101 10 [1,2,0,0,8,0,4,9,6,0,7,5] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step100308 : Forces 13 101 11 [1,2,0,0,8,0,4,0,6,9,7,5] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step100309 : Forces 13 101 11 [1,2,10,0,8,0,4,0,6,9,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step100310 : Forces 13 101 11 [1,2,0,10,8,0,4,0,6,9,7,5] [] Required := by
  refine priced 9 [(1,p 0x2e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step100311 : Forces 13 101 11 [1,2,0,0,8,10,4,0,6,9,7,5] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step100312 : Forces 13 101 11 [1,2,0,0,8,0,4,10,6,9,7,5] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step49690 : Forces 13 101 10 [1,2,0,0,8,0,4,0,6,9,7,5] [] Required := by
  refine splitGap ?_ step100308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100309⟩, step100310⟩, True.intro⟩, step100311⟩, True.intro⟩, step100312⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21993 : Forces 13 101 9 [1,2,0,0,8,0,4,0,6,0,7,5] [] Required := by
  refine splitGap ?_ step49685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49686⟩, step49687⟩, True.intro⟩, step49688⟩, True.intro⟩, step49689⟩, True.intro⟩, step49690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21994 : Forces 13 101 9 [1,2,0,0,0,8,4,0,6,0,7,5] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step21995 : Forces 13 101 9 [1,2,0,0,0,0,4,8,6,0,7,5] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step21996 : Forces 13 101 9 [1,2,0,0,0,0,4,0,6,8,7,5] [] Required := by
  refine priced 6 [(1,p 0xa9283913cd24418820c2)] ?_
  decide +kernel

theorem step10332 : Forces 13 101 8 [1,2,0,0,0,0,4,0,6,0,7,5] [] Required := by
  refine splitGap ?_ step21990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21991⟩, step21992⟩, step21993⟩, step21994⟩, True.intro⟩, step21995⟩, True.intro⟩, step21996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4128 : Forces 13 101 7 [1,2,0,0,0,0,4,0,6,0,0,5] [] Required := by
  refine splitGap ?_ step10325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10326⟩, step10327⟩, step10328⟩, step10329⟩, True.intro⟩, step10330⟩, True.intro⟩, step10331⟩, step10332⟩, True.intro⟩
  decide +kernel

end Pure13L101
