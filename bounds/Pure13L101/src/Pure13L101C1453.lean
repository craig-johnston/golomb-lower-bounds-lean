import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8457 : Forces 13 101 7 [1,0,0,0,5,0,4,0,3,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1964c524c92839320c51e5962882),(1,p 0x1964c52499283911cc51a4922082),(1,p 0x64c528990838f18c51638e1882)] ?_
  decide +kernel

theorem step40488 : Forces 13 101 9 [1,6,0,0,5,0,4,0,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step84032 : Forces 13 101 10 [1,6,8,0,5,0,4,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step84033 : Forces 13 101 10 [1,6,8,9,5,0,4,0,3,0,0,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step84034 : Forces 13 101 10 [1,6,8,0,5,9,4,0,3,0,0,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step84035 : Forces 13 101 10 [1,6,8,0,5,0,4,9,3,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32c98a48c520528e4c931468c41852082902)] ?_
  decide +kernel

theorem step84036 : Forces 13 101 10 [1,6,8,0,5,0,4,0,3,9,0,2] [] Required := by
  refine priced 10002 [(476,p 0x3262d431692a520e4c831478a41852082902),(238,p 0x3262d431692a520e4c731478a41852082902),(953,p 0xc98b50c5a4992838f1cc5162106)] ?_
  decide +kernel

theorem step144976 : Forces 13 101 11 [1,6,8,0,5,0,4,0,3,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step144977 : Forces 13 101 11 [1,6,8,10,5,0,4,0,3,0,9,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step144978 : Forces 13 101 11 [1,6,8,0,5,10,4,0,3,0,9,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step144979 : Forces 13 101 11 [1,6,8,0,5,0,4,10,3,0,9,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step144980 : Forces 13 101 11 [1,6,8,0,5,0,4,0,3,10,9,2] [] Required := by
  refine priced 10001 [(1111,p 0x2a4a0e3c731458a41842082102),(1111,p 0x992838f1cc5162106),(371,p 0x1e318a)] ?_
  decide +kernel

theorem step84037 : Forces 13 101 10 [1,6,8,0,5,0,4,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step144976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144977⟩, True.intro⟩, step144978⟩, True.intro⟩, step144979⟩, True.intro⟩, step144980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40489 : Forces 13 101 9 [1,6,8,0,5,0,4,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step84032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84033⟩, True.intro⟩, step84034⟩, True.intro⟩, step84035⟩, True.intro⟩, step84036⟩, step84037⟩, True.intro⟩
  decide +kernel

theorem step40490 : Forces 13 101 9 [1,6,0,8,5,0,4,0,3,0,0,2] [] Required := by
  refine priced 17 [(1,p 0x659314932520e4c9314398834518828c2),(1,p 0x65931492a4a0e3c731439882c418820c2)] ?_
  decide +kernel

theorem step84038 : Forces 13 101 10 [1,6,0,0,5,8,4,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step84039 : Forces 13 101 10 [1,6,9,0,5,8,4,0,3,0,0,2] [] Required := by
  refine priced 10007 [(556,p 0x32c98a499310714830a41478e41872083902),(1111,p 0x32a94a4884202108)] ?_
  decide +kernel

theorem step84040 : Forces 13 101 10 [1,6,0,9,5,8,4,0,3,0,0,2] [] Required := by
  refine priced 7 [(1,p 0xcb2629254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step84041 : Forces 13 101 10 [1,6,0,0,5,8,4,9,3,0,0,2] [] Required := by
  refine collision 5 7 7 9 12 ?_
  decide +kernel

theorem step84042 : Forces 13 101 10 [1,6,0,0,5,8,4,0,3,9,0,2] [] Required := by
  refine collision 5 7 8 10 12 ?_
  decide +kernel

theorem step144981 : Forces 13 101 11 [1,6,0,0,5,8,4,0,3,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step144982 : Forces 13 101 11 [1,6,10,0,5,8,4,0,3,0,9,2] [] Required := by
  refine collision 0 3 4 7 17 ?_
  decide +kernel

theorem step144983 : Forces 13 101 11 [1,6,0,10,5,8,4,0,3,0,9,2] [] Required := by
  refine priced 9999 [(345,p 0xc98a49931071483094144a083c718838c2),(689,p 0x3262924c941c4a0c2c418820c2),(1380,p 0x5294)] ?_
  decide +kernel

theorem step144984 : Forces 13 101 11 [1,6,0,0,5,8,4,10,3,0,9,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step144985 : Forces 13 101 11 [1,6,0,0,5,8,4,0,3,10,9,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step84043 : Forces 13 101 10 [1,6,0,0,5,8,4,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step144981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144982⟩, step144983⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144984⟩, True.intro⟩, step144985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40491 : Forces 13 101 9 [1,6,0,0,5,8,4,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step84038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84039⟩, step84040⟩, True.intro⟩, True.intro⟩, True.intro⟩, step84041⟩, True.intro⟩, step84042⟩, step84043⟩, True.intro⟩
  decide +kernel

theorem step40492 : Forces 13 101 9 [1,6,0,0,5,0,4,8,3,0,0,2] [] Required := by
  refine priced 10001 [(130,p 0x659314918a40a51c992628f34518828c2),(779,p 0x659314918a40a51c992628d2c518828c2),(130,p 0x32c98a48a520992628d2c518828c2),(130,p 0xc5ac78c628b24318818c2)] ?_
  decide +kernel

theorem step40493 : Forces 13 101 9 [1,6,0,0,5,0,4,0,3,8,0,2] [] Required := by
  refine priced 10003 [(556,p 0x64c5a862d254a41c990628f2c518828c2),(555,p 0x64c5a862d254941c78e628d2c318818c2),(556,p 0x64c5a862d24c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step84044 : Forces 13 101 10 [1,6,0,0,5,0,4,0,3,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step223513 : Forces 13 101 12 [1,6,9,0,5,0,4,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step223514 : Forces 13 101 12 [1,6,9,11,5,0,4,0,3,0,8,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step223515 : Forces 13 101 12 [1,6,9,0,5,11,4,0,3,0,8,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step223516 : Forces 13 101 12 [1,6,9,0,5,0,4,11,3,0,8,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step223517 : Forces 13 101 12 [1,6,9,0,5,0,4,0,3,11,8,2] [] Required := by
  refine priced 10000 [(833,p 0x264a0e3c731458a41842082102),(1667,p 0x992838f1cc5162106)] ?_
  decide +kernel

theorem step144986 : Forces 13 101 11 [1,6,9,0,5,0,4,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step223513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223514⟩, True.intro⟩, step223515⟩, True.intro⟩, step223516⟩, True.intro⟩, step223517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84045 : Forces 13 101 10 [1,6,9,0,5,0,4,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144986
  decide +kernel

theorem step223518 : Forces 13 101 12 [1,6,0,9,5,0,4,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step223519 : Forces 13 101 12 [1,6,11,9,5,0,4,0,3,0,8,2] [] Required := by
  refine priced 9998 [(667,p 0x1931492a520e4c73143988),(666,p 0x1931492a4a0e4c73143188)] ?_
  decide +kernel

theorem step316984 : Forces 13 101 13 [1,6,0,9,5,11,4,0,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step316985 : Forces 13 101 13 [1,6,12,9,5,11,4,0,3,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step316986 : Forces 13 101 13 [1,6,0,9,5,11,4,12,3,0,8,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step316987 : Forces 13 101 13 [1,6,0,9,5,11,4,0,3,12,8,2] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step223520 : Forces 13 101 12 [1,6,0,9,5,11,4,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step316984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316985⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316986⟩, True.intro⟩, step316987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223521 : Forces 13 101 12 [1,6,0,9,5,0,4,11,3,0,8,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step223522 : Forces 13 101 12 [1,6,0,9,5,0,4,0,3,11,8,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step144987 : Forces 13 101 11 [1,6,0,9,5,0,4,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step223518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223519⟩, True.intro⟩, True.intro⟩, step223520⟩, True.intro⟩, step223521⟩, True.intro⟩, step223522⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84046 : Forces 13 101 10 [1,6,0,9,5,0,4,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144987
  decide +kernel

theorem step223523 : Forces 13 101 12 [1,6,0,0,5,9,4,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step223524 : Forces 13 101 12 [1,6,11,0,5,9,4,0,3,0,8,2] [] Required := by
  refine collision 0 3 4 7 18 ?_
  decide +kernel

theorem step223525 : Forces 13 101 12 [1,6,0,11,5,9,4,0,3,0,8,2] [] Required := by
  refine priced 122 [(4,p 0xc98a499310714830a4144a083c718838c2),(6,p 0x3262924c941c420c2c418820c2),(5,p 0x193149264a0e24318818c2)] ?_
  decide +kernel

theorem step223526 : Forces 13 101 12 [1,6,0,0,5,9,4,11,3,0,8,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step223527 : Forces 13 101 12 [1,6,0,0,5,9,4,0,3,11,8,2] [] Required := by
  refine collision 4 6 8 10 14 ?_
  decide +kernel

theorem step144988 : Forces 13 101 11 [1,6,0,0,5,9,4,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step223523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223524⟩, step223525⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223526⟩, True.intro⟩, step223527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84047 : Forces 13 101 10 [1,6,0,0,5,9,4,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144988
  decide +kernel

theorem step84048 : Forces 13 101 10 [1,6,0,0,5,0,4,9,3,0,8,2] [] Required := by
  refine priced 9999 [(833,p 0x19314918a40c51c992628f2c518828c2),(834,p 0xe630b1c318818c2)] ?_
  decide +kernel

theorem step84049 : Forces 13 101 10 [1,6,0,0,5,0,4,0,3,9,8,2] [] Required := by
  refine priced 10001 [(351,p 0x64a41c88e628f2c518828c2),(175,p 0x54941c78e628d2c418820c2),(351,p 0x54941c78e628d24318818c2),(702,p 0x4c941c78e628d24318818c2),(351,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step40494 : Forces 13 101 9 [1,6,0,0,5,0,4,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step84044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84045⟩, step84046⟩, True.intro⟩, step84047⟩, True.intro⟩, step84048⟩, True.intro⟩, step84049⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18295 : Forces 13 101 8 [1,6,0,0,5,0,4,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step40488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40489⟩, step40490⟩, True.intro⟩, step40491⟩, True.intro⟩, step40492⟩, True.intro⟩, step40493⟩, step40494⟩, True.intro⟩
  decide +kernel

theorem step8458 : Forces 13 101 7 [1,6,0,0,5,0,4,0,3,0,0,2] [] Required := by
  refine advance 0 2 ?_ step18295
  decide +kernel

theorem step18296 : Forces 13 101 8 [1,0,6,0,5,0,4,0,3,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f1483162882),(1,p 0xcb262924c941c88e628d1083122082),(1,p 0xc98a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step84050 : Forces 13 101 10 [1,7,6,0,5,0,4,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step84051 : Forces 13 101 10 [1,7,6,9,5,0,4,0,3,0,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step84052 : Forces 13 101 10 [1,7,6,0,5,9,4,0,3,0,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step84053 : Forces 13 101 10 [1,7,6,0,5,0,4,9,3,0,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step84054 : Forces 13 101 10 [1,7,6,0,5,0,4,0,3,9,0,2] [] Required := by
  refine priced 10002 [(476,p 0x3262d431692a520e4c831478a41852082902),(238,p 0x3262d431692a520e4c731478a41852082902),(953,p 0xc98b50c5a4992838f1cc5162106)] ?_
  decide +kernel

theorem step144989 : Forces 13 101 11 [1,7,6,0,5,0,4,0,3,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step144990 : Forces 13 101 11 [1,7,6,10,5,0,4,0,3,0,9,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step144991 : Forces 13 101 11 [1,7,6,0,5,10,4,0,3,0,9,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step144992 : Forces 13 101 11 [1,7,6,0,5,0,4,10,3,0,9,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step144993 : Forces 13 101 11 [1,7,6,0,5,0,4,0,3,10,9,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step84055 : Forces 13 101 10 [1,7,6,0,5,0,4,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step144989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144990⟩, True.intro⟩, step144991⟩, True.intro⟩, step144992⟩, True.intro⟩, step144993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40495 : Forces 13 101 9 [1,7,6,0,5,0,4,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step84050 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84051⟩, True.intro⟩, step84052⟩, True.intro⟩, step84053⟩, True.intro⟩, step84054⟩, step84055⟩, True.intro⟩
  decide +kernel

theorem step18297 : Forces 13 101 8 [1,7,6,0,5,0,4,0,3,0,0,2] [] Required := by
  refine advance 0 2 ?_ step40495
  decide +kernel

theorem step18298 : Forces 13 101 8 [1,0,6,7,5,0,4,0,3,0,0,2] [] Required := by
  refine priced 10000 [(667,p 0x32c98a499250726418a1cc4162882),(666,p 0x32c98a493250722398a18c4122082)] ?_
  decide +kernel

theorem step18299 : Forces 13 101 8 [1,0,6,0,5,7,4,0,3,0,0,2] [] Required := by
  refine priced 10000 [(833,p 0x659314932520e250612828f1c83162882),(834,p 0x65529490e1882)] ?_
  decide +kernel

theorem step18300 : Forces 13 101 8 [1,0,6,0,5,0,4,7,3,0,0,2] [] Required := by
  refine priced 5001 [(37,p 0x659314918a40c51cc94629320831e3882),(257,p 0x659314918a40c51c992628f1883162882),(147,p 0x32c98a48c520990628f1483162882)] ?_
  decide +kernel

theorem step18301 : Forces 13 101 8 [1,0,6,0,5,0,4,0,3,7,0,2] [] Required := by
  refine priced 10002 [(231,p 0x64c5a862d264c41ca94628f1c831e3882),(840,p 0x64c5a862d254941c78e628b1483122082),(421,p 0x64c5a862d254941c78e628b10830e1882),(126,p 0x16b58f18c50e1882)] ?_
  decide +kernel

theorem step40496 : Forces 13 101 9 [1,0,6,0,5,0,4,0,3,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step40497 : Forces 13 101 9 [1,8,6,0,5,0,4,0,3,0,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step40498 : Forces 13 101 9 [1,0,6,8,5,0,4,0,3,0,7,2] [] Required := by
  refine priced 10001 [(145,p 0x19314932520e4c9314398818c3162882),(580,p 0x19314932520e4c8314398818c3162882),(145,p 0xc98a49525071e398a1cc4162882),(289,p 0xc98a49325071e398a1cc40e1882)] ?_
  decide +kernel

theorem step40499 : Forces 13 101 9 [1,0,6,0,5,8,4,0,3,0,7,2] [] Required := by
  refine priced 10002 [(333,p 0x19314932520e250612828f1c83162882),(334,p 0x1931492a520e250612828f1c83162882),(666,p 0x64c524992838b10830e1882),(1000,p 0xa1082)] ?_
  decide +kernel

theorem step40500 : Forces 13 101 9 [1,0,6,0,5,0,4,8,3,0,7,2] [] Required := by
  refine priced 40 [(2,p 0x19314918a40b51c992628d1883162882),(2,p 0xc98a48c520990628d1883162882),(1,p 0xd18c50e1882)] ?_
  decide +kernel

theorem step40501 : Forces 13 101 9 [1,0,6,0,5,0,4,0,3,8,7,2] [] Required := by
  refine priced 10002 [(179,p 0x64a41c78e628d1883162882),(357,p 0x54941c78e628d18830e1882),(893,p 0x54941c78e628b14830e1882),(357,p 0x4c841c78e628b14830e1882),(178,p 0x1321071e318a14840e1882),(357,p 0x25081e318a14840e1882)] ?_
  decide +kernel

theorem step18302 : Forces 13 101 8 [1,0,6,0,5,0,4,0,3,0,7,2] [] Required := by
  refine splitGap ?_ step40496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40497⟩, True.intro⟩, step40498⟩, True.intro⟩, step40499⟩, True.intro⟩, step40500⟩, True.intro⟩, step40501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8459 : Forces 13 101 7 [1,0,6,0,5,0,4,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step18296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18297⟩, True.intro⟩, step18298⟩, True.intro⟩, step18299⟩, True.intro⟩, step18300⟩, True.intro⟩, step18301⟩, step18302⟩, True.intro⟩
  decide +kernel

theorem step8460 : Forces 13 101 7 [1,0,0,6,5,0,4,0,3,0,0,2] [] Required := by
  refine priced 10000 [(370,p 0xcb2629264c41c99262893107962882),(371,p 0xcb2629254941c88e62873105962882),(370,p 0xcb2629254941c78e62873105922082),(185,p 0x65529490a1082),(741,p 0x316b0a1082)] ?_
  decide +kernel

theorem step8461 : Forces 13 101 7 [1,0,0,0,5,6,4,0,3,0,0,2] [] Required := by
  refine priced 9998 [(588,p 0xcb2629264c41c520c29052279e3882),(98,p 0x1954a52438e1882),(785,p 0x1954a52438a1082),(98,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step8462 : Forces 13 101 7 [1,0,0,0,5,0,4,6,3,0,0,2] [] Required := by
  refine priced 10004 [(109,p 0xcb26292314818a39930c52689a3082),(181,p 0xcb26292314818a39324c51e5962882),(471,p 0x659314918a41320c51e5962882),(181,p 0x659314918a41320c51a5962882),(725,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step8463 : Forces 13 101 7 [1,0,0,0,5,0,4,0,3,6,0,2] [] Required := by
  refine priced 9999 [(192,p 0xc98b50c5a4c98839528c51e79a3082),(193,p 0xc98b50c5a4a94839120c51e5962882),(769,p 0xc98b50c5a4a92838f1cc51a58e1882),(384,p 0xc98b50c5a4992838f1cc51658e1882)] ?_
  decide +kernel

theorem step18303 : Forces 13 101 8 [1,0,0,0,5,0,4,0,3,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step18304 : Forces 13 101 8 [1,7,0,0,5,0,4,0,3,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step84056 : Forces 13 101 10 [1,0,7,0,5,0,4,0,3,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step223528 : Forces 13 101 12 [1,9,7,0,5,0,4,0,3,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step223529 : Forces 13 101 12 [1,9,7,11,5,0,4,0,3,0,6,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step223530 : Forces 13 101 12 [1,9,7,0,5,11,4,0,3,0,6,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step223531 : Forces 13 101 12 [1,9,7,0,5,0,4,11,3,0,6,2] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520628e4c931488e41852082902),(416,p 0xc98a48c520628e4c931478c41852082902)] ?_
  decide +kernel

theorem step223532 : Forces 13 101 12 [1,9,7,0,5,0,4,0,3,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step144994 : Forces 13 101 11 [1,9,7,0,5,0,4,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step223528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223529⟩, True.intro⟩, step223530⟩, True.intro⟩, step223531⟩, True.intro⟩, step223532⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84057 : Forces 13 101 10 [1,9,7,0,5,0,4,0,3,0,6,2] [] Required := by
  refine advance 0 2 ?_ step144994
  decide +kernel

theorem step84058 : Forces 13 101 10 [1,0,7,9,5,0,4,0,3,0,6,2] [] Required := by
  refine priced 10000 [(128,p 0x193149324a0e4c931439881cc3162882),(513,p 0xc98a499250726418a1cc4162882),(128,p 0xc98a495250726418a1cc4162882),(128,p 0xc98a495250722398a18c4162882),(129,p 0xc98a49525071e398a18c4162882),(128,p 0xc98a49325071e398a18c4162882),(128,p 0xc98a49325071e398a18c4122082)] ?_
  decide +kernel

theorem step144995 : Forces 13 101 11 [1,0,7,0,5,9,4,0,3,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step144996 : Forces 13 101 11 [1,10,7,0,5,9,4,0,3,0,6,2] [] Required := by
  refine collision 0 3 4 7 18 ?_
  decide +kernel

theorem step144997 : Forces 13 101 11 [1,0,7,10,5,9,4,0,3,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step144998 : Forces 13 101 11 [1,0,7,0,5,9,4,10,3,0,6,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step144999 : Forces 13 101 11 [1,0,7,0,5,9,4,0,3,10,6,2] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step84059 : Forces 13 101 10 [1,0,7,0,5,9,4,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step144995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step144996⟩, True.intro⟩, step144997⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144998⟩, True.intro⟩, step144999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84060 : Forces 13 101 10 [1,0,7,0,5,0,4,9,3,0,6,2] [] Required := by
  refine priced 10006 [(313,p 0x19314918a40c51c992628f1883162882),(312,p 0x19314918a40a51c992628f1883162882),(313,p 0x19314918a40a51c992628d1883162882)] ?_
  decide +kernel

theorem step84061 : Forces 13 101 10 [1,0,7,0,5,0,4,0,3,9,6,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step40502 : Forces 13 101 9 [1,0,7,0,5,0,4,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step84056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step84057⟩, True.intro⟩, step84058⟩, True.intro⟩, step84059⟩, True.intro⟩, step84060⟩, True.intro⟩, step84061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18305 : Forces 13 101 8 [1,0,7,0,5,0,4,0,3,0,6,2] [] Required := by
  refine advance 10 12 ?_ step40502
  decide +kernel

theorem step18306 : Forces 13 101 8 [1,0,0,7,5,0,4,0,3,0,6,2] [] Required := by
  refine priced 10004 [(556,p 0x32629264c41c99262873107962882),(555,p 0x3262924c941c78e62873105922082)] ?_
  decide +kernel

theorem step18307 : Forces 13 101 8 [1,0,0,0,5,7,4,0,3,0,6,2] [] Required := by
  refine priced 9998 [(333,p 0x32629264c41c620c31052679e3882),(667,p 0xc98a49325071e58e1882),(1667,p 0x38a1082)] ?_
  decide +kernel

theorem step18308 : Forces 13 101 8 [1,0,0,0,5,0,4,7,3,0,6,2] [] Required := by
  refine priced 10002 [(133,p 0x326292314818a39924c5267962882),(334,p 0x326292314818a39324c51e5962882),(333,p 0x326292314818a39320c51e5922082),(467,p 0x20c61248e1882),(1200,p 0x1238a1082)] ?_
  decide +kernel

theorem step18309 : Forces 13 101 8 [1,0,0,0,5,0,4,0,3,7,6,2] [] Required := by
  refine priced 10002 [(455,p 0xa9283911cc51e5922082),(454,p 0xa9283911cc51a58e1882),(455,p 0x992838f18c51648e1882),(909,p 0x990838f18c51638e1882)] ?_
  decide +kernel

theorem step8464 : Forces 13 101 7 [1,0,0,0,5,0,4,0,3,0,6,2] [] Required := by
  refine splitGap ?_ step18303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18304⟩, step18305⟩, step18306⟩, True.intro⟩, step18307⟩, True.intro⟩, step18308⟩, True.intro⟩, step18309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3230 : Forces 13 101 6 [1,0,0,0,5,0,4,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step8457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8458⟩, step8459⟩, step8460⟩, True.intro⟩, step8461⟩, True.intro⟩, step8462⟩, True.intro⟩, step8463⟩, step8464⟩, True.intro⟩
  decide +kernel

theorem step8465 : Forces 13 101 7 [1,0,0,0,0,5,4,0,3,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1964c524c92838941889e5962882),(1,p 0x1964c524992838841879a4922082),(1,p 0x3262944c841c69638e1882)] ?_
  decide +kernel

theorem step40503 : Forces 13 101 9 [1,6,0,0,0,5,4,0,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step145000 : Forces 13 101 11 [1,6,8,0,0,5,4,0,3,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062278a41852082902),(1,p 0x6593149264a0e21061e68841842082102),(1,p 0xc98a51321071a2908)] ?_
  decide +kernel

theorem step145001 : Forces 13 101 11 [1,6,8,10,0,5,4,0,3,0,0,2] [] Required := by
  refine priced 9996 [(222,p 0x32c98a499310718831324a41051872883942),(1111,p 0x6593149264a0e21061e3148)] ?_
  decide +kernel

theorem step145002 : Forces 13 101 11 [1,6,8,0,10,5,4,0,3,0,0,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step145003 : Forces 13 101 11 [1,6,8,0,0,5,4,10,3,0,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step145004 : Forces 13 101 11 [1,6,8,0,0,5,4,0,3,10,0,2] [] Required := by
  refine priced 80 [(1,p 0x3262d4316932620e31062a78e41872083902),(4,p 0x3262d431692a4a0e25061e68841842082102),(6,p 0x3262d43169264a0e21061e68841842082102),(4,p 0x62d621081e2108)] ?_
  decide +kernel

theorem step223533 : Forces 13 101 12 [1,6,8,0,0,5,4,0,3,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step223534 : Forces 13 101 12 [1,6,8,11,0,5,4,0,3,0,10,2] [] Required := by
  refine priced 13 [(1,p 0x32629254941c4a0c3c72902946),(1,p 0x193149264a0e25061e3148)] ?_
  decide +kernel

theorem step386440 : Forces 13 101 14 [1,6,8,0,11,5,4,0,3,0,10,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step386441 : Forces 13 101 14 [1,6,8,13,11,5,4,0,3,0,10,2] [] Required := by
  refine priced 20 [(1,p 0x64c524a9483894184a0a),(2,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step386442 : Forces 13 101 14 [1,6,8,0,11,5,4,13,3,0,10,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step386443 : Forces 13 101 14 [1,6,8,0,11,5,4,0,3,13,10,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step316988 : Forces 13 101 13 [1,6,8,0,11,5,4,0,3,0,10,2] [] Required := by
  refine splitGap ?_ step386440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386441⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386442⟩, True.intro⟩, step386443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223535 : Forces 13 101 12 [1,6,8,0,11,5,4,0,3,0,10,2] [] Required := by
  refine advance 10 12 ?_ step316988
  decide +kernel

theorem step223536 : Forces 13 101 12 [1,6,8,0,0,5,4,11,3,0,10,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step223537 : Forces 13 101 12 [1,6,8,0,0,5,4,0,3,11,10,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step145005 : Forces 13 101 11 [1,6,8,0,0,5,4,0,3,0,10,2] [] Required := by
  refine splitGap ?_ step223533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223534⟩, step223535⟩, True.intro⟩, True.intro⟩, step223536⟩, True.intro⟩, step223537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84062 : Forces 13 101 10 [1,6,8,0,0,5,4,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step145000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145001⟩, step145002⟩, True.intro⟩, True.intro⟩, step145003⟩, True.intro⟩, step145004⟩, step145005⟩, True.intro⟩
  decide +kernel

theorem step40504 : Forces 13 101 9 [1,6,8,0,0,5,4,0,3,0,0,2] [] Required := by
  refine advance 5 7 ?_ step84062
  decide +kernel

theorem step40505 : Forces 13 101 9 [1,6,0,8,0,5,4,0,3,0,0,2] [] Required := by
  refine priced 20 [(1,p 0x65931492a520e25061e39482c418820c2),(1,p 0x6593149264a0e25061e39482c418820c2),(1,p 0x6593149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step40506 : Forces 13 101 9 [1,6,0,0,8,5,4,0,3,0,0,2] [] Required := by
  refine priced 9999 [(312,p 0x659314932620e2d061482933c718838c2),(313,p 0x659314932520e290612828f3c618830c2),(625,p 0x1954a52418c6),(625,p 0x64a52818c6),(1563,p 0x5ad6)] ?_
  decide +kernel

theorem step40507 : Forces 13 101 9 [1,6,0,0,0,5,4,8,3,0,0,2] [] Required := by
  refine priced 10002 [(417,p 0x659314918a40c51c5a8c4d334618830c2),(416,p 0x1964c52452903cd24418820c2),(625,p 0xcaa529234924318818c2)] ?_
  decide +kernel

theorem step40508 : Forces 13 101 9 [1,6,0,0,0,5,4,0,3,8,0,2] [] Required := by
  refine priced 9998 [(943,p 0x64c5a862d254a41c4a0c3cf2c418820c2),(189,p 0x64c5a862d24c941c420c3cd24418820c2),(377,p 0x3262d43169264a0e3cb24318818c2),(189,p 0xc5ac69218c6),(566,p 0x16b58529418c6)] ?_
  decide +kernel

theorem step223538 : Forces 13 101 12 [1,6,0,0,0,5,4,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step223539 : Forces 13 101 12 [1,6,11,0,0,5,4,0,3,0,8,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e68841842082102)] ?_
  decide +kernel

theorem step223540 : Forces 13 101 12 [1,6,0,11,0,5,4,0,3,0,8,2] [] Required := by
  refine priced 13 [(1,p 0x1931492a4a0e25061e39482c418820c2),(1,p 0x193149264a0e25061e314824418820c2)] ?_
  decide +kernel

theorem step316989 : Forces 13 101 13 [1,6,0,0,11,5,4,0,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step386444 : Forces 13 101 14 [1,6,12,0,11,5,4,0,3,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step386445 : Forces 13 101 14 [1,6,12,13,11,5,4,0,3,0,8,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step386446 : Forces 13 101 14 [1,6,12,0,11,5,4,13,3,0,8,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step386447 : Forces 13 101 14 [1,6,12,0,11,5,4,0,3,13,8,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step316990 : Forces 13 101 13 [1,6,12,0,11,5,4,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step386444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386445⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386446⟩, True.intro⟩, step386447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316991 : Forces 13 101 13 [1,6,0,12,11,5,4,0,3,0,8,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c24418820c2)] ?_
  decide +kernel

theorem step316992 : Forces 13 101 13 [1,6,0,0,11,5,4,12,3,0,8,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step316993 : Forces 13 101 13 [1,6,0,0,11,5,4,0,3,12,8,2] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step223541 : Forces 13 101 12 [1,6,0,0,11,5,4,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step316989 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316990⟩, step316991⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316992⟩, True.intro⟩, step316993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223542 : Forces 13 101 12 [1,6,0,0,0,5,4,11,3,0,8,2] [] Required := by
  refine priced 9997 [(588,p 0xc98a48c5205a8e4cf2c418820c2),(588,p 0x3262923cd24418820c2),(1765,p 0x59218c6)] ?_
  decide +kernel

theorem step223543 : Forces 13 101 12 [1,6,0,0,0,5,4,0,3,11,8,2] [] Required := by
  refine priced 10000 [(455,p 0x54941c4a0c3cd24418820c2),(909,p 0x4c941c420c3cd24418820c2),(454,p 0x4c941c420c3cd24318818c2)] ?_
  decide +kernel

theorem step145006 : Forces 13 101 11 [1,6,0,0,0,5,4,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step223538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223539⟩, step223540⟩, step223541⟩, True.intro⟩, True.intro⟩, step223542⟩, True.intro⟩, step223543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84063 : Forces 13 101 10 [1,6,0,0,0,5,4,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step145006
  decide +kernel

theorem step40509 : Forces 13 101 9 [1,6,0,0,0,5,4,0,3,0,8,2] [] Required := by
  refine advance 5 7 ?_ step84063
  decide +kernel

theorem step18310 : Forces 13 101 8 [1,6,0,0,0,5,4,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step40503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40504⟩, step40505⟩, step40506⟩, True.intro⟩, True.intro⟩, step40507⟩, True.intro⟩, step40508⟩, step40509⟩, True.intro⟩
  decide +kernel

theorem step8466 : Forces 13 101 7 [1,6,0,0,0,5,4,0,3,0,0,2] [] Required := by
  refine advance 0 2 ?_ step18310
  decide +kernel

theorem step18311 : Forces 13 101 8 [1,0,6,0,0,5,4,0,3,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f1483162882),(1,p 0xcb262924c941c420c3cd1083122082),(1,p 0x64c528990838d14840e1882)] ?_
  decide +kernel

theorem step145007 : Forces 13 101 11 [1,7,6,0,0,5,4,0,3,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062278a41852082902),(1,p 0x6593149264a0e21061e68841842082102),(1,p 0xc98a51321071a2908)] ?_
  decide +kernel

theorem step145008 : Forces 13 101 11 [1,7,6,10,0,5,4,0,3,0,0,2] [] Required := by
  refine priced 9996 [(222,p 0x32c98a499310718831324a41051872883942),(1111,p 0x6593149264a0e21061e3148)] ?_
  decide +kernel

theorem step145009 : Forces 13 101 11 [1,7,6,0,10,5,4,0,3,0,0,2] [] Required := by
  refine priced 10002 [(417,p 0x32c98a499310718830a41478e41872083902),(208,p 0x32c98a497290714830941478e41872083902),(625,p 0xcaa5292)] ?_
  decide +kernel

theorem step145010 : Forces 13 101 11 [1,7,6,0,0,5,4,10,3,0,0,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step145011 : Forces 13 101 11 [1,7,6,0,0,5,4,0,3,10,0,2] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step223544 : Forces 13 101 12 [1,7,6,0,0,5,4,0,3,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step223545 : Forces 13 101 12 [1,7,6,11,0,5,4,0,3,0,10,2] [] Required := by
  refine priced 13 [(1,p 0x32629254941c4a0c3c72902946),(1,p 0x193149264a0e25061e3148)] ?_
  decide +kernel

theorem step440757 : Forces 13 101 16 [1,7,6,0,11,5,4,0,3,0,10,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step440758 : Forces 13 101 16 [1,7,6,15,11,5,4,0,3,0,10,2] [] Required := by
  refine priced 10 [(1,p 0x64c524a9483894184a0a)] ?_
  decide +kernel

theorem step440759 : Forces 13 101 16 [1,7,6,0,11,5,4,15,3,0,10,2] [] Required := by
  refine priced 16 [(1,p 0x19314914a40a51c78c41862082902),(4,p 0x54a5242108)] ?_
  decide +kernel

theorem step450180 : Forces 13 101 18 [1,7,6,0,11,5,4,0,3,15,10,2] [17] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step450181 : Forces 13 101 18 [1,7,6,17,11,5,4,0,3,15,10,2] [] Required := by
  refine collision 1 4 8 12 30 ?_
  decide +kernel

theorem step450182 : Forces 13 101 18 [1,7,6,0,11,5,4,17,3,15,10,2] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step447986 : Forces 13 101 17 [1,7,6,0,11,5,4,0,3,15,10,2] [] Required := by
  refine splitGap ?_ step450180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450181⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440760 : Forces 13 101 16 [1,7,6,0,11,5,4,0,3,15,10,2] [] Required := by
  refine advance 4 6 ?_ step447986
  decide +kernel

theorem step423455 : Forces 13 101 15 [1,7,6,0,11,5,4,0,3,0,10,2] [] Required := by
  refine splitGap ?_ step440757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440758⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440759⟩, True.intro⟩, step440760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386448 : Forces 13 101 14 [1,7,6,0,11,5,4,0,3,0,10,2] [] Required := by
  refine advance 0 3 ?_ step423455
  decide +kernel

theorem step316994 : Forces 13 101 13 [1,7,6,0,11,5,4,0,3,0,10,2] [] Required := by
  refine advance 1 3 ?_ step386448
  decide +kernel

theorem step223546 : Forces 13 101 12 [1,7,6,0,11,5,4,0,3,0,10,2] [] Required := by
  refine advance 10 12 ?_ step316994
  decide +kernel

theorem step223547 : Forces 13 101 12 [1,7,6,0,0,5,4,11,3,0,10,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step223548 : Forces 13 101 12 [1,7,6,0,0,5,4,0,3,11,10,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step145012 : Forces 13 101 11 [1,7,6,0,0,5,4,0,3,0,10,2] [] Required := by
  refine splitGap ?_ step223544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223545⟩, step223546⟩, True.intro⟩, True.intro⟩, step223547⟩, True.intro⟩, step223548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84064 : Forces 13 101 10 [1,7,6,0,0,5,4,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step145007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step145008⟩, step145009⟩, True.intro⟩, True.intro⟩, step145010⟩, True.intro⟩, step145011⟩, step145012⟩, True.intro⟩
  decide +kernel

theorem step40510 : Forces 13 101 9 [1,7,6,0,0,5,4,0,3,0,0,2] [] Required := by
  refine advance 5 7 ?_ step84064
  decide +kernel

theorem step18312 : Forces 13 101 8 [1,7,6,0,0,5,4,0,3,0,0,2] [] Required := by
  refine advance 0 2 ?_ step40510
  decide +kernel

theorem step18313 : Forces 13 101 8 [1,0,6,7,0,5,4,0,3,0,0,2] [] Required := by
  refine priced 10002 [(566,p 0x65931492a4a0e25061e39481ca3122082),(94,p 0x32c98a493250712830f18a4122082),(868,p 0x32c98a493250710830f18a4122082),(95,p 0xcaa52924c941c420c14a5122082),(37,p 0x6552949264a0e21060a1082),(95,p 0x316b264a0e21060a1082)] ?_
  decide +kernel

theorem step18314 : Forces 13 101 8 [1,0,6,0,7,5,4,0,3,0,0,2] [] Required := by
  refine priced 10000 [(833,p 0x659314932520e250612828f1c83162882),(834,p 0x65529490e1882)] ?_
  decide +kernel

theorem step18315 : Forces 13 101 8 [1,0,6,0,0,5,4,7,3,0,0,2] [] Required := by
  refine priced 10002 [(411,p 0x32c98a48c520528e44d1883162882),(222,p 0x1964c524629044d1883162882),(126,p 0x1964c5245a9044d1483162882),(159,p 0x1964b524529044b1483162882),(601,p 0x32629434910830e1882),(32,p 0x3262942c910830e1882),(31,p 0x32529414a50e1882),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step18316 : Forces 13 101 8 [1,0,6,0,0,5,4,0,3,7,0,2] [] Required := by
  refine priced 10005 [(313,p 0x64c5a862d264c41c520c4cf1c831a3082),(250,p 0x64c5a862d254a41c4a0c3cd1483122082),(562,p 0x64c5a862d24c941c420c3cd1083122082),(250,p 0xc98b50c5a44a103c910830e1882),(250,p 0x62d614a50e1882)] ?_
  decide +kernel

theorem step18317 : Forces 13 101 8 [1,0,6,0,0,5,4,0,3,0,7,2] [] Required := by
  refine collision 5 7 10 12 9 ?_
  decide +kernel

theorem step8467 : Forces 13 101 7 [1,0,6,0,0,5,4,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step18311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step18312⟩, True.intro⟩, step18313⟩, step18314⟩, True.intro⟩, True.intro⟩, step18315⟩, True.intro⟩, step18316⟩, step18317⟩, True.intro⟩
  decide +kernel

theorem step8468 : Forces 13 101 7 [1,0,0,6,0,5,4,0,3,0,0,2] [] Required := by
  refine priced 9998 [(164,p 0xcb2629254941c4a0c44729079a3082),(984,p 0xcb2629254941c4a0c3c72904922082),(163,p 0xcb262924c941c4a0c3c72904922082),(164,p 0xcb262924c941c420c3c62904922082)] ?_
  decide +kernel

theorem step8469 : Forces 13 101 7 [1,0,0,0,6,5,4,0,3,0,0,2] [] Required := by
  refine priced 9998 [(588,p 0xcb2629264c41c520c29052279e3882),(98,p 0x1954a52438e1882),(785,p 0x1954a52438a1082),(98,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step8470 : Forces 13 101 7 [1,0,0,0,0,5,4,6,3,0,0,2] [] Required := by
  refine collision 5 7 7 9 9 ?_
  decide +kernel

theorem step8471 : Forces 13 101 7 [1,0,0,0,0,5,4,0,3,6,0,2] [] Required := by
  refine collision 5 7 8 10 9 ?_
  decide +kernel

theorem step8472 : Forces 13 101 7 [1,0,0,0,0,5,4,0,3,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x64c524992838941879e5922082),(834,p 0x64c524992838941879a48e1882),(833,p 0x38a1082)] ?_
  decide +kernel

theorem step3231 : Forces 13 101 6 [1,0,0,0,0,5,4,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step8465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8466⟩, step8467⟩, step8468⟩, step8469⟩, True.intro⟩, True.intro⟩, step8470⟩, True.intro⟩, step8471⟩, step8472⟩, True.intro⟩
  decide +kernel

end Pure13L101
