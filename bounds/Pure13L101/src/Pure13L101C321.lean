import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step12026 : Forces 13 101 8 [1,4,0,0,0,2,6,0,0,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c4a0c44f2c518828c2),(1,p 0x196594c941c420c3cd24418820c2),(1,p 0xcb29a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step12027 : Forces 13 101 8 [1,4,7,0,0,2,6,0,0,0,0,3] [] Required := by
  refine priced 10002 [(182,p 0xcb2cb2520e29062678e41862083102),(182,p 0xcb2baa4a0e25061e68841842082102),(1272,p 0xcb2aa6420e21061e48841842082102),(1273,p 0x1955321081a2108)] ?_
  decide +kernel

theorem step12028 : Forces 13 101 8 [1,4,0,7,0,2,6,0,0,0,0,3] [] Required := by
  refine priced 10002 [(1000,p 0xcb2caa4a0e25061e394824418820c2),(667,p 0xcb2aa6420e21061e394824418820c2),(333,p 0x64a5284210)] ?_
  decide +kernel

theorem step12029 : Forces 13 101 8 [1,4,0,0,7,2,6,0,0,0,0,3] [] Required := by
  refine priced 10002 [(494,p 0xcb2cb25a0e29061482913c718838c2),(247,p 0x32caa990838b1c318818c2),(370,p 0x32ca6990838b1c318818c2),(185,p 0xcb2990840b1c318818c2),(62,p 0x32aa642101c318818c2),(864,p 0xcaa4a52)] ?_
  decide +kernel

theorem step12030 : Forces 13 101 8 [1,4,0,0,0,2,6,7,0,0,0,3] [] Required := by
  refine priced 9997 [(46,p 0xcb2c98940c49c624c4d344818840c2),(1019,p 0xcb2b94940949c4a4c44d24418820c2),(185,p 0x6595494a04a4e3cd24418820c2),(648,p 0x32ca64a5034b1c318818c2),(509,p 0x5ca5282108)] ?_
  decide +kernel

theorem step57847 : Forces 13 101 10 [1,4,0,0,0,2,6,0,7,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step57848 : Forces 13 101 10 [1,4,9,0,0,2,6,0,7,0,0,3] [] Required := by
  refine priced 10000 [(227,p 0x6593149325a0e29062678e41862083102),(1137,p 0x6593149264a0e25061e68841842082102),(454,p 0x64a528314a)] ?_
  decide +kernel

theorem step57849 : Forces 13 101 10 [1,4,0,9,0,2,6,0,7,0,0,3] [] Required := by
  refine priced 9998 [(119,p 0x659314932620e31062a494844718838c2),(39,p 0x659314932620e31062649483c718838c2),(40,p 0x659314932620e2d062649483c718838c2),(39,p 0x659314932620e2d062649483c618830c2),(1067,p 0x6593149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step57850 : Forces 13 101 10 [1,4,0,0,9,2,6,0,7,0,0,3] [] Required := by
  refine priced 4998 [(115,p 0x659314932620e31061882933c718838c2),(153,p 0x659314932520e29061282913c718838c2),(326,p 0x65529491084091c318818c2)] ?_
  decide +kernel

theorem step57851 : Forces 13 101 10 [1,4,0,0,0,2,6,9,7,0,0,3] [] Required := by
  refine priced 9999 [(86,p 0x659314918a40c51c628c65344818840c2),(29,p 0x659314918a40c51c628c4d344818840c2),(86,p 0x659314918a40c51c628c4cf3c718838c2),(891,p 0xcb262923cd24418820c2),(431,p 0x32629434b1c318818c2)] ?_
  decide +kernel

theorem step57852 : Forces 13 101 10 [1,4,0,0,0,2,6,0,7,9,0,3] [] Required := by
  refine priced 9999 [(1333,p 0x64c5a862d254941c4a0c3cf24418820c2),(667,p 0x64b5a842103c91c318818c2)] ?_
  decide +kernel

theorem step110120 : Forces 13 101 11 [1,4,0,0,0,2,6,0,7,0,9,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step110121 : Forces 13 101 11 [1,4,10,0,0,2,6,0,7,0,9,3] [] Required := by
  refine priced 10002 [(1429,p 0x193149264a0e25061e68841842082102),(1428,p 0x529421081a2108)] ?_
  decide +kernel

theorem step110122 : Forces 13 101 11 [1,4,0,10,0,2,6,0,7,0,9,3] [] Required := by
  refine priced 4998 [(128,p 0x19314932620e31062649483c718838c2),(513,p 0x193149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step110123 : Forces 13 101 11 [1,4,0,0,10,2,6,0,7,0,9,3] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step110124 : Forces 13 101 11 [1,4,0,0,0,2,6,10,7,0,9,3] [] Required := by
  refine priced 9998 [(172,p 0x19314918a40c51c628c5d33c618830c2),(29,p 0x19314918a40b51c528c4d124418820c2),(1121,p 0x3262923cd24418820c2),(287,p 0x3c91c318818c2)] ?_
  decide +kernel

theorem step110125 : Forces 13 101 11 [1,4,0,0,0,2,6,0,7,10,9,3] [] Required := by
  refine priced 9999 [(1333,p 0x54941c4a0c3cf24418820c2),(667,p 0x42103c91c318818c2)] ?_
  decide +kernel

theorem step57853 : Forces 13 101 10 [1,4,0,0,0,2,6,0,7,0,9,3] [] Required := by
  refine splitGap ?_ step110120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110121⟩, step110122⟩, step110123⟩, True.intro⟩, True.intro⟩, step110124⟩, True.intro⟩, step110125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26467 : Forces 13 101 9 [1,4,0,0,0,2,6,0,7,0,0,3] [] Required := by
  refine splitGap ?_ step57847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57848⟩, step57849⟩, step57850⟩, True.intro⟩, True.intro⟩, step57851⟩, True.intro⟩, step57852⟩, step57853⟩, True.intro⟩
  decide +kernel

theorem step12031 : Forces 13 101 8 [1,4,0,0,0,2,6,0,7,0,0,3] [] Required := by
  refine advance 5 7 ?_ step26467
  decide +kernel

theorem step57854 : Forces 13 101 10 [1,4,0,0,0,2,6,0,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step57855 : Forces 13 101 10 [1,4,9,0,0,2,6,0,0,7,0,3] [] Required := by
  refine priced 10000 [(210,p 0x64c5a8cae520e29062278e41862083102),(567,p 0x64c5a8caa4a0e25061e68841842082102),(336,p 0x64c5a8ba6420e21061e68841842082102),(736,p 0x19316a2a89083884187922106),(168,p 0xc96b51521081a2108)] ?_
  decide +kernel

theorem step57856 : Forces 13 101 10 [1,4,0,9,0,2,6,0,0,7,0,3] [] Required := by
  refine priced 10002 [(833,p 0x64c5a8caa4a0e250622394824418820c2),(834,p 0x64c5a8ba6420e21061e314824418820c2)] ?_
  decide +kernel

theorem step57857 : Forces 13 101 10 [1,4,0,0,9,2,6,0,0,7,0,3] [] Required := by
  refine priced 10004 [(417,p 0x64c5a8cb2620e2d061482913c718838c2),(83,p 0x64c5a8caa4a0e210610828f34618830c2),(500,p 0x19316a2a990838b1c318818c2),(417,p 0x64c5a8a90840b1c318818c2)] ?_
  decide +kernel

theorem step57858 : Forces 13 101 10 [1,4,0,0,0,2,6,9,0,7,0,3] [] Required := by
  refine priced 10002 [(200,p 0x64c5a8c98940c49c624c5513c718838c2),(333,p 0x64c5a8c94940a49c4a4c44f24418820c2),(234,p 0x19316a2a4a503cd24418820c2),(900,p 0x19316a2a4a503c924318818c2),(1066,p 0xb5ac2108)] ?_
  decide +kernel

theorem step57859 : Forces 13 101 10 [1,4,0,0,0,2,6,0,9,7,0,3] [] Required := by
  refine priced 9999 [(1333,p 0x64c5a862d254941c4a0c3cf24418820c2),(667,p 0x64b5a842103c91c318818c2)] ?_
  decide +kernel

theorem step110126 : Forces 13 101 11 [1,4,0,0,0,2,6,0,0,7,9,3] [10] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step110127 : Forces 13 101 11 [1,4,10,0,0,2,6,0,0,7,9,3] [] Required := by
  refine priced 10001 [(1154,p 0xca64a0e21061e68841842082102),(384,p 0xaa6420e21061e68841842082102),(385,p 0xaa6420e21061e2108),(385,p 0xaa2420e21061e2108)] ?_
  decide +kernel

theorem step177040 : Forces 13 101 12 [1,4,0,10,0,2,6,0,0,7,9,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step177041 : Forces 13 101 12 [1,4,11,10,0,2,6,0,0,7,9,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step177042 : Forces 13 101 12 [1,4,0,10,11,2,6,0,0,7,9,3] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step177043 : Forces 13 101 12 [1,4,0,10,0,2,6,11,0,7,9,3] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step177044 : Forces 13 101 12 [1,4,0,10,0,2,6,0,11,7,9,3] [] Required := by
  refine priced 10002 [(667,p 0x2a4a0e250622394824418820c2),(333,p 0x264a0e21061e394824418820c2),(333,p 0x264a0e21061e314824418820c2),(334,p 0x26420e21061e314824418820c2)] ?_
  decide +kernel

theorem step110128 : Forces 13 101 11 [1,4,0,10,0,2,6,0,0,7,9,3] [] Required := by
  refine splitGap ?_ step177040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177041⟩, True.intro⟩, step177042⟩, True.intro⟩, True.intro⟩, step177043⟩, step177044⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110129 : Forces 13 101 11 [1,4,0,0,10,2,6,0,0,7,9,3] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step110130 : Forces 13 101 11 [1,4,0,0,0,2,6,10,0,7,9,3] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step110131 : Forces 13 101 11 [1,4,0,0,0,2,6,0,10,7,9,3] [] Required := by
  refine priced 9999 [(1333,p 0x54941c4a0c3cf24418820c2),(667,p 0x42103c91c318818c2)] ?_
  decide +kernel

theorem step57860 : Forces 13 101 10 [1,4,0,0,0,2,6,0,0,7,9,3] [] Required := by
  refine splitGap ?_ step110126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110127⟩, step110128⟩, step110129⟩, True.intro⟩, True.intro⟩, step110130⟩, step110131⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26468 : Forces 13 101 9 [1,4,0,0,0,2,6,0,0,7,0,3] [] Required := by
  refine splitGap ?_ step57854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57855⟩, step57856⟩, step57857⟩, True.intro⟩, True.intro⟩, step57858⟩, step57859⟩, True.intro⟩, step57860⟩, True.intro⟩
  decide +kernel

theorem step12032 : Forces 13 101 8 [1,4,0,0,0,2,6,0,0,7,0,3] [] Required := by
  refine advance 5 7 ?_ step26468
  decide +kernel

theorem step57861 : Forces 13 101 10 [1,4,0,0,0,2,6,0,0,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step57862 : Forces 13 101 10 [1,4,9,0,0,2,6,0,0,0,7,3] [] Required := by
  refine priced 2 [(1,p 0x55321081a2108),(1,p 0x154c84202108)] ?_
  decide +kernel

theorem step177045 : Forces 13 101 12 [1,4,0,9,0,2,6,0,0,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step177046 : Forces 13 101 12 [1,4,11,9,0,2,6,0,0,0,7,3] [] Required := by
  refine priced 5 [(1,p 0x32ba6420e21061e3148),(1,p 0x264210)] ?_
  decide +kernel

theorem step177047 : Forces 13 101 12 [1,4,0,9,11,2,6,0,0,0,7,3] [] Required := by
  refine priced 9998 [(769,p 0xcb29928389418420a2c418820c2),(769,p 0x6574c841c420c24418820c2),(1539,p 0xaa64210)] ?_
  decide +kernel

theorem step264962 : Forces 13 101 13 [1,4,0,9,0,2,6,11,0,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step264963 : Forces 13 101 13 [1,4,12,9,0,2,6,11,0,0,7,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step264964 : Forces 13 101 13 [1,4,0,9,12,2,6,11,0,0,7,3] [] Required := by
  refine priced 10006 [(417,p 0xcb2625031271893094944a483c718838c2),(1250,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step264965 : Forces 13 101 13 [1,4,0,9,0,2,6,11,12,0,7,3] [] Required := by
  refine priced 6 [(1,p 0x1931491e394824418820c2)] ?_
  decide +kernel

theorem step264966 : Forces 13 101 13 [1,4,0,9,0,2,6,11,0,12,7,3] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step177048 : Forces 13 101 12 [1,4,0,9,0,2,6,11,0,0,7,3] [] Required := by
  refine splitGap ?_ step264962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264963⟩, True.intro⟩, step264964⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264965⟩, step264966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177049 : Forces 13 101 12 [1,4,0,9,0,2,6,0,11,0,7,3] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step264967 : Forces 13 101 13 [1,4,0,9,0,2,6,0,0,11,7,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step264968 : Forces 13 101 13 [1,4,12,9,0,2,6,0,0,11,7,3] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step264969 : Forces 13 101 13 [1,4,0,9,12,2,6,0,0,11,7,3] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step264970 : Forces 13 101 13 [1,4,0,9,0,2,6,12,0,11,7,3] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step264971 : Forces 13 101 13 [1,4,0,9,0,2,6,0,12,11,7,3] [] Required := by
  refine priced 6 [(1,p 0x264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step177050 : Forces 13 101 12 [1,4,0,9,0,2,6,0,0,11,7,3] [] Required := by
  refine splitGap ?_ step264967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264968⟩, True.intro⟩, step264969⟩, True.intro⟩, True.intro⟩, step264970⟩, step264971⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110132 : Forces 13 101 11 [1,4,0,9,0,2,6,0,0,0,7,3] [] Required := by
  refine splitGap ?_ step177045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177046⟩, True.intro⟩, step177047⟩, True.intro⟩, True.intro⟩, step177048⟩, step177049⟩, step177050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57863 : Forces 13 101 10 [1,4,0,9,0,2,6,0,0,0,7,3] [] Required := by
  refine advance 10 12 ?_ step110132
  decide +kernel

theorem step57864 : Forces 13 101 10 [1,4,0,0,9,2,6,0,0,0,7,3] [] Required := by
  refine priced 10000 [(3333,p 0x2a99084091c318818c2),(6667,p 0x154c84202108)] ?_
  decide +kernel

theorem step57865 : Forces 13 101 10 [1,4,0,0,0,2,6,9,0,0,7,3] [] Required := by
  refine priced 9 [(1,p 0x32c94940949c4a4c44f24418820c2),(1,p 0x2e4a523491c318818c2),(1,p 0x2108)] ?_
  decide +kernel

theorem step177051 : Forces 13 101 12 [1,4,0,0,0,2,6,0,9,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step177052 : Forces 13 101 12 [1,4,11,0,0,2,6,0,9,0,7,3] [] Required := by
  refine priced 10002 [(1429,p 0x193149264a0e25061e68841842082102),(1428,p 0x529421081a2108)] ?_
  decide +kernel

theorem step177053 : Forces 13 101 12 [1,4,0,11,0,2,6,0,9,0,7,3] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step264972 : Forces 13 101 13 [1,4,0,0,11,2,6,0,9,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step264973 : Forces 13 101 13 [1,4,12,0,11,2,6,0,9,0,7,3] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step264974 : Forces 13 101 13 [1,4,0,12,11,2,6,0,9,0,7,3] [] Required := by
  refine priced 10003 [(1429,p 0x64c5249928389418420a24418820c2),(1428,p 0xa52818c6)] ?_
  decide +kernel

theorem step264975 : Forces 13 101 13 [1,4,0,0,11,2,6,12,9,0,7,3] [] Required := by
  refine priced 9999 [(238,p 0x64c5246290314718a3133c718838c2),(714,p 0x19314914a40f24418820c2),(715,p 0x16a5091c318818c2)] ?_
  decide +kernel

theorem step264976 : Forces 13 101 13 [1,4,0,0,11,2,6,0,9,12,7,3] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step177054 : Forces 13 101 12 [1,4,0,0,11,2,6,0,9,0,7,3] [] Required := by
  refine splitGap ?_ step264972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264973⟩, step264974⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264975⟩, True.intro⟩, step264976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177055 : Forces 13 101 12 [1,4,0,0,0,2,6,11,9,0,7,3] [] Required := by
  refine priced 42 [(1,p 0x19314918a40c51c628c5533c718838c2),(2,p 0x64c524529044d24418820c2),(2,p 0x3262923cd24418820c2)] ?_
  decide +kernel

theorem step264977 : Forces 13 101 13 [1,4,0,0,0,2,6,0,9,11,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step354911 : Forces 13 101 14 [1,4,12,0,0,2,6,0,9,11,7,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062278a41852082902),(1,p 0x264a0e21061e68841842082102),(1,p 0x1321071a2908)] ?_
  decide +kernel

theorem step354912 : Forces 13 101 14 [1,4,12,13,0,2,6,0,9,11,7,3] [] Required := by
  refine collision 0 4 8 12 30 ?_
  decide +kernel

theorem step354913 : Forces 13 101 14 [1,4,12,0,13,2,6,0,9,11,7,3] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step354914 : Forces 13 101 14 [1,4,12,0,0,2,6,13,9,11,7,3] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step264978 : Forces 13 101 13 [1,4,12,0,0,2,6,0,9,11,7,3] [] Required := by
  refine splitGap ?_ step354911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354912⟩, step354913⟩, True.intro⟩, True.intro⟩, step354914⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264979 : Forces 13 101 13 [1,4,0,12,0,2,6,0,9,11,7,3] [] Required := by
  refine priced 6 [(1,p 0x264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step264980 : Forces 13 101 13 [1,4,0,0,12,2,6,0,9,11,7,3] [] Required := by
  refine collision 4 7 8 10 20 ?_
  decide +kernel

theorem step264981 : Forces 13 101 13 [1,4,0,0,0,2,6,12,9,11,7,3] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step177056 : Forces 13 101 12 [1,4,0,0,0,2,6,0,9,11,7,3] [] Required := by
  refine splitGap ?_ step264977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264978⟩, step264979⟩, step264980⟩, True.intro⟩, True.intro⟩, step264981⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110133 : Forces 13 101 11 [1,4,0,0,0,2,6,0,9,0,7,3] [] Required := by
  refine splitGap ?_ step177051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177052⟩, step177053⟩, step177054⟩, True.intro⟩, True.intro⟩, step177055⟩, True.intro⟩, step177056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57866 : Forces 13 101 10 [1,4,0,0,0,2,6,0,9,0,7,3] [] Required := by
  refine advance 10 12 ?_ step110133
  decide +kernel

theorem step177057 : Forces 13 101 12 [1,4,0,0,0,2,6,0,0,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step177058 : Forces 13 101 12 [1,4,11,0,0,2,6,0,0,9,7,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step264982 : Forces 13 101 13 [1,4,0,11,0,2,6,0,0,9,7,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step264983 : Forces 13 101 13 [1,4,12,11,0,2,6,0,0,9,7,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step264984 : Forces 13 101 13 [1,4,0,11,12,2,6,0,0,9,7,3] [] Required := by
  refine priced 4 [(1,p 0x174c841c420c24318818c2)] ?_
  decide +kernel

theorem step354915 : Forces 13 101 14 [1,4,0,11,0,2,6,12,0,9,7,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step354916 : Forces 13 101 14 [1,4,13,11,0,2,6,12,0,9,7,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step354917 : Forces 13 101 14 [1,4,0,11,13,2,6,12,0,9,7,3] [] Required := by
  refine priced 3 [(1,p 0x52521c318818c2)] ?_
  decide +kernel

theorem step406825 : Forces 13 101 15 [1,4,0,11,0,2,6,12,13,9,7,3] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step406826 : Forces 13 101 15 [1,4,14,11,0,2,6,12,13,9,7,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step406827 : Forces 13 101 15 [1,4,0,11,14,2,6,12,13,9,7,3] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step354918 : Forces 13 101 14 [1,4,0,11,0,2,6,12,13,9,7,3] [] Required := by
  refine splitGap ?_ step406825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406826⟩, True.intro⟩, step406827⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264985 : Forces 13 101 13 [1,4,0,11,0,2,6,12,0,9,7,3] [] Required := by
  refine splitGap ?_ step354915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354916⟩, True.intro⟩, step354917⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354918⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354919 : Forces 13 101 14 [1,4,0,11,0,2,6,0,12,9,7,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step354920 : Forces 13 101 14 [1,4,13,11,0,2,6,0,12,9,7,3] [] Required := by
  refine collision 1 4 8 11 28 ?_
  decide +kernel

theorem step354921 : Forces 13 101 14 [1,4,0,11,13,2,6,0,12,9,7,3] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step354922 : Forces 13 101 14 [1,4,0,11,0,2,6,13,12,9,7,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step264986 : Forces 13 101 13 [1,4,0,11,0,2,6,0,12,9,7,3] [] Required := by
  refine splitGap ?_ step354919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354920⟩, True.intro⟩, step354921⟩, True.intro⟩, True.intro⟩, step354922⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177059 : Forces 13 101 12 [1,4,0,11,0,2,6,0,0,9,7,3] [] Required := by
  refine splitGap ?_ step264982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264983⟩, True.intro⟩, step264984⟩, True.intro⟩, True.intro⟩, step264985⟩, step264986⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177060 : Forces 13 101 12 [1,4,0,0,11,2,6,0,0,9,7,3] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step177061 : Forces 13 101 12 [1,4,0,0,0,2,6,11,0,9,7,3] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step264987 : Forces 13 101 13 [1,4,0,0,0,2,6,0,11,9,7,3] [12] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step264988 : Forces 13 101 13 [1,4,12,0,0,2,6,0,11,9,7,3] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step354923 : Forces 13 101 14 [1,4,0,12,0,2,6,0,11,9,7,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step354924 : Forces 13 101 14 [1,4,13,12,0,2,6,0,11,9,7,3] [] Required := by
  refine collision 0 4 8 12 30 ?_
  decide +kernel

theorem step354925 : Forces 13 101 14 [1,4,0,12,13,2,6,0,11,9,7,3] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step354926 : Forces 13 101 14 [1,4,0,12,0,2,6,13,11,9,7,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step264989 : Forces 13 101 13 [1,4,0,12,0,2,6,0,11,9,7,3] [] Required := by
  refine splitGap ?_ step354923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354924⟩, True.intro⟩, step354925⟩, True.intro⟩, True.intro⟩, step354926⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264990 : Forces 13 101 13 [1,4,0,0,12,2,6,0,11,9,7,3] [] Required := by
  refine collision 4 7 8 10 20 ?_
  decide +kernel

theorem step264991 : Forces 13 101 13 [1,4,0,0,0,2,6,12,11,9,7,3] [] Required := by
  refine collision 5 8 8 10 20 ?_
  decide +kernel

theorem step177062 : Forces 13 101 12 [1,4,0,0,0,2,6,0,11,9,7,3] [] Required := by
  refine splitGap ?_ step264987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step264988⟩, step264989⟩, step264990⟩, True.intro⟩, True.intro⟩, step264991⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110134 : Forces 13 101 11 [1,4,0,0,0,2,6,0,0,9,7,3] [] Required := by
  refine splitGap ?_ step177057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177058⟩, step177059⟩, step177060⟩, True.intro⟩, True.intro⟩, step177061⟩, step177062⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57867 : Forces 13 101 10 [1,4,0,0,0,2,6,0,0,9,7,3] [] Required := by
  refine advance 10 12 ?_ step110134
  decide +kernel

theorem step26469 : Forces 13 101 9 [1,4,0,0,0,2,6,0,0,0,7,3] [] Required := by
  refine splitGap ?_ step57861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57862⟩, step57863⟩, step57864⟩, True.intro⟩, True.intro⟩, step57865⟩, step57866⟩, step57867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12033 : Forces 13 101 8 [1,4,0,0,0,2,6,0,0,0,7,3] [] Required := by
  refine advance 5 7 ?_ step26469
  decide +kernel

theorem step5235 : Forces 13 101 7 [1,4,0,0,0,2,6,0,0,0,0,3] [] Required := by
  refine splitGap ?_ step12026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12027⟩, step12028⟩, step12029⟩, True.intro⟩, True.intro⟩, step12030⟩, step12031⟩, step12032⟩, step12033⟩, True.intro⟩
  decide +kernel

theorem step12034 : Forces 13 101 8 [1,4,0,0,0,2,0,6,0,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x1965931282649cc44f2c518828c2),(1,p 0x1965925282641cc3cd24418820c2),(1,p 0x1965325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step26470 : Forces 13 101 9 [1,4,7,0,0,2,0,6,0,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62278a41852082902),(1,p 0xcb2c92941320e61e68841842082102),(1,p 0xcb299294111ce61a2908)] ?_
  decide +kernel

theorem step26471 : Forces 13 101 9 [1,4,7,8,0,2,0,6,0,0,0,3] [] Required := by
  refine priced 9999 [(370,p 0x65964c4a0992730f18a40c51862883142),(371,p 0xcb2a94941120e61a3148),(740,p 0xcb2a92941120e61a2948),(371,p 0x32baa4a50447398314a),(370,p 0x32aa64a50447398314a),(371,p 0x32aa64a503c7398314a)] ?_
  decide +kernel

theorem step26472 : Forces 13 101 9 [1,4,7,0,8,2,0,6,0,0,0,3] [] Required := by
  refine priced 10005 [(667,p 0x65964c4a0a92730939488e41862083102),(133,p 0x1955325282239cc),(800,p 0x6554c94a039ce),(133,p 0x195494a439ce),(1267,p 0x325294)] ?_
  decide +kernel

theorem step26473 : Forces 13 101 9 [1,4,7,0,0,2,8,6,0,0,0,3] [] Required := by
  refine priced 9996 [(78,p 0x65964c4a0624e31262a89041882084102),(197,p 0x65954a4a04a4e25261e68841842082102),(784,p 0x65954a4a04a4e25261e58841842082102),(39,p 0x1965525281e58841842082102),(157,p 0x1965325281e58841842082102),(39,p 0x1965325281a58841842082102),(902,p 0x1965325281a2908),(157,p 0x195d325281a2908),(39,p 0x195d325281a2108)] ?_
  decide +kernel

theorem step57868 : Forces 13 101 10 [1,4,7,0,0,2,0,6,8,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62278a41852082902),(1,p 0x32c98a49320e61e68841842082102),(1,p 0xc98a5111ce61a2908)] ?_
  decide +kernel

theorem step57869 : Forces 13 101 10 [1,4,7,9,0,2,0,6,8,0,0,3] [] Required := by
  refine priced 9999 [(446,p 0x32c98a48c520992730f18a40c51862883142),(509,p 0xcb262922d482649cc3462902946),(637,p 0x32b94a49324e61a3148)] ?_
  decide +kernel

theorem step57870 : Forces 13 101 10 [1,4,7,0,9,2,0,6,8,0,0,3] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step57871 : Forces 13 101 10 [1,4,7,0,0,2,9,6,8,0,0,3] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step57872 : Forces 13 101 10 [1,4,7,0,0,2,0,6,8,9,0,3] [] Required := by
  refine priced 25 [(1,p 0x3262d4316918b41528e62668c41862083102),(2,p 0x19316a18b49320e61e68841842082102),(1,p 0xc96b50f1ce61a2108)] ?_
  decide +kernel

theorem step57873 : Forces 13 101 10 [1,4,7,0,0,2,0,6,8,0,9,3] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step26474 : Forces 13 101 9 [1,4,7,0,0,2,0,6,8,0,0,3] [] Required := by
  refine splitGap ?_ step57868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step57869⟩, step57870⟩, True.intro⟩, step57871⟩, True.intro⟩, True.intro⟩, step57872⟩, step57873⟩, True.intro⟩
  decide +kernel

theorem step57874 : Forces 13 101 10 [1,4,7,0,0,2,0,6,0,8,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step57875 : Forces 13 101 10 [1,4,7,9,0,2,0,6,0,8,0,3] [] Required := by
  refine priced 10004 [(159,p 0x3262d464c4a0a94731120a40e51862883142),(793,p 0x64c5a8a94941120e61a3148),(477,p 0x64c5a8a9494111ce61a3148),(317,p 0x64c5a8a9294111ce61a2948),(476,p 0x192d6a2a4a50447398314a),(318,p 0x192d6a264a50447398314a)] ?_
  decide +kernel

theorem step57876 : Forces 13 101 10 [1,4,7,0,9,2,0,6,0,8,0,3] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step57877 : Forces 13 101 10 [1,4,7,0,0,2,9,6,0,8,0,3] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step57878 : Forces 13 101 10 [1,4,7,0,0,2,0,6,9,8,0,3] [] Required := by
  refine priced 25 [(1,p 0x3262d4316918b41528e62668c41862083102),(2,p 0x19316a18b49320e61e68841842082102),(1,p 0xc96b50f1ce61a2108)] ?_
  decide +kernel

theorem step57879 : Forces 13 101 10 [1,4,7,0,0,2,0,6,0,8,9,3] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step26475 : Forces 13 101 9 [1,4,7,0,0,2,0,6,0,8,0,3] [] Required := by
  refine splitGap ?_ step57874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step57875⟩, step57876⟩, True.intro⟩, step57877⟩, True.intro⟩, step57878⟩, True.intro⟩, step57879⟩, True.intro⟩
  decide +kernel

theorem step26476 : Forces 13 101 9 [1,4,7,0,0,2,0,6,0,0,8,3] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step12035 : Forces 13 101 8 [1,4,7,0,0,2,0,6,0,0,0,3] [] Required := by
  refine splitGap ?_ step26470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26471⟩, step26472⟩, True.intro⟩, step26473⟩, True.intro⟩, step26474⟩, step26475⟩, step26476⟩, True.intro⟩
  decide +kernel

theorem step26477 : Forces 13 101 9 [1,4,0,7,0,2,0,6,0,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step26478 : Forces 13 101 9 [1,4,8,7,0,2,0,6,0,0,0,3] [] Required := by
  refine priced 9999 [(370,p 0x65964c4a0992730f18a40c51862883142),(371,p 0xcb2a94941120e61a3148),(740,p 0xcb2a92941120e61a2948),(371,p 0x32baa4a50447398314a),(370,p 0x32aa64a50447398314a),(371,p 0x32aa64a503c7398314a)] ?_
  decide +kernel

theorem step26479 : Forces 13 101 9 [1,4,0,7,8,2,0,6,0,0,0,3] [] Required := by
  refine priced 9997 [(649,p 0x65964c4a0a94730939441c83c618830c2),(130,p 0x65964a4a0890730839439c834618830c2)] ?_
  decide +kernel

theorem step26480 : Forces 13 101 9 [1,4,0,7,0,2,8,6,0,0,0,3] [] Required := by
  refine priced 9996 [(256,p 0x65964c4a0624e31262649483c718838c2),(577,p 0x6595ca4a04a4e25261e314824418820c2),(449,p 0x1965525281e314824418820c2),(897,p 0x2e5294)] ?_
  decide +kernel

theorem step26481 : Forces 13 101 9 [1,4,0,7,0,2,0,6,8,0,0,3] [] Required := by
  refine priced 84 [(3,p 0x659314918a41528e622414834618830c2),(1,p 0x659314918a41324e622394834618830c2),(5,p 0x659314914a41324e61e314824418820c2),(1,p 0x659314914a41120e61a314824418820c2)] ?_
  decide +kernel

theorem step57880 : Forces 13 101 10 [1,4,0,7,0,2,0,6,0,8,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step57881 : Forces 13 101 10 [1,4,9,7,0,2,0,6,0,8,0,3] [] Required := by
  refine priced 10004 [(159,p 0x3262d464c4a0a94731120a40e51862883142),(793,p 0x64c5a8a94941120e61a3148),(477,p 0x64c5a8a9494111ce61a3148),(317,p 0x64c5a8a9294111ce61a2948),(476,p 0x192d6a2a4a50447398314a),(318,p 0x192d6a264a50447398314a)] ?_
  decide +kernel

theorem step57882 : Forces 13 101 10 [1,4,0,7,9,2,0,6,0,8,0,3] [] Required := by
  refine priced 10001 [(149,p 0x3262d464c4a0c98730b39451c83c618830c2),(672,p 0x3262d464c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step57883 : Forces 13 101 10 [1,4,0,7,0,2,9,6,0,8,0,3] [] Required := by
  refine priced 10002 [(833,p 0x3262d464a4a04a4e252622394824418820c2),(417,p 0x19316a2a525025271e314824418820c2),(417,p 0xc98b51525281e314824418820c2)] ?_
  decide +kernel

theorem step57884 : Forces 13 101 10 [1,4,0,7,0,2,0,6,9,8,0,3] [] Required := by
  refine priced 10002 [(179,p 0x3262d4316918b41528e622414834618830c2),(178,p 0x3262d4316918b41524e622394834618830c2),(179,p 0x3262d4316918b41524e622394834418820c2),(714,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step110135 : Forces 13 101 11 [1,4,0,7,0,2,0,6,0,8,9,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110136 : Forces 13 101 11 [1,4,10,7,0,2,0,6,0,8,9,3] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step110137 : Forces 13 101 11 [1,4,0,7,10,2,0,6,0,8,9,3] [] Required := by
  refine collision 4 6 10 12 12 ?_
  decide +kernel

theorem step110138 : Forces 13 101 11 [1,4,0,7,0,2,10,6,0,8,9,3] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step110139 : Forces 13 101 11 [1,4,0,7,0,2,0,6,10,8,9,3] [] Required := by
  refine priced 42 [(2,p 0x1528e622414834618830c2),(2,p 0x1324e61e314824418820c2),(1,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step57885 : Forces 13 101 10 [1,4,0,7,0,2,0,6,0,8,9,3] [] Required := by
  refine splitGap ?_ step110135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110136⟩, True.intro⟩, step110137⟩, True.intro⟩, step110138⟩, True.intro⟩, step110139⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26482 : Forces 13 101 9 [1,4,0,7,0,2,0,6,0,8,0,3] [] Required := by
  refine splitGap ?_ step57880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57881⟩, True.intro⟩, step57882⟩, True.intro⟩, step57883⟩, True.intro⟩, step57884⟩, True.intro⟩, step57885⟩, True.intro⟩
  decide +kernel

theorem step57886 : Forces 13 101 10 [1,4,0,7,0,2,0,6,0,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step57887 : Forces 13 101 10 [1,4,9,7,0,2,0,6,0,0,8,3] [] Required := by
  refine priced 10003 [(385,p 0x1964c4a099273111ca40c51862883142),(384,p 0x32b92941120e61a3148),(1154,p 0x32a92941120e61a2948)] ?_
  decide +kernel

theorem step57888 : Forces 13 101 10 [1,4,0,7,9,2,0,6,0,0,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step57889 : Forces 13 101 10 [1,4,0,7,0,2,9,6,0,0,8,3] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step110140 : Forces 13 101 11 [1,4,0,7,0,2,0,6,9,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110141 : Forces 13 101 11 [1,4,10,7,0,2,0,6,9,0,8,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step110142 : Forces 13 101 11 [1,4,0,7,10,2,0,6,9,0,8,3] [] Required := by
  refine priced 5000 [(91,p 0xc98a48c520c98730a39449c83c618830c2),(318,p 0xc98a48c520992730839441c834618830c2)] ?_
  decide +kernel

theorem step110143 : Forces 13 101 11 [1,4,0,7,0,2,10,6,9,0,8,3] [] Required := by
  refine priced 4998 [(128,p 0xc98a48c520628e31462649483c718838c2),(513,p 0x1931491e314824418820c2)] ?_
  decide +kernel

theorem step110144 : Forces 13 101 11 [1,4,0,7,0,2,0,6,9,10,8,3] [] Required := by
  refine priced 42 [(2,p 0x1528e622414834618830c2),(2,p 0x1324e61e314824418820c2),(1,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step57890 : Forces 13 101 10 [1,4,0,7,0,2,0,6,9,0,8,3] [] Required := by
  refine splitGap ?_ step110140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110141⟩, True.intro⟩, step110142⟩, True.intro⟩, step110143⟩, True.intro⟩, True.intro⟩, step110144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110145 : Forces 13 101 11 [1,4,0,7,0,2,0,6,0,9,8,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step110146 : Forces 13 101 11 [1,4,10,7,0,2,0,6,0,9,8,3] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step110147 : Forces 13 101 11 [1,4,0,7,10,2,0,6,0,9,8,3] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step354927 : Forces 13 101 14 [1,4,0,7,0,2,10,6,0,9,8,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step354928 : Forces 13 101 14 [1,4,13,7,0,2,10,6,0,9,8,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step354929 : Forces 13 101 14 [1,4,0,7,13,2,10,6,0,9,8,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step354930 : Forces 13 101 14 [1,4,0,7,0,2,10,6,13,9,8,3] [] Required := by
  refine priced 10002 [(556,p 0x22394824418820c2),(555,p 0x1e394824418820c2),(556,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step264992 : Forces 13 101 13 [1,4,0,7,0,2,10,6,0,9,8,3] [] Required := by
  refine splitGap ?_ step354927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354928⟩, True.intro⟩, step354929⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354930⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177063 : Forces 13 101 12 [1,4,0,7,0,2,10,6,0,9,8,3] [] Required := by
  refine advance 5 7 ?_ step264992
  decide +kernel

theorem step110148 : Forces 13 101 11 [1,4,0,7,0,2,10,6,0,9,8,3] [] Required := by
  refine advance 10 12 ?_ step177063
  decide +kernel

theorem step110149 : Forces 13 101 11 [1,4,0,7,0,2,0,6,10,9,8,3] [] Required := by
  refine priced 42 [(2,p 0x1528e622414834618830c2),(2,p 0x1324e61e314824418820c2),(1,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step57891 : Forces 13 101 10 [1,4,0,7,0,2,0,6,0,9,8,3] [] Required := by
  refine splitGap ?_ step110145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110146⟩, True.intro⟩, step110147⟩, True.intro⟩, step110148⟩, True.intro⟩, step110149⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26483 : Forces 13 101 9 [1,4,0,7,0,2,0,6,0,0,8,3] [] Required := by
  refine splitGap ?_ step57886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57887⟩, True.intro⟩, step57888⟩, True.intro⟩, step57889⟩, True.intro⟩, step57890⟩, step57891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12036 : Forces 13 101 8 [1,4,0,7,0,2,0,6,0,0,0,3] [] Required := by
  refine splitGap ?_ step26477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26478⟩, True.intro⟩, step26479⟩, True.intro⟩, step26480⟩, True.intro⟩, step26481⟩, step26482⟩, step26483⟩, True.intro⟩
  decide +kernel

end Pure13L101
