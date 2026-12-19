import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step26533 : Forces 13 101 9 [1,4,0,0,0,2,7,0,6,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step26534 : Forces 13 101 9 [1,4,8,0,0,2,7,0,6,0,0,3] [] Required := by
  refine priced 10000 [(128,p 0x659314932520e29062678e41872083902),(641,p 0x65931492a4a0e25061e68841842082102),(257,p 0x6593149264a0e25061e68841842082102),(256,p 0x6593149264a0e21061e68841842082102),(1026,p 0x32529421081a2108)] ?_
  decide +kernel

theorem step26535 : Forces 13 101 9 [1,4,0,8,0,2,7,0,6,0,0,3] [] Required := by
  refine priced 9997 [(270,p 0x6593149325a0e29062641483c618830c2),(271,p 0x65931492a4a0e25061e394824418820c2),(810,p 0x6593149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step26536 : Forces 13 101 9 [1,4,0,0,8,2,7,0,6,0,0,3] [] Required := by
  refine priced 9997 [(328,p 0x659314932620e31061482933c718838c2),(218,p 0x659314932520e290612828f3c718838c2),(602,p 0x65529491084091c318818c2),(1147,p 0x325294)] ?_
  decide +kernel

theorem step26537 : Forces 13 101 9 [1,4,0,0,0,2,7,8,6,0,0,3] [] Required := by
  refine priced 9999 [(86,p 0x659314918a40c51c628c65344818840c2),(29,p 0x659314918a40c51c628c4d344818840c2),(86,p 0x659314918a40c51c628c4cf3c718838c2),(891,p 0xcb262923cd24418820c2),(431,p 0x32629434b1c318818c2)] ?_
  decide +kernel

theorem step26538 : Forces 13 101 9 [1,4,0,0,0,2,7,0,6,8,0,3] [] Required := by
  refine priced 10000 [(96,p 0x64c5a862d264c41c620c5513c718838c2),(962,p 0x64c5a862d254941c4a0c3cf24418820c2),(192,p 0x64c5a862d24c941c420c3cd24418820c2),(481,p 0x64c5a842103c91c318818c2)] ?_
  decide +kernel

theorem step110208 : Forces 13 101 11 [1,4,0,0,0,2,7,0,6,0,8,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step110209 : Forces 13 101 11 [1,4,10,0,0,2,7,0,6,0,8,3] [] Required := by
  refine priced 10002 [(1429,p 0x193149264a0e25061e68841842082102),(1428,p 0x529421081a2108)] ?_
  decide +kernel

theorem step110210 : Forces 13 101 11 [1,4,0,10,0,2,7,0,6,0,8,3] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step354972 : Forces 13 101 14 [1,4,0,0,10,2,7,0,6,0,8,3] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step406843 : Forces 13 101 15 [1,4,13,0,10,2,7,0,6,0,8,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step406844 : Forces 13 101 15 [1,4,13,14,10,2,7,0,6,0,8,3] [] Required := by
  refine priced 14 [(1,p 0xc98a49929071483094144208)] ?_
  decide +kernel

theorem step406845 : Forces 13 101 15 [1,4,13,0,10,2,7,14,6,0,8,3] [] Required := by
  refine priced 9994 [(545,p 0x64c5246290314718a30a51498e41872083102),(182,p 0x32629229481a2106)] ?_
  decide +kernel

theorem step433361 : Forces 13 101 16 [1,4,13,0,10,2,7,0,6,14,8,3] [15] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step433362 : Forces 13 101 16 [1,4,13,15,10,2,7,0,6,14,8,3] [] Required := by
  refine collision 3 5 9 12 25 ?_
  decide +kernel

theorem step433363 : Forces 13 101 16 [1,4,13,0,10,2,7,15,6,14,8,3] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step406846 : Forces 13 101 15 [1,4,13,0,10,2,7,0,6,14,8,3] [] Required := by
  refine splitGap ?_ step433361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433362⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433363⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354973 : Forces 13 101 14 [1,4,13,0,10,2,7,0,6,0,8,3] [] Required := by
  refine splitGap ?_ step406843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406844⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406845⟩, True.intro⟩, step406846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354974 : Forces 13 101 14 [1,4,0,13,10,2,7,0,6,0,8,3] [] Required := by
  refine priced 9996 [(400,p 0xc98a499310718830a4144a083c718838c2),(133,p 0xc98a4992d0714830941442083c718838c2),(2000,p 0xa52818c6)] ?_
  decide +kernel

theorem step354975 : Forces 13 101 14 [1,4,0,0,10,2,7,13,6,0,8,3] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step354976 : Forces 13 101 14 [1,4,0,0,10,2,7,0,6,13,8,3] [] Required := by
  refine collision 4 7 8 10 19 ?_
  decide +kernel

theorem step265050 : Forces 13 101 13 [1,4,0,0,10,2,7,0,6,0,8,3] [] Required := by
  refine splitGap ?_ step354972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354973⟩, step354974⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354975⟩, True.intro⟩, step354976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177111 : Forces 13 101 12 [1,4,0,0,10,2,7,0,6,0,8,3] [] Required := by
  refine advance 4 6 ?_ step265050
  decide +kernel

theorem step110211 : Forces 13 101 11 [1,4,0,0,10,2,7,0,6,0,8,3] [] Required := by
  refine advance 10 12 ?_ step177111
  decide +kernel

theorem step110212 : Forces 13 101 11 [1,4,0,0,0,2,7,10,6,0,8,3] [] Required := by
  refine priced 9998 [(172,p 0x19314918a40c51c628c5d33c618830c2),(29,p 0x19314918a40b51c528c4d124418820c2),(1121,p 0x3262923cd24418820c2),(287,p 0x3c91c318818c2)] ?_
  decide +kernel

theorem step110213 : Forces 13 101 11 [1,4,0,0,0,2,7,0,6,10,8,3] [] Required := by
  refine priced 9999 [(1333,p 0x54941c4a0c3cf24418820c2),(667,p 0x42103c91c318818c2)] ?_
  decide +kernel

theorem step57954 : Forces 13 101 10 [1,4,0,0,0,2,7,0,6,0,8,3] [] Required := by
  refine splitGap ?_ step110208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step110209⟩, step110210⟩, step110211⟩, True.intro⟩, True.intro⟩, step110212⟩, True.intro⟩, step110213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26539 : Forces 13 101 9 [1,4,0,0,0,2,7,0,6,0,8,3] [] Required := by
  refine advance 5 7 ?_ step57954
  decide +kernel

theorem step12046 : Forces 13 101 8 [1,4,0,0,0,2,7,0,6,0,0,3] [] Required := by
  refine splitGap ?_ step26533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26534⟩, step26535⟩, step26536⟩, True.intro⟩, True.intro⟩, step26537⟩, True.intro⟩, step26538⟩, step26539⟩, True.intro⟩
  decide +kernel

theorem step26540 : Forces 13 101 9 [1,4,0,0,0,2,0,7,6,0,0,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2629231482649cc44f2c518828c2),(1,p 0x65931492641cc3cd24418820c2),(1,p 0x19314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step26541 : Forces 13 101 9 [1,4,8,0,0,2,0,7,6,0,0,3] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step26542 : Forces 13 101 9 [1,4,0,8,0,2,0,7,6,0,0,3] [] Required := by
  refine priced 84 [(3,p 0x659314918a41528e622414834618830c2),(1,p 0x659314918a41324e622394834618830c2),(5,p 0x659314914a41324e61e314824418820c2),(1,p 0x659314914a41120e61a314824418820c2)] ?_
  decide +kernel

theorem step26543 : Forces 13 101 9 [1,4,0,0,8,2,0,7,6,0,0,3] [] Required := by
  refine priced 10000 [(714,p 0x659314918a41528e612728f34618830c2),(179,p 0x659314918a41324e610728d24318818c2),(238,p 0x3252941c318818c2)] ?_
  decide +kernel

theorem step26544 : Forces 13 101 9 [1,4,0,0,0,2,8,7,6,0,0,3] [] Required := by
  refine priced 9999 [(86,p 0x659314918a40c51c628c65344818840c2),(29,p 0x659314918a40c51c628c4d344818840c2),(86,p 0x659314918a40c51c628c4cf3c718838c2),(891,p 0xcb262923cd24418820c2),(431,p 0x32629434b1c318818c2)] ?_
  decide +kernel

theorem step26545 : Forces 13 101 9 [1,4,0,0,0,2,0,7,6,8,0,3] [] Required := by
  refine priced 42 [(2,p 0x64c5a862d231682a51cc4cd34618830c2),(1,p 0x64c5a862d231682649cc44d24418820c2),(2,p 0x3262d431692641cc3cd24418820c2)] ?_
  decide +kernel

theorem step57955 : Forces 13 101 10 [1,4,0,0,0,2,0,7,6,0,8,3] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step57956 : Forces 13 101 10 [1,4,9,0,0,2,0,7,6,0,8,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step57957 : Forces 13 101 10 [1,4,0,9,0,2,0,7,6,0,8,3] [] Required := by
  refine priced 10003 [(556,p 0x19314918a41528e622394834618830c2),(555,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step57958 : Forces 13 101 10 [1,4,0,0,9,2,0,7,6,0,8,3] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step57959 : Forces 13 101 10 [1,4,0,0,0,2,9,7,6,0,8,3] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step57960 : Forces 13 101 10 [1,4,0,0,0,2,0,7,6,9,8,3] [] Required := by
  refine priced 99 [(12,p 0x2641cc3cd24418820c2),(3,p 0x2241cc3cd1c318818c2),(6,p 0x1e39cc34d1c318818c2)] ?_
  decide +kernel

theorem step26546 : Forces 13 101 9 [1,4,0,0,0,2,0,7,6,0,8,3] [] Required := by
  refine splitGap ?_ step57955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57956⟩, step57957⟩, step57958⟩, True.intro⟩, step57959⟩, True.intro⟩, True.intro⟩, step57960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12047 : Forces 13 101 8 [1,4,0,0,0,2,0,7,6,0,0,3] [] Required := by
  refine splitGap ?_ step26540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26541⟩, step26542⟩, step26543⟩, True.intro⟩, step26544⟩, True.intro⟩, True.intro⟩, step26545⟩, step26546⟩, True.intro⟩
  decide +kernel

theorem step26547 : Forces 13 101 9 [1,4,0,0,0,2,0,0,6,7,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b50c5a4ca649cc44f2c518828c2),(1,p 0xc98b50c5a49a641cc3cd24418820c2),(1,p 0x64c5a89a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step26548 : Forces 13 101 9 [1,4,8,0,0,2,0,0,6,7,0,3] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step26549 : Forces 13 101 9 [1,4,0,8,0,2,0,0,6,7,0,3] [] Required := by
  refine priced 10002 [(417,p 0x64c5a862d265528e622394834618830c2),(416,p 0x64c5a862d255324e61e394824418820c2),(417,p 0x64c5a862d255120e61e314824418820c2)] ?_
  decide +kernel

theorem step26550 : Forces 13 101 9 [1,4,0,0,8,2,0,0,6,7,0,3] [] Required := by
  refine priced 9997 [(65,p 0x64c5a862d265528e614728f3c618830c2),(519,p 0x64c5a862d265524e612728f34618830c2),(390,p 0x64c5a862d25511ce60e728d1c318818c2),(65,p 0x64c5a862d25511ce60e728b1c318818c2),(519,p 0x64c5a85ad24cf1ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step26551 : Forces 13 101 9 [1,4,0,0,0,2,8,0,6,7,0,3] [] Required := by
  refine priced 10000 [(96,p 0x64c5a862d264c41c620c5513c718838c2),(962,p 0x64c5a862d254941c4a0c3cf24418820c2),(192,p 0x64c5a862d24c941c420c3cd24418820c2),(481,p 0x64c5a842103c91c318818c2)] ?_
  decide +kernel

theorem step26552 : Forces 13 101 9 [1,4,0,0,0,2,0,8,6,7,0,3] [] Required := by
  refine priced 42 [(2,p 0x64c5a862d231682a51cc4cd34618830c2),(1,p 0x64c5a862d231682649cc44d24418820c2),(2,p 0x3262d431692641cc3cd24418820c2)] ?_
  decide +kernel

theorem step26553 : Forces 13 101 9 [1,4,0,0,0,2,0,0,6,7,8,3] [] Required := by
  refine priced 10000 [(270,p 0xca649cc3cd24418820c2),(541,p 0xaa641cc3cd24418820c2),(540,p 0xaa239cc3cd24318818c2),(541,p 0x9a239cc3cd24318818c2),(270,p 0x99e39cc3491c318818c2)] ?_
  decide +kernel

theorem step12048 : Forces 13 101 8 [1,4,0,0,0,2,0,0,6,7,0,3] [] Required := by
  refine splitGap ?_ step26547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26548⟩, step26549⟩, step26550⟩, True.intro⟩, step26551⟩, step26552⟩, True.intro⟩, True.intro⟩, step26553⟩, True.intro⟩
  decide +kernel

theorem step26554 : Forces 13 101 9 [1,4,0,0,0,2,0,0,6,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step57961 : Forces 13 101 10 [1,4,8,0,0,2,0,0,6,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step57962 : Forces 13 101 10 [1,4,8,9,0,2,0,0,6,0,7,3] [] Required := by
  refine priced 7 [(1,p 0x64c524aa649cc3c62903146)] ?_
  decide +kernel

theorem step57963 : Forces 13 101 10 [1,4,8,0,9,2,0,0,6,0,7,3] [] Required := by
  refine priced 10000 [(625,p 0x19314932992730839468c41862083102),(937,p 0x16a5113c73982108),(1563,p 0x14a5113c73982108),(937,p 0xa5284210)] ?_
  decide +kernel

theorem step57964 : Forces 13 101 10 [1,4,8,0,0,2,9,0,6,0,7,3] [] Required := by
  refine priced 2 [(1,p 0x529421081a2108),(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step177112 : Forces 13 101 12 [1,4,8,0,0,2,0,9,6,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step406847 : Forces 13 101 15 [1,4,8,11,0,2,0,9,6,0,7,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step406848 : Forces 13 101 15 [1,4,8,11,14,2,0,9,6,0,7,3] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step406849 : Forces 13 101 15 [1,4,8,11,0,2,14,9,6,0,7,3] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step406850 : Forces 13 101 15 [1,4,8,11,0,2,0,9,6,14,7,3] [] Required := by
  refine collision 0 4 9 12 24 ?_
  decide +kernel

theorem step354977 : Forces 13 101 14 [1,4,8,11,0,2,0,9,6,0,7,3] [] Required := by
  refine splitGap ?_ step406847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406848⟩, True.intro⟩, step406849⟩, True.intro⟩, True.intro⟩, step406850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265051 : Forces 13 101 13 [1,4,8,11,0,2,0,9,6,0,7,3] [] Required := by
  refine advance 0 3 ?_ step354977
  decide +kernel

theorem step177113 : Forces 13 101 12 [1,4,8,11,0,2,0,9,6,0,7,3] [] Required := by
  refine advance 1 3 ?_ step265051
  decide +kernel

theorem step177114 : Forces 13 101 12 [1,4,8,0,11,2,0,9,6,0,7,3] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step177115 : Forces 13 101 12 [1,4,8,0,0,2,11,9,6,0,7,3] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step177116 : Forces 13 101 12 [1,4,8,0,0,2,0,9,6,11,7,3] [] Required := by
  refine priced 10002 [(1429,p 0x1120e61e68841842082102),(1428,p 0xf1ce61a2108)] ?_
  decide +kernel

theorem step110214 : Forces 13 101 11 [1,4,8,0,0,2,0,9,6,0,7,3] [] Required := by
  refine splitGap ?_ step177112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177113⟩, step177114⟩, True.intro⟩, step177115⟩, True.intro⟩, True.intro⟩, step177116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57965 : Forces 13 101 10 [1,4,8,0,0,2,0,9,6,0,7,3] [] Required := by
  refine advance 10 12 ?_ step110214
  decide +kernel

theorem step57966 : Forces 13 101 10 [1,4,8,0,0,2,0,0,6,9,7,3] [] Required := by
  refine priced 10000 [(714,p 0x55120e61a68841842082102),(715,p 0x133c73986922106),(2857,p 0x44f1ce61a2108)] ?_
  decide +kernel

theorem step26555 : Forces 13 101 9 [1,4,8,0,0,2,0,0,6,0,7,3] [] Required := by
  refine splitGap ?_ step57961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step57962⟩, step57963⟩, True.intro⟩, step57964⟩, step57965⟩, True.intro⟩, step57966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57967 : Forces 13 101 10 [1,4,0,8,0,2,0,0,6,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step57968 : Forces 13 101 10 [1,4,9,8,0,2,0,0,6,0,7,3] [] Required := by
  refine priced 7 [(1,p 0x64c524aa649cc3c62903146)] ?_
  decide +kernel

theorem step265052 : Forces 13 101 13 [1,4,0,8,9,2,0,0,6,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step265053 : Forces 13 101 13 [1,4,12,8,9,2,0,0,6,0,7,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step265054 : Forces 13 101 13 [1,4,0,8,9,2,12,0,6,0,7,3] [] Required := by
  refine priced 9997 [(500,p 0xc98a4992907148309414420834618830c2),(333,p 0x64c524b928389418420a34618830c2)] ?_
  decide +kernel

theorem step265055 : Forces 13 101 13 [1,4,0,8,9,2,0,12,6,0,7,3] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520992730939439c834618830c2),(1667,p 0xa52839ce)] ?_
  decide +kernel

theorem step265056 : Forces 13 101 13 [1,4,0,8,9,2,0,0,6,12,7,3] [] Required := by
  refine collision 3 6 9 11 19 ?_
  decide +kernel

theorem step177117 : Forces 13 101 12 [1,4,0,8,9,2,0,0,6,0,7,3] [] Required := by
  refine splitGap ?_ step265052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265053⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265054⟩, step265055⟩, True.intro⟩, step265056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110215 : Forces 13 101 11 [1,4,0,8,9,2,0,0,6,0,7,3] [] Required := by
  refine advance 4 6 ?_ step177117
  decide +kernel

theorem step57969 : Forces 13 101 10 [1,4,0,8,9,2,0,0,6,0,7,3] [] Required := by
  refine advance 10 12 ?_ step110215
  decide +kernel

theorem step57970 : Forces 13 101 10 [1,4,0,8,0,2,9,0,6,0,7,3] [] Required := by
  refine priced 13 [(1,p 0x1931492a4a0e25061e39482c418820c2),(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step177118 : Forces 13 101 12 [1,4,0,8,0,2,0,9,6,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177119 : Forces 13 101 12 [1,4,11,8,0,2,0,9,6,0,7,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step177120 : Forces 13 101 12 [1,4,0,8,11,2,0,9,6,0,7,3] [] Required := by
  refine priced 9999 [(667,p 0xc98a48c520a94730939441c834618830c2),(166,p 0x64c52462904c939841ca34618830c2)] ?_
  decide +kernel

theorem step177121 : Forces 13 101 12 [1,4,0,8,0,2,11,9,6,0,7,3] [] Required := by
  refine priced 9997 [(270,p 0xc98a48c520528e29462649483c618830c2),(901,p 0x32629229481e314824418820c2),(180,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step177122 : Forces 13 101 12 [1,4,0,8,0,2,0,9,6,11,7,3] [] Required := by
  refine priced 7 [(1,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step110216 : Forces 13 101 11 [1,4,0,8,0,2,0,9,6,0,7,3] [] Required := by
  refine splitGap ?_ step177118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177119⟩, True.intro⟩, step177120⟩, True.intro⟩, step177121⟩, True.intro⟩, True.intro⟩, step177122⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57971 : Forces 13 101 10 [1,4,0,8,0,2,0,9,6,0,7,3] [] Required := by
  refine advance 10 12 ?_ step110216
  decide +kernel

theorem step177123 : Forces 13 101 12 [1,4,0,8,0,2,0,0,6,9,7,3] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step177124 : Forces 13 101 12 [1,4,11,8,0,2,0,0,6,9,7,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step177125 : Forces 13 101 12 [1,4,0,8,11,2,0,0,6,9,7,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step177126 : Forces 13 101 12 [1,4,0,8,0,2,11,0,6,9,7,3] [] Required := by
  refine priced 16 [(1,p 0x2a4a0e25061e394824418820c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x26420e21061e314824318818c2)] ?_
  decide +kernel

theorem step177127 : Forces 13 101 12 [1,4,0,8,0,2,0,11,6,9,7,3] [] Required := by
  refine priced 7 [(1,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step110217 : Forces 13 101 11 [1,4,0,8,0,2,0,0,6,9,7,3] [] Required := by
  refine splitGap ?_ step177123 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177124⟩, True.intro⟩, step177125⟩, True.intro⟩, step177126⟩, step177127⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57972 : Forces 13 101 10 [1,4,0,8,0,2,0,0,6,9,7,3] [] Required := by
  refine advance 10 12 ?_ step110217
  decide +kernel

theorem step26556 : Forces 13 101 9 [1,4,0,8,0,2,0,0,6,0,7,3] [] Required := by
  refine splitGap ?_ step57967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57968⟩, True.intro⟩, step57969⟩, True.intro⟩, step57970⟩, step57971⟩, True.intro⟩, step57972⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26557 : Forces 13 101 9 [1,4,0,0,8,2,0,0,6,0,7,3] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step26558 : Forces 13 101 9 [1,4,0,0,0,2,8,0,6,0,7,3] [] Required := by
  refine collision 5 7 10 12 10 ?_
  decide +kernel

theorem step57973 : Forces 13 101 10 [1,4,0,0,0,2,0,8,6,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step57974 : Forces 13 101 10 [1,4,9,0,0,2,0,8,6,0,7,3] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step177128 : Forces 13 101 12 [1,4,0,9,0,2,0,8,6,0,7,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step265057 : Forces 13 101 13 [1,4,11,9,0,2,0,8,6,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step265058 : Forces 13 101 13 [1,4,11,9,12,2,0,8,6,0,7,3] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step265059 : Forces 13 101 13 [1,4,11,9,0,2,12,8,6,0,7,3] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step265060 : Forces 13 101 13 [1,4,11,9,0,2,0,8,6,12,7,3] [] Required := by
  refine collision 0 4 8 11 25 ?_
  decide +kernel

theorem step177129 : Forces 13 101 12 [1,4,11,9,0,2,0,8,6,0,7,3] [] Required := by
  refine splitGap ?_ step265057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step265058⟩, True.intro⟩, step265059⟩, True.intro⟩, True.intro⟩, step265060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177130 : Forces 13 101 12 [1,4,0,9,11,2,0,8,6,0,7,3] [] Required := by
  refine priced 9999 [(667,p 0xc98a48c520a94730939441c834618830c2),(166,p 0x64c52462904c939841ca34618830c2)] ?_
  decide +kernel

theorem step177131 : Forces 13 101 12 [1,4,0,9,0,2,11,8,6,0,7,3] [] Required := by
  refine priced 9997 [(270,p 0xc98a48c520528e29462649483c618830c2),(901,p 0x32629229481e314824418820c2),(180,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step177132 : Forces 13 101 12 [1,4,0,9,0,2,0,8,6,11,7,3] [] Required := by
  refine priced 7 [(1,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step110218 : Forces 13 101 11 [1,4,0,9,0,2,0,8,6,0,7,3] [] Required := by
  refine splitGap ?_ step177128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step177129⟩, True.intro⟩, step177130⟩, True.intro⟩, step177131⟩, True.intro⟩, True.intro⟩, step177132⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57975 : Forces 13 101 10 [1,4,0,9,0,2,0,8,6,0,7,3] [] Required := by
  refine advance 10 12 ?_ step110218
  decide +kernel

theorem step265061 : Forces 13 101 13 [1,4,0,0,9,2,0,8,6,0,7,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step354978 : Forces 13 101 14 [1,4,12,0,9,2,0,8,6,0,7,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step354979 : Forces 13 101 14 [1,4,12,13,9,2,0,8,6,0,7,3] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step354980 : Forces 13 101 14 [1,4,12,0,9,2,13,8,6,0,7,3] [] Required := by
  refine priced 13 [(1,p 0x326292314816a38a51878c41862083102),(1,p 0x5294)] ?_
  decide +kernel

theorem step433364 : Forces 13 101 16 [1,4,12,0,9,2,0,8,6,13,7,3] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step433365 : Forces 13 101 16 [1,4,12,15,9,2,0,8,6,13,7,3] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step433366 : Forces 13 101 16 [1,4,12,0,9,2,15,8,6,13,7,3] [] Required := by
  refine collision 6 8 9 12 23 ?_
  decide +kernel

theorem step406851 : Forces 13 101 15 [1,4,12,0,9,2,0,8,6,13,7,3] [] Required := by
  refine splitGap ?_ step433364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step433365⟩, True.intro⟩, True.intro⟩, step433366⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step354981 : Forces 13 101 14 [1,4,12,0,9,2,0,8,6,13,7,3] [] Required := by
  refine advance 7 9 ?_ step406851
  decide +kernel

theorem step265062 : Forces 13 101 13 [1,4,12,0,9,2,0,8,6,0,7,3] [] Required := by
  refine splitGap ?_ step354978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354979⟩, True.intro⟩, True.intro⟩, step354980⟩, True.intro⟩, True.intro⟩, step354981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step265063 : Forces 13 101 13 [1,4,0,12,9,2,0,8,6,0,7,3] [] Required := by
  refine priced 9997 [(625,p 0xc98a48c520a94730939441c834618830c2),(208,p 0xc98a48c520992730839439c834618830c2)] ?_
  decide +kernel

theorem step265064 : Forces 13 101 13 [1,4,0,0,9,2,12,8,6,0,7,3] [] Required := by
  refine collision 5 7 7 9 14 ?_
  decide +kernel

theorem step354982 : Forces 13 101 14 [1,4,0,0,9,2,0,8,6,12,7,3] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step354983 : Forces 13 101 14 [1,4,13,0,9,2,0,8,6,12,7,3] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step354984 : Forces 13 101 14 [1,4,0,13,9,2,0,8,6,12,7,3] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step354985 : Forces 13 101 14 [1,4,0,0,9,2,13,8,6,12,7,3] [] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step265065 : Forces 13 101 13 [1,4,0,0,9,2,0,8,6,12,7,3] [] Required := by
  refine splitGap ?_ step354982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step354983⟩, step354984⟩, True.intro⟩, True.intro⟩, step354985⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177133 : Forces 13 101 12 [1,4,0,0,9,2,0,8,6,0,7,3] [] Required := by
  refine splitGap ?_ step265061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step265062⟩, step265063⟩, True.intro⟩, True.intro⟩, step265064⟩, True.intro⟩, True.intro⟩, step265065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step110219 : Forces 13 101 11 [1,4,0,0,9,2,0,8,6,0,7,3] [] Required := by
  refine advance 4 6 ?_ step177133
  decide +kernel

theorem step57976 : Forces 13 101 10 [1,4,0,0,9,2,0,8,6,0,7,3] [] Required := by
  refine advance 10 12 ?_ step110219
  decide +kernel

theorem step57977 : Forces 13 101 10 [1,4,0,0,0,2,9,8,6,0,7,3] [] Required := by
  refine priced 9 [(1,p 0x64c524529044f24418820c2),(1,p 0x5a943491c318818c2),(1,p 0x2108)] ?_
  decide +kernel

theorem step57978 : Forces 13 101 10 [1,4,0,0,0,2,0,8,6,9,7,3] [] Required := by
  refine priced 99 [(12,p 0x2641cc3cd24418820c2),(3,p 0x2241cc3cd1c318818c2),(6,p 0x1e39cc34d1c318818c2)] ?_
  decide +kernel

theorem step26559 : Forces 13 101 9 [1,4,0,0,0,2,0,8,6,0,7,3] [] Required := by
  refine splitGap ?_ step57973 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57974⟩, step57975⟩, step57976⟩, True.intro⟩, step57977⟩, True.intro⟩, True.intro⟩, step57978⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26560 : Forces 13 101 9 [1,4,0,0,0,2,0,0,6,8,7,3] [] Required := by
  refine priced 9999 [(682,p 0xaa641cc3cd24418820c2),(227,p 0xaa241cc3cd24418820c2),(682,p 0xaa241cc3cd24318818c2),(227,p 0xaa239cc3cd24318818c2),(227,p 0x99e39cc34d24318818c2)] ?_
  decide +kernel

theorem step12049 : Forces 13 101 8 [1,4,0,0,0,2,0,0,6,0,7,3] [] Required := by
  refine splitGap ?_ step26554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26555⟩, step26556⟩, step26557⟩, True.intro⟩, step26558⟩, step26559⟩, True.intro⟩, step26560⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12050 : Forces 13 101 8 [1,4,0,0,0,2,0,0,0,6,0,3] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca649cc44f2c518828c2),(1,p 0x19316a329a641cc3cd24418820c2),(1,p 0x19316a269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step26561 : Forces 13 101 9 [1,4,7,0,0,2,0,0,0,6,0,3] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62278a41852082902),(1,p 0xc98b5194d320e61e68841842082102),(1,p 0xc98b5134d11ce61a2908)] ?_
  decide +kernel

theorem step26562 : Forces 13 101 9 [1,4,7,8,0,2,0,0,0,6,0,3] [] Required := by
  refine priced 9998 [(45,p 0x64c5a8cb2b96731320a40e51862883142),(128,p 0x64c5a8cb2b96731120a40c51862883142),(45,p 0x64c5a8cb2a9473111ca40c51862883142),(21,p 0x19316a32ca241cc4472903146),(12,p 0xc98b51965120e6223148),(145,p 0xc98b51965120e61e3148),(160,p 0xc98b51955120e61e3148),(780,p 0xc98b51755120e61e3148),(20,p 0xc98b5174d120e61e3148),(140,p 0xc98b51745120e61e3148),(66,p 0x3262d44d1448398314a),(140,p 0x3262d44d13c7398314a)] ?_
  decide +kernel

theorem step26563 : Forces 13 101 9 [1,4,7,0,8,2,0,0,0,6,0,3] [] Required := by
  refine priced 10000 [(508,p 0x64c5a8cb2a94730939478c41862083102),(170,p 0x64c5a8cae992730839478c41862083102),(339,p 0x3262d45533c73982108),(847,p 0x3262d44d13c73982108)] ?_
  decide +kernel

theorem step26564 : Forces 13 101 9 [1,4,7,0,0,2,8,0,0,6,0,3] [] Required := by
  refine priced 9998 [(193,p 0x64c5a8cb2520e29062678e41862083102),(801,p 0x64c5a8caa420e21061e68841842082102),(180,p 0x64c5a8aa6420e21061e68841842082102),(677,p 0x19316a2a99083884187922106),(55,p 0xc98b51521081e2108)] ?_
  decide +kernel

theorem step57979 : Forces 13 101 10 [1,4,7,0,0,2,0,8,0,6,0,3] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step57980 : Forces 13 101 10 [1,4,7,9,0,2,0,8,0,6,0,3] [] Required := by
  refine priced 10004 [(159,p 0x3262d464c4a0a94731120a40e51862883142),(793,p 0x64c5a8a94941120e61a3148),(477,p 0x64c5a8a9494111ce61a3148),(317,p 0x64c5a8a9294111ce61a2948),(476,p 0x192d6a2a4a50447398314a),(318,p 0x192d6a264a50447398314a)] ?_
  decide +kernel

theorem step57981 : Forces 13 101 10 [1,4,7,0,9,2,0,8,0,6,0,3] [] Required := by
  refine collision 1 3 4 6 11 ?_
  decide +kernel

theorem step57982 : Forces 13 101 10 [1,4,7,0,0,2,9,8,0,6,0,3] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step57983 : Forces 13 101 10 [1,4,7,0,0,2,0,8,9,6,0,3] [] Required := by
  refine priced 25 [(1,p 0x3262d4316918b41528e62668c41862083102),(2,p 0x19316a18b49320e61e68841842082102),(1,p 0xc96b50f1ce61a2108)] ?_
  decide +kernel

theorem step57984 : Forces 13 101 10 [1,4,7,0,0,2,0,8,0,6,9,3] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step26565 : Forces 13 101 9 [1,4,7,0,0,2,0,8,0,6,0,3] [] Required := by
  refine splitGap ?_ step57979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step57980⟩, step57981⟩, True.intro⟩, step57982⟩, True.intro⟩, step57983⟩, True.intro⟩, step57984⟩, True.intro⟩
  decide +kernel

theorem step26566 : Forces 13 101 9 [1,4,7,0,0,2,0,0,8,6,0,3] [] Required := by
  refine priced 33 [(1,p 0x64c5a862d265528e62278c41862083102),(2,p 0x64c5a862d255324e61e68a41842082102),(3,p 0xc98b5133c73986922106),(1,p 0x16b5913c7398314a)] ?_
  decide +kernel

theorem step26567 : Forces 13 101 9 [1,4,7,0,0,2,0,0,0,6,8,3] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step12051 : Forces 13 101 8 [1,4,7,0,0,2,0,0,0,6,0,3] [] Required := by
  refine splitGap ?_ step26561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step26562⟩, step26563⟩, True.intro⟩, step26564⟩, step26565⟩, step26566⟩, True.intro⟩, step26567⟩, True.intro⟩
  decide +kernel

end Pure13L101
