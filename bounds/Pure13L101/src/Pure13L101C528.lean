import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step13532 : Forces 13 101 8 [1,3,0,0,6,0,5,0,0,0,2,0] [7] Required := by
  refine priced 18 [(1,p 0x32631665964941c990628f2c518828c2),(1,p 0x3263166594c941c88e628d24418820c2),(1,p 0x3263166534c841c78c628b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step13533 : Forces 13 101 8 [1,3,7,0,6,0,5,0,0,0,2,0] [] Required := by
  refine priced 10000 [(294,p 0x19318b32cb2520e4c931478c41852082902),(294,p 0x19318b32cae4a0e44831478a41852082902),(294,p 0x19318b32cae4a0e44831468a41852082902),(589,p 0x19318b32aa6420e3c73142908),(3823,p 0x6318)] ?_
  decide +kernel

theorem step13534 : Forces 13 101 8 [1,3,0,7,6,0,5,0,0,0,2,0] [] Required := by
  refine priced 10000 [(294,p 0x19318b32cb2520e4c9314398834518828c2),(294,p 0x19318b32cae4a0e44831439882c518828c2),(294,p 0x19318b32cae4a0e44831431882c518828c2),(589,p 0xc98c59955321071e398a1c318818c2),(3823,p 0x6318)] ?_
  decide +kernel

theorem step13535 : Forces 13 101 8 [1,3,0,0,6,7,5,0,0,0,2,0] [] Required := by
  refine priced 10000 [(294,p 0x19318b32cb2520e250612828f34518828c2),(294,p 0x19318b32cae4a0e210610828f2c518828c2),(294,p 0x19318b32cae4a0e210610828d2c518828c2),(589,p 0x64c62ccaa990838b1c318818c2),(3823,p 0x6318)] ?_
  decide +kernel

theorem step13536 : Forces 13 101 8 [1,3,0,0,6,0,5,7,0,0,2,0] [] Required := by
  refine priced 10000 [(833,p 0x19318b32c98940949c990628f2c518828c2),(834,p 0xc98c5994c94a078c628b1c318818c2),(3333,p 0x6318)] ?_
  decide +kernel

theorem step13537 : Forces 13 101 8 [1,3,0,0,6,0,5,0,7,0,2,0] [] Required := by
  refine priced 10000 [(294,p 0x19318b32629264a41c992628f34518828c2),(294,p 0x19318b3262925c941c890628f2c518828c2),(294,p 0x19318b3262925c941c890628d2c518828c2),(589,p 0x19318b3252924c841c78e628b1c318818c2),(3823,p 0x6318)] ?_
  decide +kernel

theorem step13538 : Forces 13 101 8 [1,3,0,0,6,0,5,0,0,7,2,0] [] Required := by
  refine priced 10000 [(294,p 0x19318b18c51964a41c992628f34518828c2),(294,p 0x19318b18c5195c941c890628f2c518828c2),(294,p 0x19318b18c5195c941c890628d2c518828c2),(589,p 0x19318b18c5154c841c78e628b1c318818c2),(3823,p 0x6318)] ?_
  decide +kernel

theorem step29438 : Forces 13 101 9 [1,3,0,0,6,0,5,0,0,0,2,7] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step29439 : Forces 13 101 9 [1,3,8,0,6,0,5,0,0,0,2,7] [] Required := by
  refine priced 5 [(1,p 0x32ba64a0e44731458841842082102)] ?_
  decide +kernel

theorem step29440 : Forces 13 101 9 [1,3,0,8,6,0,5,0,0,0,2,7] [] Required := by
  refine priced 9999 [(357,p 0x32cb24a0e4c831439882c518828c2),(714,p 0x32cae4a0e44831439882c518828c2),(358,p 0x329a2420e3c631418c6)] ?_
  decide +kernel

theorem step29441 : Forces 13 101 9 [1,3,0,0,6,8,5,0,0,0,2,7] [] Required := by
  refine priced 10008 [(103,p 0x32cb2620e31061682933c718838c2),(564,p 0x32cae4a0e250610828f34518828c2),(51,p 0xcae990838d24318818c2),(872,p 0xcaa990838b1c318818c2),(51,p 0x4a52)] ?_
  decide +kernel

theorem step29442 : Forces 13 101 9 [1,3,0,0,6,0,5,8,0,0,2,7] [] Required := by
  refine priced 9999 [(833,p 0x32c96940a49c990628f2c518828c2),(834,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step115522 : Forces 13 101 11 [1,3,0,0,6,0,5,0,8,0,2,7] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step183471 : Forces 13 101 12 [1,3,10,0,6,0,5,0,8,0,2,7] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step183472 : Forces 13 101 12 [1,3,10,11,6,0,5,0,8,0,2,7] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step271227 : Forces 13 101 13 [1,3,10,0,6,11,5,0,8,0,2,7] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step271228 : Forces 13 101 13 [1,3,10,12,6,11,5,0,8,0,2,7] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step271229 : Forces 13 101 13 [1,3,10,0,6,11,5,12,8,0,2,7] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step271230 : Forces 13 101 13 [1,3,10,0,6,11,5,0,8,12,2,7] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step183473 : Forces 13 101 12 [1,3,10,0,6,11,5,0,8,0,2,7] [] Required := by
  refine splitGap ?_ step271227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step271228⟩, True.intro⟩, True.intro⟩, True.intro⟩, step271229⟩, True.intro⟩, step271230⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183474 : Forces 13 101 12 [1,3,10,0,6,0,5,11,8,0,2,7] [] Required := by
  refine priced 10 [(1,p 0xc98a48b5205a8e4c931478a41852082902)] ?_
  decide +kernel

theorem step183475 : Forces 13 101 12 [1,3,10,0,6,0,5,0,8,11,2,7] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step115523 : Forces 13 101 11 [1,3,10,0,6,0,5,0,8,0,2,7] [] Required := by
  refine splitGap ?_ step183471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183472⟩, True.intro⟩, step183473⟩, True.intro⟩, step183474⟩, True.intro⟩, step183475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115524 : Forces 13 101 11 [1,3,0,10,6,0,5,0,8,0,2,7] [] Required := by
  refine priced 16 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x1931492a4a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step183476 : Forces 13 101 12 [1,3,0,0,6,10,5,0,8,0,2,7] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step183477 : Forces 13 101 12 [1,3,11,0,6,10,5,0,8,0,2,7] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step183478 : Forces 13 101 12 [1,3,0,11,6,10,5,0,8,0,2,7] [] Required := by
  refine priced 4998 [(128,p 0xc98a499310716830a4144a083c718838c2),(513,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step183479 : Forces 13 101 12 [1,3,0,0,6,10,5,11,8,0,2,7] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step183480 : Forces 13 101 12 [1,3,0,0,6,10,5,0,8,11,2,7] [] Required := by
  refine collision 4 7 8 11 21 ?_
  decide +kernel

theorem step115525 : Forces 13 101 11 [1,3,0,0,6,10,5,0,8,0,2,7] [] Required := by
  refine splitGap ?_ step183476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183477⟩, step183478⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183479⟩, True.intro⟩, step183480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115526 : Forces 13 101 11 [1,3,0,0,6,0,5,10,8,0,2,7] [] Required := by
  refine priced 21 [(1,p 0x19314918a40b51c992628f34518828c2),(1,p 0x19314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step115527 : Forces 13 101 11 [1,3,0,0,6,0,5,0,8,10,2,7] [] Required := by
  refine priced 10002 [(370,p 0x64b41c890628f2c518828c2),(371,p 0x5c941c88e628f2c518828c2),(1111,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step62643 : Forces 13 101 10 [1,3,0,0,6,0,5,0,8,0,2,7] [] Required := by
  refine splitGap ?_ step115522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115523⟩, step115524⟩, True.intro⟩, step115525⟩, True.intro⟩, step115526⟩, True.intro⟩, step115527⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29443 : Forces 13 101 9 [1,3,0,0,6,0,5,0,8,0,2,7] [] Required := by
  refine advance 10 12 ?_ step62643
  decide +kernel

theorem step29444 : Forces 13 101 9 [1,3,0,0,6,0,5,0,0,8,2,7] [] Required := by
  refine priced 33 [(2,p 0x1964b41c890628f2c518828c2),(1,p 0x1744841c78e628b1c318818c2),(4,p 0x1544841c78c628b1c318818c2),(1,p 0x1084063182108),(2,p 0x2108)] ?_
  decide +kernel

theorem step13539 : Forces 13 101 8 [1,3,0,0,6,0,5,0,0,0,2,7] [] Required := by
  refine splitGap ?_ step29438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29439⟩, step29440⟩, True.intro⟩, step29441⟩, True.intro⟩, step29442⟩, step29443⟩, step29444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6393 : Forces 13 101 7 [1,3,0,0,6,0,5,0,0,0,2,0] [] Required := by
  refine splitGap ?_ step13532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13533⟩, step13534⟩, True.intro⟩, step13535⟩, True.intro⟩, step13536⟩, step13537⟩, step13538⟩, True.intro⟩, step13539⟩
  decide +kernel

theorem step6394 : Forces 13 101 7 [1,3,0,0,0,6,5,0,0,0,2,0] [] Required := by
  refine priced 10000 [(196,p 0x32631665964c41c620c4d13c718838c2),(980,p 0x3263166594c941c420c3cd24418820c2),(393,p 0x3263166534c841c420c3cb1c318818c2)] ?_
  decide +kernel

theorem step6395 : Forces 13 101 7 [1,3,0,0,0,0,5,6,0,0,2,0] [] Required := by
  refine priced 9999 [(417,p 0x32631665931281693934512c518828c2),(416,p 0x3263166592d281493934512c518828c2),(834,p 0x64c62cb92948f2c91c318818c2)] ?_
  decide +kernel

theorem step13540 : Forces 13 101 8 [1,3,0,0,0,0,5,0,6,0,2,0] [7] Required := by
  refine priced 18 [(1,p 0x32631664c524c92839344f2c518828c2),(1,p 0x32631664c52499283913cd24418820c2),(1,p 0xc98c58c528990838f34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step13541 : Forces 13 101 8 [1,3,7,0,0,0,5,0,6,0,2,0] [] Required := by
  refine priced 10004 [(227,p 0x19318b32629264b41c9a678a41852082902),(228,p 0x19318b32629264941c9a278a41852082902),(909,p 0x19318b3262924c941c89e68841842082102),(227,p 0x32631621081a294a)] ?_
  decide +kernel

theorem step13542 : Forces 13 101 8 [1,3,0,7,0,0,5,0,6,0,2,0] [] Required := by
  refine priced 10002 [(471,p 0x19318b32629264b41c9a2414834518828c2),(117,p 0x19318b3262925c941c89e39482c518820c2),(118,p 0x19318b3262924c941c89e39482c418820c2),(118,p 0x19318b3262924c941c89e314824418820c2),(117,p 0x19318b3262924c841c89e314824418820c2),(353,p 0x19318b325a924c841c89a314824418820c2),(1177,p 0x326316),(2353,p 0x6318)] ?_
  decide +kernel

theorem step13543 : Forces 13 101 8 [1,3,0,0,7,0,5,0,6,0,2,0] [] Required := by
  refine priced 10005 [(455,p 0x19318b3262925cb41c992628f2c518828c2),(909,p 0x19318b3262924c941c88e628d24418820c2)] ?_
  decide +kernel

theorem step13544 : Forces 13 101 8 [1,3,0,0,0,7,5,0,6,0,2,0] [] Required := by
  refine priced 10007 [(237,p 0x19318b32629264c41c620c5d33c718838c2),(946,p 0x19318b3262924c941c420c3cd24418820c2),(60,p 0x19318b325a924c941c420c3c91c318818c2),(118,p 0xc630294a)] ?_
  decide +kernel

theorem step13545 : Forces 13 101 8 [1,3,0,0,0,0,5,7,6,0,2,0] [] Required := by
  refine priced 10000 [(789,p 0x19318b326292314816a3934cf2c518828c2),(264,p 0x64c62cc96a4933cb24418820c2),(263,p 0xc98c58f2c91c318818c2)] ?_
  decide +kernel

theorem step13546 : Forces 13 101 8 [1,3,0,0,0,0,5,0,6,7,2,0] [] Required := by
  refine priced 18 [(1,p 0x19318b18c50c624c92839344f2c518828c2),(1,p 0x19318b18c50c62499283913cd24418820c2),(1,p 0xc98c58c628990838f34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step29445 : Forces 13 101 9 [1,3,0,0,0,0,5,0,6,0,2,7] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step29446 : Forces 13 101 9 [1,3,8,0,0,0,5,0,6,0,2,7] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c79e58841842082102),(1666,p 0x94206962108),(1667,p 0x1a294a)] ?_
  decide +kernel

theorem step29447 : Forces 13 101 9 [1,3,0,8,0,0,5,0,6,0,2,7] [] Required := by
  refine priced 10001 [(313,p 0x3262925ca41c99e39482c518828c2),(312,p 0x32629254a41c99e39482c518828c2),(313,p 0x32629254a41c99e39482c418820c2),(312,p 0x32629254941c99e39482c418820c2)] ?_
  decide +kernel

theorem step115528 : Forces 13 101 11 [1,3,0,0,8,0,5,0,6,0,2,7] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step115529 : Forces 13 101 11 [1,3,10,0,8,0,5,0,6,0,2,7] [] Required := by
  refine priced 5 [(1,p 0x192d49264a0e44731458841842082102)] ?_
  decide +kernel

theorem step115530 : Forces 13 101 11 [1,3,0,10,8,0,5,0,6,0,2,7] [] Required := by
  refine priced 16 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x1931492a4a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step183481 : Forces 13 101 12 [1,3,0,0,8,10,5,0,6,0,2,7] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step183482 : Forces 13 101 12 [1,3,11,0,8,10,5,0,6,0,2,7] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step183483 : Forces 13 101 12 [1,3,0,11,8,10,5,0,6,0,2,7] [] Required := by
  refine priced 10002 [(196,p 0x64c524c9683894184a0a2c518828c2),(392,p 0x64c524b928389418420a2c518828c2),(785,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step183484 : Forces 13 101 12 [1,3,0,0,8,10,5,11,6,0,2,7] [] Required := by
  refine priced 40 [(3,p 0x326292314814a38f34518828c2),(1,p 0x326292314814a38d2c418820c2),(3,p 0x18c6)] ?_
  decide +kernel

theorem step183485 : Forces 13 101 12 [1,3,0,0,8,10,5,0,6,11,2,7] [] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step115531 : Forces 13 101 11 [1,3,0,0,8,10,5,0,6,0,2,7] [] Required := by
  refine splitGap ?_ step183481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183482⟩, step183483⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183484⟩, True.intro⟩, step183485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115532 : Forces 13 101 11 [1,3,0,0,8,0,5,10,6,0,2,7] [] Required := by
  refine priced 21 [(1,p 0x19314918a40b51c992628f34518828c2),(1,p 0x19314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step115533 : Forces 13 101 11 [1,3,0,0,8,0,5,0,6,10,2,7] [] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step62644 : Forces 13 101 10 [1,3,0,0,8,0,5,0,6,0,2,7] [] Required := by
  refine splitGap ?_ step115528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115529⟩, step115530⟩, True.intro⟩, step115531⟩, True.intro⟩, step115532⟩, True.intro⟩, step115533⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29448 : Forces 13 101 9 [1,3,0,0,8,0,5,0,6,0,2,7] [] Required := by
  refine advance 10 12 ?_ step62644
  decide +kernel

theorem step29449 : Forces 13 101 9 [1,3,0,0,0,8,5,0,6,0,2,7] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3cd24418820c2)] ?_
  decide +kernel

theorem step29450 : Forces 13 101 9 [1,3,0,0,0,0,5,8,6,0,2,7] [] Required := by
  refine priced 9999 [(833,p 0x326292314816a3934cf2c518828c2),(417,p 0xa94a48f2c91c318818c2),(417,p 0xf2c91c318818c2)] ?_
  decide +kernel

theorem step29451 : Forces 13 101 9 [1,3,0,0,0,0,5,0,6,8,2,7] [] Required := by
  refine priced 18 [(1,p 0xc92839344f2c518828c2),(1,p 0x99283913cd24418820c2),(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step13547 : Forces 13 101 8 [1,3,0,0,0,0,5,0,6,0,2,7] [] Required := by
  refine splitGap ?_ step29445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29446⟩, step29447⟩, step29448⟩, step29449⟩, True.intro⟩, step29450⟩, True.intro⟩, step29451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6396 : Forces 13 101 7 [1,3,0,0,0,0,5,0,6,0,2,0] [] Required := by
  refine splitGap ?_ step13540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13541⟩, step13542⟩, step13543⟩, step13544⟩, True.intro⟩, step13545⟩, True.intro⟩, step13546⟩, True.intro⟩, step13547⟩
  decide +kernel

theorem step6397 : Forces 13 101 7 [1,3,0,0,0,0,5,0,0,6,2,0] [] Required := by
  refine priced 10001 [(758,p 0x326316318a32b9283913cd2c418820c2),(151,p 0x326316318a32a9283913cb24418820c2),(152,p 0x326316318a2e890838f34b24318818c2),(681,p 0x326316318a2e890838f34b1c318818c2),(228,p 0x326316318a26890838f34b1c318818c2),(151,p 0x326316318a26890838d2cb1c318818c2),(1364,p 0xc98c5884206962108)] ?_
  decide +kernel

theorem step13548 : Forces 13 101 8 [1,3,0,0,0,0,5,0,0,0,2,6] [7] Required := by
  refine priced 18 [(1,p 0xcb2c92839344f2c518828c2),(1,p 0xcb299283913cd24418820c2),(1,p 0xca6990838f34b1c318818c2)] ?_
  decide +kernel

theorem step13549 : Forces 13 101 8 [1,3,7,0,0,0,5,0,0,0,2,6] [] Required := by
  refine priced 10002 [(1429,p 0x6594c941c89e58a41842082102),(1428,p 0x55344841c7962108)] ?_
  decide +kernel

end Pure13L101
