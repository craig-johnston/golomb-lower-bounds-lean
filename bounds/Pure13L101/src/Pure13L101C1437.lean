import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8358 : Forces 13 101 7 [1,0,0,4,0,0,0,0,3,0,5,2] [6] Required := by
  refine priced 18 [(1,p 0xc98a4994d34472905962882),(1,p 0xc98a4934d13c62904922082),(1,p 0x18a51344f34529038e1882)] ?_
  decide +kernel

theorem step8359 : Forces 13 101 7 [1,6,0,4,0,0,0,0,3,0,5,2] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step8360 : Forces 13 101 7 [1,0,6,4,0,0,0,0,3,0,5,2] [] Required := by
  refine priced 10004 [(94,p 0x64c524ca699e394818a3162882),(437,p 0x64c524aa699e394818a3162882),(94,p 0x64c524aa699a314818a3162882),(688,p 0x64c524aa699a314814a3122082),(125,p 0x64b5249a679a294814a3122082),(62,p 0x4cf18c60a1082),(500,p 0x39ce)] ?_
  decide +kernel

theorem step8361 : Forces 13 101 7 [1,0,0,4,6,0,0,0,3,0,5,2] [] Required := by
  refine priced 10001 [(357,p 0x64c524cae99062873106962882),(134,p 0x64c524caa98e62873106962882),(357,p 0x64c524ca698e62873106962882),(134,p 0x64c524ca678e62873105962882),(45,p 0x64c524aa678e62873105922082),(937,p 0xf18c60a1082)] ?_
  decide +kernel

theorem step40210 : Forces 13 101 9 [1,0,0,4,0,6,0,0,3,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc4472905962882),(1,p 0x64c5249a641cc3c62904922082),(1,p 0xc5289a239cc34529038e1882)] ?_
  decide +kernel

theorem step144643 : Forces 13 101 11 [1,8,0,4,0,6,0,0,3,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step144644 : Forces 13 101 11 [1,8,10,4,0,6,0,0,3,0,5,2] [] Required := by
  refine priced 33 [(1,p 0x1931492a992730f18a40c51852882942),(2,p 0x64c524aa649cc3c62903146),(2,p 0x64c5249a649cc3462902946)] ?_
  decide +kernel

theorem step223078 : Forces 13 101 12 [1,8,0,4,10,6,0,0,3,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step223079 : Forces 13 101 12 [1,8,11,4,10,6,0,0,3,0,5,2] [] Required := by
  refine collision 0 3 3 6 20 ?_
  decide +kernel

theorem step223080 : Forces 13 101 12 [1,8,0,4,10,6,11,0,3,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step223081 : Forces 13 101 12 [1,8,0,4,10,6,0,11,3,0,5,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step223082 : Forces 13 101 12 [1,8,0,4,10,6,0,0,3,11,5,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step144645 : Forces 13 101 11 [1,8,0,4,10,6,0,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step223078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223079⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223080⟩, step223081⟩, True.intro⟩, step223082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144646 : Forces 13 101 11 [1,8,0,4,0,6,10,0,3,0,5,2] [] Required := by
  refine priced 9998 [(667,p 0x1931492e4a0e25061e394834418820c2),(666,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step223083 : Forces 13 101 12 [1,8,0,4,0,6,0,10,3,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step223084 : Forces 13 101 12 [1,8,11,4,0,6,0,10,3,0,5,2] [] Required := by
  refine priced 25 [(2,p 0xc98a48c520992730f1ca40c51852882942),(1,p 0x32629229482649cc3462902946),(3,p 0x39ce)] ?_
  decide +kernel

theorem step223085 : Forces 13 101 12 [1,8,0,4,11,6,0,10,3,0,5,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520a92730939441c834518828c2),(667,p 0xc98a48c520992730839439c834518828c2),(667,p 0x5294)] ?_
  decide +kernel

theorem step223086 : Forces 13 101 12 [1,8,0,4,0,6,11,10,3,0,5,2] [] Required := by
  refine priced 41 [(1,p 0xc98a48c520628e29462649483c618830c2),(4,p 0x32629229481e31482c418820c2)] ?_
  decide +kernel

theorem step223087 : Forces 13 101 12 [1,8,0,4,0,6,0,10,3,11,5,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step144647 : Forces 13 101 11 [1,8,0,4,0,6,0,10,3,0,5,2] [] Required := by
  refine splitGap ?_ step223083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223084⟩, True.intro⟩, step223085⟩, True.intro⟩, step223086⟩, True.intro⟩, True.intro⟩, step223087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144648 : Forces 13 101 11 [1,8,0,4,0,6,0,0,3,10,5,2] [] Required := by
  refine priced 10000 [(526,p 0x65324e61e39482c418820c2),(1053,p 0x5531ce61e314824418820c2),(526,p 0x739c294a)] ?_
  decide +kernel

theorem step83650 : Forces 13 101 10 [1,8,0,4,0,6,0,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step144643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144644⟩, True.intro⟩, step144645⟩, True.intro⟩, step144646⟩, step144647⟩, True.intro⟩, step144648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40211 : Forces 13 101 9 [1,8,0,4,0,6,0,0,3,0,5,2] [] Required := by
  refine advance 0 2 ?_ step83650
  decide +kernel

theorem step40212 : Forces 13 101 9 [1,0,8,4,0,6,0,0,3,0,5,2] [] Required := by
  refine priced 9998 [(333,p 0x32629265324e61e394818a3122082),(667,p 0x32629255324e61e394818a3122082),(333,p 0x32629255324e61a314818a3122082)] ?_
  decide +kernel

theorem step40213 : Forces 13 101 9 [1,0,0,4,8,6,0,0,3,0,5,2] [] Required := by
  refine priced 10003 [(261,p 0x32629265928e612728939079a3082),(348,p 0x32629265324e60e72873906962882),(348,p 0x32629255320e60e72873906922082),(173,p 0xc98a4933c739848a1082)] ?_
  decide +kernel

theorem step40214 : Forces 13 101 9 [1,0,0,4,0,6,8,0,3,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step40215 : Forces 13 101 9 [1,0,0,4,0,6,0,8,3,0,5,2] [] Required := by
  refine priced 10001 [(417,p 0x32629231482649cc4472906962882),(416,p 0x3262922d482649cc3c72905922082),(417,p 0x32629229482649cc3c62905922082)] ?_
  decide +kernel

theorem step40216 : Forces 13 101 9 [1,0,0,4,0,6,0,0,3,8,5,2] [] Required := by
  refine priced 10000 [(140,p 0xca649cc3c72906962882),(541,p 0xca649cc3c72905922082),(141,p 0xaa641cc3c62905922082),(461,p 0x9a641cc3c62904922082),(140,p 0x99e39cc3c62904922082),(80,p 0x99e39cc3c629038a1082),(140,p 0x99e39cc34629038a1082)] ?_
  decide +kernel

theorem step18136 : Forces 13 101 8 [1,0,0,4,0,6,0,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step40210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40211⟩, step40212⟩, True.intro⟩, step40213⟩, True.intro⟩, step40214⟩, step40215⟩, True.intro⟩, step40216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8362 : Forces 13 101 7 [1,0,0,4,0,6,0,0,3,0,5,2] [] Required := by
  refine advance 10 12 ?_ step18136
  decide +kernel

theorem step40217 : Forces 13 101 9 [1,0,0,4,0,0,6,0,3,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c9283934472905962882),(1,p 0x64c52499283913c62904922082),(1,p 0xc528990838f34529038e1882)] ?_
  decide +kernel

theorem step144649 : Forces 13 101 11 [1,8,0,4,0,0,6,0,3,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step223088 : Forces 13 101 12 [1,8,10,4,0,0,6,0,3,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step223089 : Forces 13 101 12 [1,8,10,4,11,0,6,0,3,0,5,2] [] Required := by
  refine priced 9999 [(435,p 0x1931492a4a0e4c73143988),(869,p 0x1931492a4a0e4473143188),(435,p 0xa94a49325071e318a)] ?_
  decide +kernel

theorem step223090 : Forces 13 101 12 [1,8,10,4,0,11,6,0,3,0,5,2] [] Required := by
  refine priced 10003 [(357,p 0xc98a495250712830f1ca40c51852882942),(1072,p 0x32629254941c4a0c3c62902946)] ?_
  decide +kernel

theorem step223091 : Forces 13 101 12 [1,8,10,4,0,0,6,11,3,0,5,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step223092 : Forces 13 101 12 [1,8,10,4,0,0,6,0,3,11,5,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step144650 : Forces 13 101 11 [1,8,10,4,0,0,6,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step223088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223089⟩, step223090⟩, True.intro⟩, step223091⟩, True.intro⟩, step223092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step223093 : Forces 13 101 12 [1,8,0,4,10,0,6,0,3,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step223094 : Forces 13 101 12 [1,8,11,4,10,0,6,0,3,0,5,2] [] Required := by
  refine priced 9999 [(435,p 0x1931492a4a0e4c73143988),(869,p 0x1931492a4a0e4473143188),(435,p 0xa94a49325071e318a)] ?_
  decide +kernel

theorem step223095 : Forces 13 101 12 [1,8,0,4,10,11,6,0,3,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step223096 : Forces 13 101 12 [1,8,0,4,10,0,6,11,3,0,5,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step223097 : Forces 13 101 12 [1,8,0,4,10,0,6,0,3,11,5,2] [] Required := by
  refine collision 3 5 8 10 14 ?_
  decide +kernel

theorem step144651 : Forces 13 101 11 [1,8,0,4,10,0,6,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step223093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223094⟩, True.intro⟩, True.intro⟩, step223095⟩, True.intro⟩, step223096⟩, True.intro⟩, step223097⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144652 : Forces 13 101 11 [1,8,0,4,0,10,6,0,3,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step223098 : Forces 13 101 12 [1,8,0,4,0,0,6,10,3,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step223099 : Forces 13 101 12 [1,8,11,4,0,0,6,10,3,0,5,2] [] Required := by
  refine collision 1 3 6 9 19 ?_
  decide +kernel

theorem step223100 : Forces 13 101 12 [1,8,0,4,11,0,6,10,3,0,5,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c931439882c518828c2),(185,p 0xc98a48c520528e4c731439882c518828c2),(370,p 0x64c52452904c731439882c518828c2)] ?_
  decide +kernel

theorem step223101 : Forces 13 101 12 [1,8,0,4,0,11,6,10,3,0,5,2] [] Required := by
  refine priced 41 [(1,p 0xc98a48c520628e29462649483c618830c2),(4,p 0x32629229481e31482c418820c2)] ?_
  decide +kernel

theorem step223102 : Forces 13 101 12 [1,8,0,4,0,0,6,10,3,11,5,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step144653 : Forces 13 101 11 [1,8,0,4,0,0,6,10,3,0,5,2] [] Required := by
  refine splitGap ?_ step223098 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step223099⟩, True.intro⟩, step223100⟩, step223101⟩, True.intro⟩, True.intro⟩, True.intro⟩, step223102⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144654 : Forces 13 101 11 [1,8,0,4,0,0,6,0,3,10,5,2] [] Required := by
  refine priced 10000 [(667,p 0x64a41c99e39482c518828c2),(666,p 0x54941c79e314824418820c2),(667,p 0x1a294a)] ?_
  decide +kernel

theorem step83651 : Forces 13 101 10 [1,8,0,4,0,0,6,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step144649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144650⟩, True.intro⟩, step144651⟩, step144652⟩, True.intro⟩, step144653⟩, True.intro⟩, step144654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40218 : Forces 13 101 9 [1,8,0,4,0,0,6,0,3,0,5,2] [] Required := by
  refine advance 0 2 ?_ step83651
  decide +kernel

theorem step40219 : Forces 13 101 9 [1,0,8,4,0,0,6,0,3,0,5,2] [] Required := by
  refine priced 10001 [(469,p 0x32629264a41c99e394818a3162882),(156,p 0x32629254941c99e394818a3162882),(469,p 0x32629254941c99e314814a3122082),(156,p 0x3262924c941c99e314814a3122082)] ?_
  decide +kernel

theorem step40220 : Forces 13 101 9 [1,0,0,4,8,0,6,0,3,0,5,2] [] Required := by
  refine priced 10000 [(222,p 0x32629264c41ca9262893107962882),(445,p 0x32629264a41c98e62873106962882),(444,p 0x3262924c941c78e62873105922082)] ?_
  decide +kernel

theorem step40221 : Forces 13 101 9 [1,0,0,4,0,8,6,0,3,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step40222 : Forces 13 101 9 [1,0,0,4,0,0,6,8,3,0,5,2] [] Required := by
  refine priced 9999 [(417,p 0x326292314818a3934c82907962882),(416,p 0x326292314818a3934472905962882),(417,p 0x731838a1082),(1250,p 0x38a1082)] ?_
  decide +kernel

theorem step40223 : Forces 13 101 9 [1,0,0,4,0,0,6,0,3,8,5,2] [] Required := by
  refine priced 10000 [(263,p 0xc9883913c72905922082),(526,p 0x99283913c62905922082),(527,p 0x992838f3c62904922082),(263,p 0x990838f34529048a1082),(789,p 0x890838f2c529038a1082)] ?_
  decide +kernel

theorem step18137 : Forces 13 101 8 [1,0,0,4,0,0,6,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step40217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step40218⟩, step40219⟩, True.intro⟩, step40220⟩, step40221⟩, True.intro⟩, step40222⟩, True.intro⟩, step40223⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8363 : Forces 13 101 7 [1,0,0,4,0,0,6,0,3,0,5,2] [] Required := by
  refine advance 10 12 ?_ step18137
  decide +kernel

theorem step8364 : Forces 13 101 7 [1,0,0,4,0,0,0,6,3,0,5,2] [] Required := by
  refine priced 9997 [(816,p 0x64c52462905534472906962882),(204,p 0x64c52462904d33462905922082),(102,p 0x44631838a1082),(307,p 0x3c631838a1082),(102,p 0xf18c60a1082),(102,p 0x18c60a1082),(408,p 0xa1082)] ?_
  decide +kernel

theorem step8365 : Forces 13 101 7 [1,0,0,4,0,0,0,0,3,6,5,2] [] Required := by
  refine priced 20 [(1,p 0x195513c72906922082),(1,p 0x134d13c62904922082),(2,p 0x1344f34529038e1882)] ?_
  decide +kernel

theorem step3207 : Forces 13 101 6 [1,0,0,4,0,0,0,0,3,0,5,2] [] Required := by
  refine splitGap ?_ step8358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step8359⟩, step8360⟩, True.intro⟩, step8361⟩, step8362⟩, step8363⟩, step8364⟩, True.intro⟩, step8365⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3208 : Forces 13 101 6 [1,0,0,0,4,0,0,0,3,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32c98a4994d320c51e5962882),(1,p 0x32c98a4934d11cc51a4922082),(1,p 0xc98a51344f18c51638e1882)] ?_
  decide +kernel

theorem step18138 : Forces 13 101 8 [1,5,0,0,4,0,0,0,3,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca6990628f2c518828c2),(1,p 0x1964c5249a688e628d24418820c2),(1,p 0x64c5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step40224 : Forces 13 101 9 [1,5,7,0,4,0,0,0,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb262926534c831478a41852082902),(1,p 0xcb262924d344731468841842082102),(1,p 0x3262944d13c63142908)] ?_
  decide +kernel

theorem step40225 : Forces 13 101 9 [1,5,7,8,4,0,0,0,3,0,0,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step40226 : Forces 13 101 9 [1,5,7,0,4,8,0,0,3,0,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step83652 : Forces 13 101 10 [1,5,7,0,4,0,8,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step83653 : Forces 13 101 10 [1,5,7,9,4,0,8,0,3,0,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step83654 : Forces 13 101 10 [1,5,7,0,4,9,8,0,3,0,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step83655 : Forces 13 101 10 [1,5,7,0,4,0,8,9,3,0,0,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step83656 : Forces 13 101 10 [1,5,7,0,4,0,8,0,3,9,0,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step144655 : Forces 13 101 11 [1,5,7,0,4,0,8,0,3,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step144656 : Forces 13 101 11 [1,5,7,10,4,0,8,0,3,0,9,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step440691 : Forces 13 101 16 [1,5,7,0,4,10,8,0,3,0,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step440692 : Forces 13 101 16 [1,5,7,15,4,10,8,0,3,0,9,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step440693 : Forces 13 101 16 [1,5,7,0,4,10,8,15,3,0,9,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step440694 : Forces 13 101 16 [1,5,7,0,4,10,8,0,3,15,9,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step423334 : Forces 13 101 15 [1,5,7,0,4,10,8,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step440691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440692⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440693⟩, True.intro⟩, step440694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386146 : Forces 13 101 14 [1,5,7,0,4,10,8,0,3,0,9,2] [] Required := by
  refine advance 4 6 ?_ step423334
  decide +kernel

theorem step316601 : Forces 13 101 13 [1,5,7,0,4,10,8,0,3,0,9,2] [] Required := by
  refine advance 0 3 ?_ step386146
  decide +kernel

theorem step223103 : Forces 13 101 12 [1,5,7,0,4,10,8,0,3,0,9,2] [] Required := by
  refine advance 1 3 ?_ step316601
  decide +kernel

theorem step144657 : Forces 13 101 11 [1,5,7,0,4,10,8,0,3,0,9,2] [] Required := by
  refine advance 10 12 ?_ step223103
  decide +kernel

theorem step144658 : Forces 13 101 11 [1,5,7,0,4,0,8,10,3,0,9,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step144659 : Forces 13 101 11 [1,5,7,0,4,0,8,0,3,10,9,2] [] Required := by
  refine collision 0 3 8 10 13 ?_
  decide +kernel

theorem step83657 : Forces 13 101 10 [1,5,7,0,4,0,8,0,3,0,9,2] [] Required := by
  refine splitGap ?_ step144655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144656⟩, True.intro⟩, step144657⟩, True.intro⟩, step144658⟩, True.intro⟩, step144659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40227 : Forces 13 101 9 [1,5,7,0,4,0,8,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83653⟩, True.intro⟩, step83654⟩, True.intro⟩, step83655⟩, True.intro⟩, step83656⟩, step83657⟩, True.intro⟩
  decide +kernel

theorem step40228 : Forces 13 101 9 [1,5,7,0,4,0,0,8,3,0,0,2] [] Required := by
  refine priced 10003 [(256,p 0x659314918a4154c931468c41862083102),(513,p 0x659314918a4154c931468a41852082902),(257,p 0x659314918a4134c931468a41852082902)] ?_
  decide +kernel

theorem step40229 : Forces 13 101 9 [1,5,7,0,4,0,0,0,3,8,0,2] [] Required := by
  refine priced 9998 [(263,p 0x64c5a862d26554c931478c41852082902),(526,p 0x64c5a862d255544731468a41852082902),(395,p 0x64c5a862d25533c731458a41842082102),(1184,p 0x316b2279a318a)] ?_
  decide +kernel

theorem step83658 : Forces 13 101 10 [1,5,7,0,4,0,0,0,3,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step83659 : Forces 13 101 10 [1,5,7,9,4,0,0,0,3,0,8,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step83660 : Forces 13 101 10 [1,5,7,0,4,9,0,0,3,0,8,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step223104 : Forces 13 101 12 [1,5,7,0,4,0,9,0,3,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step223105 : Forces 13 101 12 [1,5,7,11,4,0,9,0,3,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step423335 : Forces 13 101 15 [1,5,7,0,4,11,9,0,3,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step423336 : Forces 13 101 15 [1,5,7,14,4,11,9,0,3,0,8,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e)] ?_
  decide +kernel

theorem step447961 : Forces 13 101 17 [1,5,7,0,4,11,9,14,3,0,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step447962 : Forces 13 101 17 [1,5,7,16,4,11,9,14,3,0,8,2] [] Required := by
  refine collision 2 4 6 8 23 ?_
  decide +kernel

theorem step447963 : Forces 13 101 17 [1,5,7,0,4,11,9,14,3,16,8,2] [] Required := by
  refine collision 6 9 9 12 26 ?_
  decide +kernel

theorem step440695 : Forces 13 101 16 [1,5,7,0,4,11,9,14,3,0,8,2] [] Required := by
  refine splitGap ?_ step447961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447962⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423337 : Forces 13 101 15 [1,5,7,0,4,11,9,14,3,0,8,2] [] Required := by
  refine advance 4 6 ?_ step440695
  decide +kernel

theorem step423338 : Forces 13 101 15 [1,5,7,0,4,11,9,0,3,14,8,2] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step386147 : Forces 13 101 14 [1,5,7,0,4,11,9,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step423335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step423336⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423337⟩, True.intro⟩, step423338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316602 : Forces 13 101 13 [1,5,7,0,4,11,9,0,3,0,8,2] [] Required := by
  refine advance 0 3 ?_ step386147
  decide +kernel

theorem step223106 : Forces 13 101 12 [1,5,7,0,4,11,9,0,3,0,8,2] [] Required := by
  refine advance 1 3 ?_ step316602
  decide +kernel

theorem step440696 : Forces 13 101 16 [1,5,7,0,4,0,9,11,3,0,8,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step440697 : Forces 13 101 16 [1,5,7,15,4,0,9,11,3,0,8,2] [] Required := by
  refine priced 7 [(1,p 0x64c52452904473143188)] ?_
  decide +kernel

theorem step447964 : Forces 13 101 17 [1,5,7,0,4,15,9,11,3,0,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step447965 : Forces 13 101 17 [1,5,7,16,4,15,9,11,3,0,8,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step447966 : Forces 13 101 17 [1,5,7,0,4,15,9,11,3,16,8,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step440698 : Forces 13 101 16 [1,5,7,0,4,15,9,11,3,0,8,2] [] Required := by
  refine splitGap ?_ step447964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step447965⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step440699 : Forces 13 101 16 [1,5,7,0,4,0,9,11,3,15,8,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step423339 : Forces 13 101 15 [1,5,7,0,4,0,9,11,3,0,8,2] [] Required := by
  refine splitGap ?_ step440696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step440697⟩, True.intro⟩, step440698⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step386148 : Forces 13 101 14 [1,5,7,0,4,0,9,11,3,0,8,2] [] Required := by
  refine advance 7 9 ?_ step423339
  decide +kernel

theorem step316603 : Forces 13 101 13 [1,5,7,0,4,0,9,11,3,0,8,2] [] Required := by
  refine advance 0 3 ?_ step386148
  decide +kernel

theorem step223107 : Forces 13 101 12 [1,5,7,0,4,0,9,11,3,0,8,2] [] Required := by
  refine advance 1 3 ?_ step316603
  decide +kernel

theorem step223108 : Forces 13 101 12 [1,5,7,0,4,0,9,0,3,11,8,2] [] Required := by
  refine priced 10 [(1,p 0x264a0e3c731458a41842082102),(2,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step144660 : Forces 13 101 11 [1,5,7,0,4,0,9,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step223104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step223105⟩, True.intro⟩, step223106⟩, True.intro⟩, step223107⟩, True.intro⟩, step223108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83661 : Forces 13 101 10 [1,5,7,0,4,0,9,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144660
  decide +kernel

theorem step83662 : Forces 13 101 10 [1,5,7,0,4,0,0,9,3,0,8,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step83663 : Forces 13 101 10 [1,5,7,0,4,0,0,0,3,9,8,2] [] Required := by
  refine collision 1 3 8 10 12 ?_
  decide +kernel

theorem step40230 : Forces 13 101 9 [1,5,7,0,4,0,0,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step83658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83659⟩, True.intro⟩, step83660⟩, step83661⟩, step83662⟩, True.intro⟩, step83663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18139 : Forces 13 101 8 [1,5,7,0,4,0,0,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step40224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40225⟩, True.intro⟩, step40226⟩, step40227⟩, step40228⟩, True.intro⟩, step40229⟩, step40230⟩, True.intro⟩
  decide +kernel

theorem step18140 : Forces 13 101 8 [1,5,0,7,4,0,0,0,3,0,0,2] [] Required := by
  refine priced 10003 [(256,p 0xcb262926554c9314398834518828c2),(513,p 0xcb262926554c8314398834518828c2),(257,p 0xcb262925533c731439882c518828c2),(512,p 0x19294a1e318c)] ?_
  decide +kernel

theorem step40231 : Forces 13 101 9 [1,5,0,0,4,7,0,0,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e610728f2c518828c2),(1,p 0xcb262924d320e60e728d24418820c2),(1,p 0x19314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step83664 : Forces 13 101 10 [1,5,8,0,4,7,0,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314932992730839478a41852082902),(1,p 0x659314926990730739468841842082102),(1,p 0xc98a5134473982908)] ?_
  decide +kernel

theorem step83665 : Forces 13 101 10 [1,5,8,9,4,7,0,0,3,0,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step83666 : Forces 13 101 10 [1,5,8,0,4,7,9,0,3,0,0,2] [] Required := by
  refine priced 10004 [(667,p 0x32c98a497290712830941478c41862083102),(1333,p 0x32a94a4894202108),(1333,p 0x325294)] ?_
  decide +kernel

theorem step83667 : Forces 13 101 10 [1,5,8,0,4,7,0,9,3,0,0,2] [] Required := by
  refine priced 9998 [(769,p 0x32c98a48c520a94730939478c41862083102),(385,p 0x65529491e39cc),(192,p 0xcaa5292),(385,p 0x325294)] ?_
  decide +kernel

theorem step83668 : Forces 13 101 10 [1,5,8,0,4,7,0,0,3,9,0,2] [] Required := by
  refine priced 10002 [(690,p 0x3262d4316932a92730939478c41862083102),(172,p 0x19316a18b49544739839ca34520c2104),(517,p 0x316b2639ce),(1207,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step83669 : Forces 13 101 10 [1,5,8,0,4,7,0,0,3,0,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step40232 : Forces 13 101 9 [1,5,8,0,4,7,0,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83665⟩, True.intro⟩, True.intro⟩, step83666⟩, step83667⟩, True.intro⟩, step83668⟩, step83669⟩, True.intro⟩
  decide +kernel

theorem step40233 : Forces 13 101 9 [1,5,0,8,4,7,0,0,3,0,0,2] [] Required := by
  refine priced 10005 [(192,p 0x659314932a92730939439c83c618830c2),(193,p 0x659314932a92730839439c834618830c2),(384,p 0x659314932992730839439c82c518828c2),(193,p 0x65931492e992730839439c82c518828c2),(576,p 0x1954a52439ce)] ?_
  decide +kernel

theorem step83670 : Forces 13 101 10 [1,5,0,0,4,7,8,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step83671 : Forces 13 101 10 [1,5,9,0,4,7,8,0,3,0,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step83672 : Forces 13 101 10 [1,5,0,9,4,7,8,0,3,0,0,2] [] Required := by
  refine priced 9998 [(833,p 0x1964c524c9483894184a0a34618830c2),(834,p 0xcaa5292)] ?_
  decide +kernel

theorem step83673 : Forces 13 101 10 [1,5,0,0,4,7,8,9,3,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x659314918a40f2c518828c2),(1,p 0x32c98a48d24418820c2),(1,p 0xc98a50b1c318818c2)] ?_
  decide +kernel

theorem step83674 : Forces 13 101 10 [1,5,0,0,4,7,8,0,3,9,0,2] [] Required := by
  refine priced 9999 [(103,p 0x3262d4316932620e290614828f3c618830c2),(464,p 0x3262d4316932520e290612828f3c618830c2),(309,p 0xc98b50c5a4990838d1c318818c2),(258,p 0xc98b50c5a4990838b1c318818c2),(309,p 0x3262d4316912840b1c318818c2)] ?_
  decide +kernel

theorem step83675 : Forces 13 101 10 [1,5,0,0,4,7,8,0,3,0,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step40234 : Forces 13 101 9 [1,5,0,0,4,7,8,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83671⟩, step83672⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83673⟩, True.intro⟩, step83674⟩, step83675⟩, True.intro⟩
  decide +kernel

theorem step40235 : Forces 13 101 9 [1,5,0,0,4,7,0,8,3,0,0,2] [] Required := by
  refine collision 4 6 7 9 11 ?_
  decide +kernel

theorem step40236 : Forces 13 101 9 [1,5,0,0,4,7,0,0,3,8,0,2] [] Required := by
  refine collision 4 6 8 10 11 ?_
  decide +kernel

theorem step83676 : Forces 13 101 10 [1,5,0,0,4,7,0,0,3,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step316604 : Forces 13 101 13 [1,5,9,0,4,7,0,0,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step316605 : Forces 13 101 13 [1,5,9,12,4,7,0,0,3,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step386149 : Forces 13 101 14 [1,5,9,0,4,7,12,0,3,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step386150 : Forces 13 101 14 [1,5,9,13,4,7,12,0,3,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step386151 : Forces 13 101 14 [1,5,9,0,4,7,12,13,3,0,8,2] [] Required := by
  refine priced 9998 [(769,p 0x19314918a40a51c78c41862083102),(2308,p 0x5294)] ?_
  decide +kernel

theorem step386152 : Forces 13 101 14 [1,5,9,0,4,7,12,0,3,13,8,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step316606 : Forces 13 101 13 [1,5,9,0,4,7,12,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step386149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386150⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386151⟩, True.intro⟩, step386152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316607 : Forces 13 101 13 [1,5,9,0,4,7,0,12,3,0,8,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step316608 : Forces 13 101 13 [1,5,9,0,4,7,0,0,3,12,8,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step223109 : Forces 13 101 12 [1,5,9,0,4,7,0,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step316604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step316605⟩, True.intro⟩, True.intro⟩, step316606⟩, step316607⟩, True.intro⟩, step316608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144661 : Forces 13 101 11 [1,5,9,0,4,7,0,0,3,0,8,2] [] Required := by
  refine advance 4 6 ?_ step223109
  decide +kernel

theorem step83677 : Forces 13 101 10 [1,5,9,0,4,7,0,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144661
  decide +kernel

theorem step83678 : Forces 13 101 10 [1,5,0,9,4,7,0,0,3,0,8,2] [] Required := by
  refine priced 9998 [(833,p 0x19314932a92730939439c834618830c2),(834,p 0x54a52439ce)] ?_
  decide +kernel

theorem step316609 : Forces 13 101 13 [1,5,0,0,4,7,9,0,3,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step386153 : Forces 13 101 14 [1,5,12,0,4,7,9,0,3,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step386154 : Forces 13 101 14 [1,5,12,13,4,7,9,0,3,0,8,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step386155 : Forces 13 101 14 [1,5,12,0,4,7,9,13,3,0,8,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step386156 : Forces 13 101 14 [1,5,12,0,4,7,9,0,3,13,8,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step316610 : Forces 13 101 13 [1,5,12,0,4,7,9,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step386153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step386154⟩, True.intro⟩, True.intro⟩, True.intro⟩, step386155⟩, True.intro⟩, step386156⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step316611 : Forces 13 101 13 [1,5,0,12,4,7,9,0,3,0,8,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step316612 : Forces 13 101 13 [1,5,0,0,4,7,9,12,3,0,8,2] [] Required := by
  refine priced 50 [(4,p 0x326292314814a38f34518828c2),(1,p 0x326292314814a38d24418820c2)] ?_
  decide +kernel

theorem step316613 : Forces 13 101 13 [1,5,0,0,4,7,9,0,3,12,8,2] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step223110 : Forces 13 101 12 [1,5,0,0,4,7,9,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step316609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step316610⟩, step316611⟩, True.intro⟩, True.intro⟩, True.intro⟩, step316612⟩, True.intro⟩, step316613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144662 : Forces 13 101 11 [1,5,0,0,4,7,9,0,3,0,8,2] [] Required := by
  refine advance 4 6 ?_ step223110
  decide +kernel

theorem step83679 : Forces 13 101 10 [1,5,0,0,4,7,9,0,3,0,8,2] [] Required := by
  refine advance 10 12 ?_ step144662
  decide +kernel

theorem step83680 : Forces 13 101 10 [1,5,0,0,4,7,0,9,3,0,8,2] [] Required := by
  refine priced 11 [(1,p 0x19314918a41524e612728f34518828c2),(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step83681 : Forces 13 101 10 [1,5,0,0,4,7,0,0,3,9,8,2] [] Required := by
  refine priced 9999 [(476,p 0x55320e60e728d1c318818c2),(1429,p 0x54f1ce60e728d1c318818c2),(1428,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step40237 : Forces 13 101 9 [1,5,0,0,4,7,0,0,3,0,8,2] [] Required := by
  refine splitGap ?_ step83676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step83677⟩, step83678⟩, True.intro⟩, True.intro⟩, step83679⟩, step83680⟩, True.intro⟩, step83681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18141 : Forces 13 101 8 [1,5,0,0,4,7,0,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step40231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40232⟩, step40233⟩, True.intro⟩, True.intro⟩, step40234⟩, step40235⟩, True.intro⟩, step40236⟩, step40237⟩, True.intro⟩
  decide +kernel

end Pure13L101
