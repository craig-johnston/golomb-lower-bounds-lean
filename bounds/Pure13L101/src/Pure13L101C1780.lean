import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step19768 : Forces 13 101 8 [2,1,0,0,5,0,0,0,6,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca6990628f2c518828c2),(1,p 0x1964c5249a688e628d24418820c2),(1,p 0x64c5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step19769 : Forces 13 101 8 [2,1,7,0,5,0,0,0,6,0,0,4] [] Required := by
  refine priced 10000 [(278,p 0xcb262925d34c831468a41852082902),(555,p 0xcb262925534c831468a41852082902),(278,p 0xcb2629255344731468a41852082902),(278,p 0x65729492279a318a),(1111,p 0x64a52889e318c)] ?_
  decide +kernel

theorem step19770 : Forces 13 101 8 [2,1,0,7,5,0,0,0,6,0,0,4] [] Required := by
  refine priced 10004 [(61,p 0xcb262926534c8314398834618828c2),(854,p 0xcb262926534c831439882c518828c2),(61,p 0xcb2629255344731439882c518828c2),(122,p 0xcb262925513c731439882c518828c2),(243,p 0x1954a52479a318a)] ?_
  decide +kernel

theorem step19771 : Forces 13 101 8 [2,1,0,0,5,7,0,0,6,0,0,4] [] Required := by
  refine priced 10003 [(667,p 0xcb2629265524e612728f34618830c2),(666,p 0xcb25a924d11ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step44465 : Forces 13 101 9 [2,1,0,0,5,0,7,0,6,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step44466 : Forces 13 101 9 [2,1,8,0,5,0,7,0,6,0,0,4] [] Required := by
  refine priced 10000 [(556,p 0x65931492a520e4c831468a41852082902),(277,p 0x65931492a4a0e4c831468a41852082902),(278,p 0x65931492a4a0e44731468a41852082902),(1111,p 0xc94a508420318c),(556,p 0x64a528318c)] ?_
  decide +kernel

theorem step44467 : Forces 13 101 9 [2,1,0,8,5,0,7,0,6,0,0,4] [] Required := by
  refine priced 10002 [(128,p 0x659314932620e54a31449883c718838c2),(577,p 0x6593149324a0e4c831439882c518828c2),(321,p 0x65931492a4a0e44731439882c518828c2)] ?_
  decide +kernel

theorem step44468 : Forces 13 101 9 [2,1,0,0,5,8,7,0,6,0,0,4] [] Required := by
  refine priced 10003 [(222,p 0x6593149325a0e290612828f34618830c2),(445,p 0x65931492e520e250612828f34618830c2),(666,p 0x1964b524990838b1c318818c2)] ?_
  decide +kernel

theorem step44469 : Forces 13 101 9 [2,1,0,0,5,0,7,8,6,0,0,4] [] Required := by
  refine priced 9996 [(345,p 0x659314918a40b51c992628f2c518828c2),(345,p 0x659314916a40a51c992628f2c518828c2),(344,p 0x659314916a40a51c992628d2c518828c2),(345,p 0x2d6b0e18c4)] ?_
  decide +kernel

theorem step44470 : Forces 13 101 9 [2,1,0,0,5,0,7,0,6,8,0,4] [] Required := by
  refine priced 10001 [(702,p 0x64c5a862d25ca41c990628f2c518828c2),(175,p 0x64c5a862d254941c78e628d2c518828c2),(702,p 0x64c5a85ad24c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step91655 : Forces 13 101 10 [2,1,0,0,5,0,7,0,6,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step91656 : Forces 13 101 10 [2,1,9,0,5,0,7,0,6,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step91657 : Forces 13 101 10 [2,1,0,9,5,0,7,0,6,0,8,4] [] Required := by
  refine priced 10001 [(769,p 0x1931492e520e4c831439882c518828c2),(385,p 0x1931492a4a0e44731439882c518820c2),(384,p 0xa528318c)] ?_
  decide +kernel

theorem step155094 : Forces 13 101 11 [2,1,0,0,5,9,7,0,6,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step155095 : Forces 13 101 11 [2,1,10,0,5,9,7,0,6,0,8,4] [] Required := by
  refine priced 10 [(1,p 0xc98a495250712830841478a41852082902),(2,p 0xa5284210)] ?_
  decide +kernel

theorem step155096 : Forces 13 101 11 [2,1,0,10,5,9,7,0,6,0,8,4] [] Required := by
  refine priced 8 [(1,p 0x64c524a928389418420a2c518820c2)] ?_
  decide +kernel

theorem step155097 : Forces 13 101 11 [2,1,0,0,5,9,7,10,6,0,8,4] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step155098 : Forces 13 101 11 [2,1,0,0,5,9,7,0,6,10,8,4] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step91658 : Forces 13 101 10 [2,1,0,0,5,9,7,0,6,0,8,4] [] Required := by
  refine splitGap ?_ step155094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155095⟩, step155096⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155097⟩, True.intro⟩, step155098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91659 : Forces 13 101 10 [2,1,0,0,5,0,7,9,6,0,8,4] [] Required := by
  refine priced 10001 [(309,p 0x19314918a40b51c992628f2c518828c2),(413,p 0x19314916a40a51c992628f2c518828c2),(309,p 0x19314916a40a51c990628d2c518828c2),(103,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step155099 : Forces 13 101 11 [2,1,0,0,5,0,7,0,6,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step155100 : Forces 13 101 11 [2,1,10,0,5,0,7,0,6,9,8,4] [] Required := by
  refine priced 10000 [(1667,p 0x1321071e318a2c420c2104),(1666,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step155101 : Forces 13 101 11 [2,1,0,10,5,0,7,0,6,9,8,4] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step155102 : Forces 13 101 11 [2,1,0,0,5,10,7,0,6,9,8,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step155103 : Forces 13 101 11 [2,1,0,0,5,0,7,10,6,9,8,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step91660 : Forces 13 101 10 [2,1,0,0,5,0,7,0,6,9,8,4] [] Required := by
  refine splitGap ?_ step155099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155100⟩, step155101⟩, True.intro⟩, step155102⟩, True.intro⟩, step155103⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44471 : Forces 13 101 9 [2,1,0,0,5,0,7,0,6,0,8,4] [] Required := by
  refine splitGap ?_ step91655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91656⟩, step91657⟩, True.intro⟩, step91658⟩, True.intro⟩, step91659⟩, True.intro⟩, step91660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19772 : Forces 13 101 8 [2,1,0,0,5,0,7,0,6,0,0,4] [] Required := by
  refine splitGap ?_ step44465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44466⟩, step44467⟩, True.intro⟩, step44468⟩, True.intro⟩, step44469⟩, True.intro⟩, step44470⟩, step44471⟩, True.intro⟩
  decide +kernel

theorem step19773 : Forces 13 101 8 [2,1,0,0,5,0,0,7,6,0,0,4] [] Required := by
  refine priced 204 [(3,p 0xcb2629231482ea92628f34618830c2),(4,p 0xcb2629231482ea92628d34618830c2),(3,p 0xcb2629231482a992628d34618830c2),(9,p 0xcb2629231482a990628d2c518828c2),(1,p 0xc5ac89a318a1c318818c2)] ?_
  decide +kernel

theorem step19774 : Forces 13 101 8 [2,1,0,0,5,0,0,0,6,7,0,4] [] Required := by
  refine priced 10000 [(263,p 0xc98b50c5a4caa990628f34618828c2),(263,p 0xc98b50c5a4caa990628f2c518828c2),(527,p 0xc98b50c5a4aa678e628d24418820c2),(526,p 0xc98b50b5a49a278e628b1c318818c2)] ?_
  decide +kernel

theorem step44472 : Forces 13 101 9 [2,1,0,0,5,0,0,0,6,0,7,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step44473 : Forces 13 101 9 [2,1,8,0,5,0,0,0,6,0,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step44474 : Forces 13 101 9 [2,1,0,8,5,0,0,0,6,0,7,4] [] Required := by
  refine priced 9999 [(833,p 0x3262926534c831439882c518828c2),(278,p 0x32629255344731439882c518828c2),(556,p 0x294a1e318c)] ?_
  decide +kernel

theorem step91661 : Forces 13 101 10 [2,1,0,0,5,8,0,0,6,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step91662 : Forces 13 101 10 [2,1,9,0,5,8,0,0,6,0,7,4] [] Required := by
  refine priced 10000 [(625,p 0x19314932a92730939478c41862083102),(208,p 0x1931492698e730739458841842082102),(834,p 0xb94a4933c73982108),(416,p 0x39ce)] ?_
  decide +kernel

theorem step91663 : Forces 13 101 10 [2,1,0,9,5,8,0,0,6,0,7,4] [] Required := by
  refine priced 9997 [(833,p 0x19314932a92730939439c834618830c2),(834,p 0xa52839ce)] ?_
  decide +kernel

theorem step155104 : Forces 13 101 11 [2,1,0,0,5,8,9,0,6,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step155105 : Forces 13 101 11 [2,1,10,0,5,8,9,0,6,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155106 : Forces 13 101 11 [2,1,0,10,5,8,9,0,6,0,7,4] [] Required := by
  refine priced 9997 [(833,p 0x64c524c9483894184a0a34618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step155107 : Forces 13 101 11 [2,1,0,0,5,8,9,10,6,0,7,4] [] Required := by
  refine priced 9996 [(312,p 0x326292314816a38f34618828c2),(625,p 0x326292314814a38f2c518828c2),(313,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step155108 : Forces 13 101 11 [2,1,0,0,5,8,9,0,6,10,7,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step91664 : Forces 13 101 10 [2,1,0,0,5,8,9,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step155104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155105⟩, step155106⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155107⟩, True.intro⟩, step155108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91665 : Forces 13 101 10 [2,1,0,0,5,8,0,9,6,0,7,4] [] Required := by
  refine priced 20 [(1,p 0x19314918a41524e612728d34618828c2),(1,p 0x19314918a41524e612728d2c518828c2)] ?_
  decide +kernel

theorem step91666 : Forces 13 101 10 [2,1,0,0,5,8,0,0,6,9,7,4] [] Required := by
  refine priced 9997 [(370,p 0x65524e610728f34618830c2),(1111,p 0x5511ce60e728d1c318818c2),(371,p 0x4cf1ce60e728d1c318818c2),(370,p 0x2678e730b1c318818c2)] ?_
  decide +kernel

theorem step44475 : Forces 13 101 9 [2,1,0,0,5,8,0,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step91661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91662⟩, step91663⟩, True.intro⟩, True.intro⟩, step91664⟩, step91665⟩, True.intro⟩, step91666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91667 : Forces 13 101 10 [2,1,0,0,5,0,8,0,6,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step91668 : Forces 13 101 10 [2,1,9,0,5,0,8,0,6,0,7,4] [] Required := by
  refine priced 9 [(1,p 0x1931492a4a0e44831468a41852082902),(2,p 0x14a508420318c)] ?_
  decide +kernel

theorem step91669 : Forces 13 101 10 [2,1,0,9,5,0,8,0,6,0,7,4] [] Required := by
  refine priced 10001 [(769,p 0x1931492e520e4c831439882c518828c2),(385,p 0x1931492a4a0e44731439882c518820c2),(384,p 0xa528318c)] ?_
  decide +kernel

theorem step155109 : Forces 13 101 11 [2,1,0,0,5,9,8,0,6,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step155110 : Forces 13 101 11 [2,1,10,0,5,9,8,0,6,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155111 : Forces 13 101 11 [2,1,0,10,5,9,8,0,6,0,7,4] [] Required := by
  refine priced 9997 [(833,p 0x64c524c9483894184a0a34618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step155112 : Forces 13 101 11 [2,1,0,0,5,9,8,10,6,0,7,4] [] Required := by
  refine priced 9996 [(312,p 0x326292314816a38f34618828c2),(625,p 0x326292314814a38f2c518828c2),(313,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step155113 : Forces 13 101 11 [2,1,0,0,5,9,8,0,6,10,7,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step91670 : Forces 13 101 10 [2,1,0,0,5,9,8,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step155109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155110⟩, step155111⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155112⟩, True.intro⟩, step155113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91671 : Forces 13 101 10 [2,1,0,0,5,0,8,9,6,0,7,4] [] Required := by
  refine priced 10001 [(309,p 0x19314918a40b51c992628f2c518828c2),(413,p 0x19314916a40a51c992628f2c518828c2),(309,p 0x19314916a40a51c990628d2c518828c2),(103,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step155114 : Forces 13 101 11 [2,1,0,0,5,0,8,0,6,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step155115 : Forces 13 101 11 [2,1,10,0,5,0,8,0,6,9,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155116 : Forces 13 101 11 [2,1,0,10,5,0,8,0,6,9,7,4] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step155117 : Forces 13 101 11 [2,1,0,0,5,10,8,0,6,9,7,4] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step155118 : Forces 13 101 11 [2,1,0,0,5,0,8,10,6,9,7,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step91672 : Forces 13 101 10 [2,1,0,0,5,0,8,0,6,9,7,4] [] Required := by
  refine splitGap ?_ step155114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155115⟩, step155116⟩, True.intro⟩, step155117⟩, True.intro⟩, step155118⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44476 : Forces 13 101 9 [2,1,0,0,5,0,8,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step91667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91668⟩, step91669⟩, True.intro⟩, step91670⟩, True.intro⟩, step91671⟩, True.intro⟩, step91672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44477 : Forces 13 101 9 [2,1,0,0,5,0,0,8,6,0,7,4] [] Required := by
  refine priced 10003 [(417,p 0x32629231482a992628f2c518828c2),(625,p 0x326292314826990628d2c518828c2),(208,p 0x294a2268c62891c318818c2),(417,p 0x318c)] ?_
  decide +kernel

theorem step44478 : Forces 13 101 9 [2,1,0,0,5,0,0,0,6,8,7,4] [] Required := by
  refine priced 10002 [(667,p 0xcaa88e628f2c518828c2),(666,p 0x9a278e628d1c318818c2),(667,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step19775 : Forces 13 101 8 [2,1,0,0,5,0,0,0,6,0,7,4] [] Required := by
  refine splitGap ?_ step44472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44473⟩, step44474⟩, True.intro⟩, step44475⟩, step44476⟩, step44477⟩, True.intro⟩, step44478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8990 : Forces 13 101 7 [2,1,0,0,5,0,0,0,6,0,0,4] [] Required := by
  refine splitGap ?_ step19768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19769⟩, step19770⟩, True.intro⟩, step19771⟩, step19772⟩, step19773⟩, True.intro⟩, step19774⟩, step19775⟩, True.intro⟩
  decide +kernel

end Pure13L101
