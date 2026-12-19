import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2298 : Forces 13 101 6 [1,3,0,0,0,0,0,0,2,5,0,0] [] Required := by
  refine priced 10002 [(139,p 0x659316a18b4995d54cf34618830c2),(139,p 0x659316a18b49955344f2c518828c2),(278,p 0x659316a18b4975513cd24418820c2),(138,p 0x659316a18b4974d13cd24418820c2),(278,p 0x659316a18b4934d13cd24418820c2),(417,p 0x659316a18b4934cf3cd24418820c2),(139,p 0x6592d6a16b4933cf3491c318818c2)] ?_
  decide +kernel

theorem step2299 : Forces 13 101 6 [1,3,0,0,0,0,0,0,2,0,5,0] [] Required := by
  refine priced 10002 [(417,p 0x64c62cc98a4995d34cf34618830c2),(416,p 0x64c62cc98a4954d33cd2c418820c2),(209,p 0x64c62cc98a4934cf3cb24418820c2),(208,p 0x64c62cc98a4934cf3cb24318818c2)] ?_
  decide +kernel

theorem step6008 : Forces 13 101 7 [1,3,0,0,0,0,0,0,2,0,0,5] [6] Required := by
  refine priced 18 [(1,p 0x32c98a4994d344f2c518828c2),(1,p 0x32c98a4934d13cd24418820c2),(1,p 0xc98a51344f34b1c318818c2)] ?_
  decide +kernel

theorem step6009 : Forces 13 101 7 [1,3,6,0,0,0,0,0,2,0,0,5] [] Required := by
  refine priced 10003 [(625,p 0x1964c524ba699e68a41852082902),(313,p 0x1964c524aa699e68a41852082902),(312,p 0x1964c524aa699e58841842082102),(313,p 0x65529492679e314a),(625,p 0xc5ac79a294a)] ?_
  decide +kernel

theorem step6010 : Forces 13 101 7 [1,3,0,6,0,0,0,0,2,0,0,5] [] Required := by
  refine priced 10000 [(667,p 0x1964c524ca69a239482c518828c2),(666,p 0x1964c5249a689e314824418820c2)] ?_
  decide +kernel

theorem step13007 : Forces 13 101 8 [1,3,0,0,6,0,0,0,2,0,0,5] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca6990628f2c518828c2),(1,p 0x1964c5249a688e628d24418820c2),(1,p 0x64c5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step13008 : Forces 13 101 8 [1,3,7,0,6,0,0,0,2,0,0,5] [] Required := by
  refine priced 9998 [(714,p 0xcb262926554c931478c41852082902),(238,p 0xcb262925d33c731468a41852082902),(477,p 0x65529491e318c),(476,p 0x2d6b1e318c)] ?_
  decide +kernel

theorem step13009 : Forces 13 101 8 [1,3,0,7,6,0,0,0,2,0,0,5] [] Required := by
  refine priced 10000 [(667,p 0xcb262926534c831439882c518828c2),(666,p 0xcb262924d3447314318824418820c2)] ?_
  decide +kernel

theorem step13010 : Forces 13 101 8 [1,3,0,0,6,7,0,0,2,0,0,5] [] Required := by
  refine priced 10002 [(263,p 0xcb2629265528e612728f3c618830c2),(439,p 0xcb2629265528e612728f34618830c2),(87,p 0xcb262924cf1ce60e728d1c318818c2),(351,p 0xcb25a924cf1ce60e72891c318818c2)] ?_
  decide +kernel

theorem step13011 : Forces 13 101 8 [1,3,0,0,6,0,7,0,2,0,0,5] [] Required := by
  refine priced 10001 [(541,p 0xcb262925ca41c992628f34518828c2),(270,p 0xcb2629254941c98e628d2c518828c2),(540,p 0xcb262924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step13012 : Forces 13 101 8 [1,3,0,0,6,0,0,7,2,0,0,5] [] Required := by
  refine priced 10 [(1,p 0xcb2629231482a992628d34518828c2)] ?_
  decide +kernel

theorem step13013 : Forces 13 101 8 [1,3,0,0,6,0,0,0,2,7,0,5] [] Required := by
  refine priced 9998 [(227,p 0xc98b50c5a4caea94628f34618830c2),(398,p 0xc98b50c5a4ca6990628f2c518828c2),(170,p 0xc98b50c5a4aa678e628d2c418820c2),(114,p 0xc98b50c5a4aa678e628b24318818c2),(171,p 0xc98b50c5a4a9e78e628b24318818c2),(340,p 0xc98b50c5a499e78c628b24318818c2)] ?_
  decide +kernel

theorem step28422 : Forces 13 101 9 [1,3,0,0,6,0,0,0,2,0,7,5] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step28423 : Forces 13 101 9 [1,3,8,0,6,0,0,0,2,0,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step28424 : Forces 13 101 9 [1,3,0,8,6,0,0,0,2,0,7,5] [] Required := by
  refine priced 10000 [(889,p 0x3262926534c831439882c518828c2),(222,p 0x3262925533c731439882c518828c2),(222,p 0x1529491e318c)] ?_
  decide +kernel

theorem step28425 : Forces 13 101 9 [1,3,0,0,6,8,0,0,2,0,7,5] [] Required := by
  refine priced 10000 [(686,p 0x32629265524e612728f34618830c2),(294,p 0x3262924d31ce60e728b1c318818c2),(196,p 0x325a924cf1ce60e728b1c318818c2),(99,p 0x172d492678e73091c318818c2)] ?_
  decide +kernel

theorem step60875 : Forces 13 101 10 [1,3,0,0,6,0,8,0,2,0,7,5] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step60876 : Forces 13 101 10 [1,3,9,0,6,0,8,0,2,0,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step60877 : Forces 13 101 10 [1,3,0,9,6,0,8,0,2,0,7,5] [] Required := by
  refine priced 16 [(1,p 0x1931492a520e4c831439882c518828c2),(1,p 0x1931492a520e44731439882c418820c2)] ?_
  decide +kernel

theorem step113495 : Forces 13 101 11 [1,3,0,0,6,9,8,0,2,0,7,5] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step181238 : Forces 13 101 12 [1,3,10,0,6,9,8,0,2,0,7,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step181239 : Forces 13 101 12 [1,3,10,11,6,9,8,0,2,0,7,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step181240 : Forces 13 101 12 [1,3,10,0,6,9,8,11,2,0,7,5] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step181241 : Forces 13 101 12 [1,3,10,0,6,9,8,0,2,11,7,5] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step113496 : Forces 13 101 11 [1,3,10,0,6,9,8,0,2,0,7,5] [] Required := by
  refine splitGap ?_ step181238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181239⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181240⟩, True.intro⟩, step181241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113497 : Forces 13 101 11 [1,3,0,10,6,9,8,0,2,0,7,5] [] Required := by
  refine priced 10001 [(435,p 0x64c524c9483894184a0a34618828c2),(217,p 0x32629254941c4a0c2c518820c2),(218,p 0x32629254941c4a0c24418820c2),(434,p 0x193149264a0e24418818c2)] ?_
  decide +kernel

theorem step113498 : Forces 13 101 11 [1,3,0,0,6,9,8,10,2,0,7,5] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step113499 : Forces 13 101 11 [1,3,0,0,6,9,8,0,2,10,7,5] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step60878 : Forces 13 101 10 [1,3,0,0,6,9,8,0,2,0,7,5] [] Required := by
  refine splitGap ?_ step113495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113496⟩, step113497⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113498⟩, True.intro⟩, step113499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60879 : Forces 13 101 10 [1,3,0,0,6,0,8,9,2,0,7,5] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c990628d2c518828c2),(1,p 0x18c61218c6),(1,p 0x318c)] ?_
  decide +kernel

theorem step60880 : Forces 13 101 10 [1,3,0,0,6,0,8,0,2,9,7,5] [] Required := by
  refine priced 11 [(1,p 0x54a41c88e628f2c418820c2),(1,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step28426 : Forces 13 101 9 [1,3,0,0,6,0,8,0,2,0,7,5] [] Required := by
  refine splitGap ?_ step60875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60876⟩, step60877⟩, True.intro⟩, step60878⟩, True.intro⟩, step60879⟩, True.intro⟩, step60880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28427 : Forces 13 101 9 [1,3,0,0,6,0,0,8,2,0,7,5] [] Required := by
  refine priced 10003 [(256,p 0x32629231482a992628f34518828c2),(257,p 0x32629231482a992628d34518828c2),(256,p 0x32629231482a992628d2c518828c2),(257,p 0x326292314826990628d2c518828c2),(256,p 0x631818c6)] ?_
  decide +kernel

theorem step28428 : Forces 13 101 9 [1,3,0,0,6,0,0,0,2,8,7,5] [] Required := by
  refine priced 18 [(1,p 0xca6990628f2c518828c2),(1,p 0x9a688e628d24418820c2),(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step13014 : Forces 13 101 8 [1,3,0,0,6,0,0,0,2,0,7,5] [] Required := by
  refine splitGap ?_ step28422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28423⟩, step28424⟩, True.intro⟩, step28425⟩, step28426⟩, step28427⟩, True.intro⟩, step28428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6011 : Forces 13 101 7 [1,3,0,0,6,0,0,0,2,0,0,5] [] Required := by
  refine splitGap ?_ step13007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13008⟩, step13009⟩, True.intro⟩, step13010⟩, step13011⟩, step13012⟩, True.intro⟩, step13013⟩, step13014⟩, True.intro⟩
  decide +kernel

theorem step13015 : Forces 13 101 8 [1,3,0,0,0,6,0,0,2,0,0,5] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca649cc44f2c518828c2),(1,p 0x1964c5249a641cc3cd24418820c2),(1,p 0x64c5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step13016 : Forces 13 101 8 [1,3,7,0,0,6,0,0,2,0,0,5] [] Required := by
  refine priced 10001 [(111,p 0xcb2629265728e62678c41862083102),(611,p 0xcb262925d324e61e68c41852082902),(445,p 0xcb2629255324e61e58841842082102),(222,p 0xcae52924cf1ce61a2108),(722,p 0x16b58739c294a)] ?_
  decide +kernel

theorem step13017 : Forces 13 101 8 [1,3,0,7,0,6,0,0,2,0,0,5] [] Required := by
  refine priced 8 [(1,p 0xcb262925d324e61e394834418820c2)] ?_
  decide +kernel

theorem step13018 : Forces 13 101 8 [1,3,0,0,7,6,0,0,2,0,0,5] [] Required := by
  refine priced 10002 [(263,p 0xcb2629265528e612728f3c618830c2),(439,p 0xcb2629265528e612728f34618830c2),(87,p 0xcb262924cf1ce60e728d1c318818c2),(351,p 0xcb25a924cf1ce60e72891c318818c2)] ?_
  decide +kernel

theorem step13019 : Forces 13 101 8 [1,3,0,0,0,6,7,0,2,0,0,5] [] Required := by
  refine priced 7 [(1,p 0xcb2629254941c4a0c3cd2c418820c2)] ?_
  decide +kernel

theorem step13020 : Forces 13 101 8 [1,3,0,0,0,6,0,7,2,0,0,5] [] Required := by
  refine priced 10000 [(106,p 0xcb2629231482a51cc4d134618830c2),(476,p 0xcb2629231482a49cc44d34518828c2),(476,p 0xcb262922d482649cc44d2c418820c2),(53,p 0xcb2529229482649cc34d24418820c2),(106,p 0xc5ac41ce2c91c318818c2)] ?_
  decide +kernel

theorem step13021 : Forces 13 101 8 [1,3,0,0,0,6,0,0,2,7,0,5] [] Required := by
  refine priced 9998 [(305,p 0xc98b50c5a4cae51cc54f3c618830c2),(77,p 0xc98b50c5a4caa49cc44f2c518828c2),(76,p 0xc98b50c5a4aaa49cc3cd2c418820c2),(76,p 0xc98b50c5a4aa649cc3cd2c418820c2),(382,p 0xc98b50c5a4aa641cc3cd24418820c2),(76,p 0xc98b50c5a49a641cc3cd24418820c2),(382,p 0xc98b50c5a499e39cc34b24318818c2)] ?_
  decide +kernel

theorem step28429 : Forces 13 101 9 [1,3,0,0,0,6,0,0,2,0,7,5] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step28430 : Forces 13 101 9 [1,3,8,0,0,6,0,0,2,0,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step28431 : Forces 13 101 9 [1,3,0,8,0,6,0,0,2,0,7,5] [] Required := by
  refine priced 51 [(1,p 0x32629265728e626394834618830c2),(2,p 0x3262925d324e61e39482c518828c2),(1,p 0x32629255324e61e39482c418820c2),(2,p 0x32629255324e61e31482c418820c2)] ?_
  decide +kernel

theorem step60881 : Forces 13 101 10 [1,3,0,0,8,6,0,0,2,0,7,5] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step60882 : Forces 13 101 10 [1,3,9,0,8,6,0,0,2,0,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step60883 : Forces 13 101 10 [1,3,0,9,8,6,0,0,2,0,7,5] [] Required := by
  refine priced 10001 [(435,p 0x19314932a92730939439c834618828c2),(217,p 0xc98a4954c939839ca2c518820c2),(218,p 0xc98a4954c939839ca24418820c2),(434,p 0xc98a4934c739839ca24418818c2)] ?_
  decide +kernel

theorem step113500 : Forces 13 101 11 [1,3,0,0,8,6,9,0,2,0,7,5] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step113501 : Forces 13 101 11 [1,3,10,0,8,6,9,0,2,0,7,5] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step113502 : Forces 13 101 11 [1,3,0,10,8,6,9,0,2,0,7,5] [] Required := by
  refine priced 10001 [(435,p 0x64c524c9483894184a0a34618828c2),(217,p 0x32629254941c4a0c2c518820c2),(218,p 0x32629254941c4a0c24418820c2),(434,p 0x193149264a0e24418818c2)] ?_
  decide +kernel

theorem step113503 : Forces 13 101 11 [1,3,0,0,8,6,9,10,2,0,7,5] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step113504 : Forces 13 101 11 [1,3,0,0,8,6,9,0,2,10,7,5] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step60884 : Forces 13 101 10 [1,3,0,0,8,6,9,0,2,0,7,5] [] Required := by
  refine splitGap ?_ step113500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113501⟩, step113502⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113503⟩, True.intro⟩, step113504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60885 : Forces 13 101 10 [1,3,0,0,8,6,0,9,2,0,7,5] [] Required := by
  refine priced 10 [(1,p 0x19314918a41524e612728d34518828c2)] ?_
  decide +kernel

theorem step60886 : Forces 13 101 10 [1,3,0,0,8,6,0,0,2,9,7,5] [] Required := by
  refine priced 3 [(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step28432 : Forces 13 101 9 [1,3,0,0,8,6,0,0,2,0,7,5] [] Required := by
  refine splitGap ?_ step60881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60882⟩, step60883⟩, True.intro⟩, True.intro⟩, step60884⟩, step60885⟩, True.intro⟩, step60886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28433 : Forces 13 101 9 [1,3,0,0,0,6,8,0,2,0,7,5] [] Required := by
  refine priced 10000 [(215,p 0x3262925ca41c4a0c4cf34618830c2),(753,p 0x32629254941c4a0c3cd24418820c2),(430,p 0x3262924c941c420c3cd24418820c2),(107,p 0x54a5244a103491c318818c2)] ?_
  decide +kernel

theorem step28434 : Forces 13 101 9 [1,3,0,0,0,6,0,8,2,0,7,5] [] Required := by
  refine priced 9999 [(127,p 0x32629231482a49cc4cf2c518828c2),(632,p 0x32629231482649cc44f2c518828c2),(127,p 0x32629231482649cc44d2c418820c2),(63,p 0x32629231482649cc44d24418820c2),(127,p 0x325a922d482649cc44d24418820c2),(63,p 0x325a922d482649cc34d24418820c2)] ?_
  decide +kernel

theorem step28435 : Forces 13 101 9 [1,3,0,0,0,6,0,0,2,8,7,5] [] Required := by
  refine priced 18 [(1,p 0xca649cc44f2c518828c2),(1,p 0x9a641cc3cd24418820c2),(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step13022 : Forces 13 101 8 [1,3,0,0,0,6,0,0,2,0,7,5] [] Required := by
  refine splitGap ?_ step28429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28430⟩, step28431⟩, step28432⟩, True.intro⟩, step28433⟩, step28434⟩, True.intro⟩, step28435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6012 : Forces 13 101 7 [1,3,0,0,0,6,0,0,2,0,0,5] [] Required := by
  refine splitGap ?_ step13015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13016⟩, step13017⟩, step13018⟩, True.intro⟩, step13019⟩, step13020⟩, True.intro⟩, step13021⟩, step13022⟩, True.intro⟩
  decide +kernel

theorem step13023 : Forces 13 101 8 [1,3,0,0,0,0,6,0,2,0,0,5] [7] Required := by
  refine priced 18 [(1,p 0x1964c524c92839344f2c518828c2),(1,p 0x1964c52499283913cd24418820c2),(1,p 0x64c528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step13024 : Forces 13 101 8 [1,3,7,0,0,0,6,0,2,0,0,5] [] Required := by
  refine priced 10002 [(588,p 0xcb2629254a41c9a278a41852082902),(785,p 0xcb262924c941c89e58841842082102),(196,p 0xcae52924c941c79e2108),(392,p 0xb5ac294a)] ?_
  decide +kernel

theorem step13025 : Forces 13 101 8 [1,3,0,7,0,0,6,0,2,0,0,5] [] Required := by
  refine priced 16 [(1,p 0xcb2629254a41c99e39482c518828c2),(1,p 0xcb2629254a41c99e39482c418820c2)] ?_
  decide +kernel

theorem step13026 : Forces 13 101 8 [1,3,0,0,7,0,6,0,2,0,0,5] [] Required := by
  refine priced 10001 [(541,p 0xcb262925ca41c992628f34518828c2),(270,p 0xcb2629254941c98e628d2c518828c2),(540,p 0xcb262924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step13027 : Forces 13 101 8 [1,3,0,0,0,7,6,0,2,0,0,5] [] Required := by
  refine priced 7 [(1,p 0xcb2629254941c4a0c3cd2c418820c2)] ?_
  decide +kernel

theorem step13028 : Forces 13 101 8 [1,3,0,0,0,0,6,7,2,0,0,5] [] Required := by
  refine priced 10003 [(194,p 0xcb26292314818a3954d13c518828c2),(583,p 0xcb26292314818a3934cf2c518828c2),(485,p 0xc94a5112c91c318818c2),(388,p 0x62d62c91c318818c2)] ?_
  decide +kernel

theorem step13029 : Forces 13 101 8 [1,3,0,0,0,0,6,0,2,7,0,5] [] Required := by
  refine priced 10002 [(417,p 0xc98b50c5a4a9483933cf2c518828c2),(139,p 0xc98b50c5a4a9483933cf2c418820c2),(277,p 0xc98b50c5a4a9483913cd2c418820c2),(278,p 0xc98b50c5a499283913cd24418820c2),(556,p 0xc98b50c5a4992838f3cb1c318818c2)] ?_
  decide +kernel

theorem step28436 : Forces 13 101 9 [1,3,0,0,0,0,6,0,2,0,7,5] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step28437 : Forces 13 101 9 [1,3,8,0,0,0,6,0,2,0,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step28438 : Forces 13 101 9 [1,3,0,8,0,0,6,0,2,0,7,5] [] Required := by
  refine priced 16 [(1,p 0x3262925ca41c99e39482c518828c2),(1,p 0x32629254941c99e39482c418820c2)] ?_
  decide +kernel

theorem step60887 : Forces 13 101 10 [1,3,0,0,8,0,6,0,2,0,7,5] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step60888 : Forces 13 101 10 [1,3,9,0,8,0,6,0,2,0,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step60889 : Forces 13 101 10 [1,3,0,9,8,0,6,0,2,0,7,5] [] Required := by
  refine priced 16 [(1,p 0x1931492a520e4c831439882c518828c2),(1,p 0x1931492a520e44731439882c418820c2)] ?_
  decide +kernel

theorem step113505 : Forces 13 101 11 [1,3,0,0,8,9,6,0,2,0,7,5] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step181242 : Forces 13 101 12 [1,3,10,0,8,9,6,0,2,0,7,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step181243 : Forces 13 101 12 [1,3,10,11,8,9,6,0,2,0,7,5] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step181244 : Forces 13 101 12 [1,3,10,0,8,9,6,11,2,0,7,5] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step181245 : Forces 13 101 12 [1,3,10,0,8,9,6,0,2,11,7,5] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step113506 : Forces 13 101 11 [1,3,10,0,8,9,6,0,2,0,7,5] [] Required := by
  refine splitGap ?_ step181242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181243⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181244⟩, True.intro⟩, step181245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113507 : Forces 13 101 11 [1,3,0,10,8,9,6,0,2,0,7,5] [] Required := by
  refine priced 9997 [(370,p 0x64c524b948389418420a2c418820c2),(741,p 0x3262924c941c4a0c2c418820c2),(370,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step113508 : Forces 13 101 11 [1,3,0,0,8,9,6,10,2,0,7,5] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step113509 : Forces 13 101 11 [1,3,0,0,8,9,6,0,2,10,7,5] [] Required := by
  refine collision 8 10 10 12 12 ?_
  decide +kernel

theorem step60890 : Forces 13 101 10 [1,3,0,0,8,9,6,0,2,0,7,5] [] Required := by
  refine splitGap ?_ step113505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113506⟩, step113507⟩, True.intro⟩, True.intro⟩, True.intro⟩, step113508⟩, True.intro⟩, step113509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60891 : Forces 13 101 10 [1,3,0,0,8,0,6,9,2,0,7,5] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c990628d2c518828c2),(1,p 0x18c61218c6),(1,p 0x318c)] ?_
  decide +kernel

theorem step60892 : Forces 13 101 10 [1,3,0,0,8,0,6,0,2,9,7,5] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step28439 : Forces 13 101 9 [1,3,0,0,8,0,6,0,2,0,7,5] [] Required := by
  refine splitGap ?_ step60887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60888⟩, step60889⟩, True.intro⟩, step60890⟩, True.intro⟩, step60891⟩, True.intro⟩, step60892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28440 : Forces 13 101 9 [1,3,0,0,0,8,6,0,2,0,7,5] [] Required := by
  refine priced 7 [(1,p 0x32629254941c4a0c3cd2c418820c2)] ?_
  decide +kernel

theorem step28441 : Forces 13 101 9 [1,3,0,0,0,0,6,8,2,0,7,5] [] Required := by
  refine priced 10000 [(556,p 0x19314918a41344d2c518828c2),(555,p 0x19314918a41344d2c418820c2),(1111,p 0x1a59218c6)] ?_
  decide +kernel

theorem step28442 : Forces 13 101 9 [1,3,0,0,0,0,6,0,2,8,7,5] [] Required := by
  refine priced 18 [(1,p 0xc92839344f2c518828c2),(1,p 0x99283913cd24418820c2),(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step13030 : Forces 13 101 8 [1,3,0,0,0,0,6,0,2,0,7,5] [] Required := by
  refine splitGap ?_ step28436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28437⟩, step28438⟩, step28439⟩, step28440⟩, True.intro⟩, step28441⟩, True.intro⟩, step28442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6013 : Forces 13 101 7 [1,3,0,0,0,0,6,0,2,0,0,5] [] Required := by
  refine splitGap ?_ step13023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13024⟩, step13025⟩, step13026⟩, step13027⟩, True.intro⟩, step13028⟩, True.intro⟩, step13029⟩, step13030⟩, True.intro⟩
  decide +kernel

theorem step6014 : Forces 13 101 7 [1,3,0,0,0,0,0,6,2,0,0,5] [] Required := by
  refine priced 5002 [(54,p 0x1964c52462906554d134618830c2),(40,p 0x1964c52462905534cf34618830c2),(390,p 0x1964c524629055344d2c518828c2),(121,p 0x62d644d2c91c318818c2)] ?_
  decide +kernel

theorem step6015 : Forces 13 101 7 [1,3,0,0,0,0,0,0,2,6,0,5] [] Required := by
  refine priced 9999 [(61,p 0x19316a18b49965754f34618830c2),(122,p 0x19316a18b4995d54cf34618830c2),(61,p 0x19316a18b4995d54cf34518828c2),(1036,p 0x19316a18b4954cf3cd24418820c2),(244,p 0x19316a18b4954cf3cb24318818c2),(244,p 0x79a294a)] ?_
  decide +kernel

end Pure13L101
