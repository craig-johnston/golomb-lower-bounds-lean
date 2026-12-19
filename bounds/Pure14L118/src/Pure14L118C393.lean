import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step1528 : Forces 14 118 7 [1,3,0,0,0,0,0,0,0,6,5,0,2] [] Required := by
  refine priced 10002 [(536,p 0x6cd62c6b146d755344f34518828c2),(238,p 0x6cd62c6b145d74d144d2c418820c2),(238,p 0x6cd62c6b145d54513cb24418820c2),(59,p 0x6cd62c6b145534513cb24318818c2),(60,p 0x6cd62c6b1455345134b24318818c2),(179,p 0x6cd62c6b1455345134b1c318818c2),(178,p 0x6cd62c6b1455144f34b1c318818c2)] ?_
  decide +kernel

theorem step3462 : Forces 14 118 8 [1,3,0,0,0,0,0,0,0,0,5,6,2] [7] Required := by
  refine priced 58 [(4,p 0x1b6d755344f34518828c2),(2,p 0x1b5554d13cd24418820c2),(2,p 0x154d344f3491c318818c2)] ?_
  decide +kernel

theorem step3463 : Forces 14 118 8 [1,3,7,0,0,0,0,0,0,0,5,6,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step3464 : Forces 14 118 8 [1,3,0,7,0,0,0,0,0,0,5,6,2] [] Required := by
  refine priced 10002 [(1667,p 0xdaa9a279a294824418820c2),(1666,p 0x2a9a279a294a),(3334,p 0x9a279a294a)] ?_
  decide +kernel

theorem step17216 : Forces 14 118 10 [1,3,0,0,7,0,0,0,0,0,5,6,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6baa990628f34518828c2),(2,p 0xdaaaa688e628d24418820c2),(2,p 0xaa69a278c62891c318818c2)] ?_
  decide +kernel

theorem step17217 : Forces 14 118 10 [1,3,9,0,7,0,0,0,0,0,5,6,2] [] Required := by
  refine collision 0 3 10 13 13 ?_
  decide +kernel

theorem step17218 : Forces 14 118 10 [1,3,0,9,7,0,0,0,0,0,5,6,2] [] Required := by
  refine priced 20 [(1,p 0x6db5d344831439882c518828c2),(1,p 0x6d955344731431882c518828c2),(2,p 0x55344f34631418c6),(2,p 0x2689e318c),(2,p 0x2239ce)] ?_
  decide +kernel

theorem step17219 : Forces 14 118 10 [1,3,0,0,7,9,0,0,0,0,5,6,2] [] Required := by
  refine priced 10001 [(1429,p 0x32aa688e730b1c318818c2),(1428,p 0xaa688e738b1c318818c2),(1429,p 0x154d11ce71218c6),(1428,p 0x55344739c2108),(1429,p 0x1344739c2108)] ?_
  decide +kernel

theorem step31406 : Forces 14 118 11 [1,3,0,0,7,0,9,0,0,0,5,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c990628f34518828c2),(2,p 0x6d554941c88e628d24418820c2),(2,p 0x5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step31407 : Forces 14 118 11 [1,3,10,0,7,0,9,0,0,0,5,6,2] [] Required := by
  refine collision 1 3 10 13 13 ?_
  decide +kernel

theorem step31408 : Forces 14 118 11 [1,3,0,10,7,0,9,0,0,0,5,6,2] [] Required := by
  refine priced 9 [(1,p 0x36daa4a0e44831439882c518828c2),(1,p 0x4c8420318c)] ?_
  decide +kernel

theorem step31409 : Forces 14 118 11 [1,3,0,0,7,10,9,0,0,0,5,6,2] [] Required := by
  refine priced 10003 [(556,p 0x36daa4a0e210610828f2c518828c2),(555,p 0xdaa990838b1c318818c2),(1111,p 0xba6990838b1c318818c2),(1111,p 0x4c84202108)] ?_
  decide +kernel

theorem step31410 : Forces 14 118 11 [1,3,0,0,7,0,9,10,0,0,5,6,2] [] Required := by
  refine priced 10001 [(1667,p 0x174c94a078c628b1c318818c2),(1666,p 0x5d325280c630b1c318818c2),(3334,p 0xa9294863182108)] ?_
  decide +kernel

theorem step98726 : Forces 14 118 13 [1,3,0,0,7,0,9,0,10,0,5,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step98727 : Forces 14 118 13 [1,3,12,0,7,0,9,0,10,0,5,6,2] [] Required := by
  refine priced 5 [(1,p 0x2d4a26420e3c63142108),(1,p 0x2d4a1084063182108),(1,p 0x294a1084063182108)] ?_
  decide +kernel

theorem step98728 : Forces 14 118 13 [1,3,0,12,7,0,9,0,10,0,5,6,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e44731431882c518828c2),(3,p 0x8420318c)] ?_
  decide +kernel

theorem step165063 : Forces 14 118 15 [1,3,0,0,7,12,9,0,10,0,5,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step165064 : Forces 14 118 15 [1,3,14,0,7,12,9,0,10,0,5,6,2] [] Required := by
  refine priced 2 [(1,p 0x5a9444841c2908)] ?_
  decide +kernel

theorem step165065 : Forces 14 118 15 [1,3,0,14,7,12,9,0,10,0,5,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step165066 : Forces 14 118 15 [1,3,0,0,7,12,9,14,10,0,5,6,2] [] Required := by
  refine priced 9 [(1,p 0xd94a48b1c318818c2),(2,p 0x16a50b1c318818c2)] ?_
  decide +kernel

theorem step165067 : Forces 14 118 15 [1,3,0,0,7,12,9,0,10,14,5,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step139770 : Forces 14 118 14 [1,3,0,0,7,12,9,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step165063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165064⟩, step165065⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165066⟩, True.intro⟩, step165067⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98729 : Forces 14 118 13 [1,3,0,0,7,12,9,0,10,0,5,6,2] [] Required := by
  refine advance 10 13 ?_ step139770
  decide +kernel

theorem step165068 : Forces 14 118 15 [1,3,0,0,7,0,9,12,10,0,5,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step165069 : Forces 14 118 15 [1,3,14,0,7,0,9,12,10,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step165070 : Forces 14 118 15 [1,3,0,14,7,0,9,12,10,0,5,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step165071 : Forces 14 118 15 [1,3,0,0,7,14,9,12,10,0,5,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step165072 : Forces 14 118 15 [1,3,0,0,7,0,9,12,10,14,5,6,2] [] Required := by
  refine priced 9999 [(593,p 0x990628f2c518828c2),(85,p 0x98e628d2c418820c2),(169,p 0x98e628d24418820c2),(170,p 0x88e628d24418820c2),(169,p 0x78c628b24318818c2),(424,p 0x78c628b1c318818c2),(85,p 0x18c61218c6)] ?_
  decide +kernel

theorem step139771 : Forces 14 118 14 [1,3,0,0,7,0,9,12,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step165068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165069⟩, step165070⟩, True.intro⟩, step165071⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165072⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98730 : Forces 14 118 13 [1,3,0,0,7,0,9,12,10,0,5,6,2] [] Required := by
  refine advance 10 13 ?_ step139771
  decide +kernel

theorem step98731 : Forces 14 118 13 [1,3,0,0,7,0,9,0,10,12,5,6,2] [] Required := by
  refine priced 10001 [(517,p 0x5ca41c990628f34518828c2),(62,p 0x54941c890628f2c518828c2),(27,p 0x54941c88e628d2c518828c2),(418,p 0x54941c88e628d24418820c2),(27,p 0x4c941c78e628d24418820c2),(10,p 0x4c841c78c628d1c318818c2),(99,p 0x4c841c78c628b1c318818c2),(275,p 0x4c841c78c62891c318818c2),(10,p 0x4c841c68c62891c318818c2),(79,p 0x26420e34631448e18c4),(10,p 0x890838631848e18c4),(179,p 0x1084063182108)] ?_
  decide +kernel

theorem step57698 : Forces 14 118 12 [1,3,0,0,7,0,9,0,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step98726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98727⟩, step98728⟩, True.intro⟩, step98729⟩, True.intro⟩, step98730⟩, True.intro⟩, step98731⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31411 : Forces 14 118 11 [1,3,0,0,7,0,9,0,10,0,5,6,2] [] Required := by
  refine advance 10 12 ?_ step57698
  decide +kernel

theorem step31412 : Forces 14 118 11 [1,3,0,0,7,0,9,0,0,10,5,6,2] [] Required := by
  refine priced 10000 [(476,p 0x1b5ca41c890628f2c518828c2),(1429,p 0x154c841c78e628b1c318818c2),(476,p 0x55121070c630b1c318818c2)] ?_
  decide +kernel

theorem step17220 : Forces 14 118 10 [1,3,0,0,7,0,9,0,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step31406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31407⟩, step31408⟩, True.intro⟩, step31409⟩, True.intro⟩, step31410⟩, step31411⟩, step31412⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17221 : Forces 14 118 10 [1,3,0,0,7,0,0,9,0,0,5,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x5d325282268c628b1c318818c2),(3334,p 0x2a4a523c63182108)] ?_
  decide +kernel

theorem step31413 : Forces 14 118 11 [1,3,0,0,7,0,0,0,9,0,5,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa990628f34518828c2),(2,p 0x6ca524aa688e628d24418820c2),(2,p 0xa5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step31414 : Forces 14 118 11 [1,3,10,0,7,0,0,0,9,0,5,6,2] [] Required := by
  refine collision 1 3 10 13 13 ?_
  decide +kernel

theorem step31415 : Forces 14 118 11 [1,3,0,10,7,0,0,0,9,0,5,6,2] [] Required := by
  refine priced 10 [(1,p 0x366a925d34c831439882c518828c2),(1,p 0x113c631818c6)] ?_
  decide +kernel

theorem step31416 : Forces 14 118 11 [1,3,0,0,7,10,0,0,9,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a5111ce71218c6)] ?_
  decide +kernel

theorem step98732 : Forces 14 118 13 [1,3,0,0,7,0,10,0,9,0,5,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step98733 : Forces 14 118 13 [1,3,12,0,7,0,10,0,9,0,5,6,2] [] Required := by
  refine priced 5 [(1,p 0x2d4a26420e3c63142108),(1,p 0x2d4a1084063182108),(1,p 0x294a1084063182108)] ?_
  decide +kernel

theorem step98734 : Forces 14 118 13 [1,3,0,12,7,0,10,0,9,0,5,6,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e44731431882c518828c2),(3,p 0x8420318c)] ?_
  decide +kernel

theorem step165073 : Forces 14 118 15 [1,3,0,0,7,12,10,0,9,0,5,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step165074 : Forces 14 118 15 [1,3,14,0,7,12,10,0,9,0,5,6,2] [] Required := by
  refine priced 2 [(1,p 0x5a9444841c2908)] ?_
  decide +kernel

theorem step175742 : Forces 14 118 16 [1,3,0,14,7,12,10,0,9,0,5,6,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step175743 : Forces 14 118 16 [1,3,15,14,7,12,10,0,9,0,5,6,2] [] Required := by
  refine collision 2 4 4 7 29 ?_
  decide +kernel

theorem step181971 : Forces 14 118 17 [1,3,0,14,7,12,10,15,9,0,5,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181972 : Forces 14 118 17 [1,3,16,14,7,12,10,15,9,0,5,6,2] [] Required := by
  refine collision 0 4 6 9 34 ?_
  decide +kernel

theorem step181973 : Forces 14 118 17 [1,3,0,14,7,12,10,15,9,16,5,6,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step175744 : Forces 14 118 16 [1,3,0,14,7,12,10,15,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step181971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181972⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181973⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175745 : Forces 14 118 16 [1,3,0,14,7,12,10,0,9,15,5,6,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step165075 : Forces 14 118 15 [1,3,0,14,7,12,10,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step175742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175743⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175744⟩, True.intro⟩, step175745⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165076 : Forces 14 118 15 [1,3,0,0,7,12,10,14,9,0,5,6,2] [] Required := by
  refine priced 10000 [(1667,p 0xc94a48b1c318818c2),(1666,p 0x16a50b1c318818c2)] ?_
  decide +kernel

theorem step165077 : Forces 14 118 15 [1,3,0,0,7,12,10,0,9,14,5,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step139772 : Forces 14 118 14 [1,3,0,0,7,12,10,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step165073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165074⟩, step165075⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165076⟩, True.intro⟩, step165077⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98735 : Forces 14 118 13 [1,3,0,0,7,12,10,0,9,0,5,6,2] [] Required := by
  refine advance 10 13 ?_ step139772
  decide +kernel

theorem step165078 : Forces 14 118 15 [1,3,0,0,7,0,10,12,9,0,5,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step165079 : Forces 14 118 15 [1,3,14,0,7,0,10,12,9,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step165080 : Forces 14 118 15 [1,3,0,14,7,0,10,12,9,0,5,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step165081 : Forces 14 118 15 [1,3,0,0,7,14,10,12,9,0,5,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step165082 : Forces 14 118 15 [1,3,0,0,7,0,10,12,9,14,5,6,2] [] Required := by
  refine priced 10000 [(798,p 0x990628f2c518828c2),(94,p 0x88e628d24418820c2),(235,p 0x88e628b24418820c2),(141,p 0x88e62891c318818c2),(47,p 0x78c62891c318818c2),(93,p 0xe63091c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step139773 : Forces 14 118 14 [1,3,0,0,7,0,10,12,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step165078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165079⟩, step165080⟩, True.intro⟩, step165081⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165082⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98736 : Forces 14 118 13 [1,3,0,0,7,0,10,12,9,0,5,6,2] [] Required := by
  refine advance 10 13 ?_ step139773
  decide +kernel

theorem step98737 : Forces 14 118 13 [1,3,0,0,7,0,10,0,9,12,5,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step57699 : Forces 14 118 12 [1,3,0,0,7,0,10,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step98732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98733⟩, step98734⟩, True.intro⟩, step98735⟩, True.intro⟩, step98736⟩, True.intro⟩, step98737⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31417 : Forces 14 118 11 [1,3,0,0,7,0,10,0,9,0,5,6,2] [] Required := by
  refine advance 10 12 ?_ step57699
  decide +kernel

theorem step31418 : Forces 14 118 11 [1,3,0,0,7,0,0,10,9,0,5,6,2] [] Required := by
  refine priced 10000 [(476,p 0x366a922d482688e628d2c518828c2),(1429,p 0x1729492278c628b1c318818c2),(476,p 0x2d4a2268c628b1c318818c2),(1905,p 0x3c63182108)] ?_
  decide +kernel

theorem step31419 : Forces 14 118 11 [1,3,0,0,7,0,0,0,9,10,5,6,2] [] Required := by
  refine priced 58 [(4,p 0xbaa990628f34518828c2),(2,p 0xaa688e628d24418820c2),(2,p 0x9a278c62891c318818c2)] ?_
  decide +kernel

theorem step17222 : Forces 14 118 10 [1,3,0,0,7,0,0,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step31413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31414⟩, step31415⟩, True.intro⟩, step31416⟩, step31417⟩, step31418⟩, True.intro⟩, step31419⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17223 : Forces 14 118 10 [1,3,0,0,7,0,0,0,0,9,5,6,2] [] Required := by
  refine priced 9999 [(833,p 0x36baa890628f2c518828c2),(834,p 0x2a8a278c628b1c318818c2)] ?_
  decide +kernel

theorem step8356 : Forces 14 118 9 [1,3,0,0,7,0,0,0,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step17216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17217⟩, step17218⟩, True.intro⟩, step17219⟩, step17220⟩, step17221⟩, step17222⟩, step17223⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3465 : Forces 14 118 8 [1,3,0,0,7,0,0,0,0,0,5,6,2] [] Required := by
  refine advance 11 13 ?_ step8356
  decide +kernel

theorem step17224 : Forces 14 118 10 [1,3,0,0,0,7,0,0,0,0,5,6,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6baa49cc44f34518828c2),(2,p 0xdaaaa641cc3cd24418820c2),(2,p 0xaa69a239cc3491c318818c2)] ?_
  decide +kernel

theorem step17225 : Forces 14 118 10 [1,3,9,0,0,7,0,0,0,0,5,6,2] [] Required := by
  refine collision 0 3 10 13 13 ?_
  decide +kernel

theorem step17226 : Forces 14 118 10 [1,3,0,9,0,7,0,0,0,0,5,6,2] [] Required := by
  refine priced 10002 [(833,p 0x6d74d320e61e314824418820c2),(834,p 0x6d74d11ce61a314824418820c2),(2500,p 0x1344739c294a)] ?_
  decide +kernel

theorem step17227 : Forces 14 118 10 [1,3,0,0,9,7,0,0,0,0,5,6,2] [] Required := by
  refine priced 10001 [(1429,p 0x32aa688e730b1c318818c2),(1428,p 0xaa688e738b1c318818c2),(1429,p 0x154d11ce71218c6),(1428,p 0x55344739c2108),(1429,p 0x1344739c2108)] ?_
  decide +kernel

theorem step17228 : Forces 14 118 10 [1,3,0,0,0,7,9,0,0,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x154c842059218c6)] ?_
  decide +kernel

theorem step31420 : Forces 14 118 11 [1,3,0,0,0,7,0,9,0,0,5,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step31421 : Forces 14 118 11 [1,3,10,0,0,7,0,9,0,0,5,6,2] [] Required := by
  refine collision 1 3 10 13 13 ?_
  decide +kernel

theorem step31422 : Forces 14 118 11 [1,3,0,10,0,7,0,9,0,0,5,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x36b92941120e61a314824418820c2),(3333,p 0x12948739c294a)] ?_
  decide +kernel

theorem step31423 : Forces 14 118 11 [1,3,0,0,10,7,0,9,0,0,5,6,2] [] Required := by
  refine priced 4 [(1,p 0x174c94a088e730b1c318818c2),(1,p 0x2e4a521ce71218c6),(1,p 0x94a42108)] ?_
  decide +kernel

theorem step31424 : Forces 14 118 11 [1,3,0,0,0,7,10,9,0,0,5,6,2] [] Required := by
  refine priced 9999 [(339,p 0x36d96940949c4a4c44f2c418820c2),(847,p 0x1b5c94a04a4e3cd24418820c2),(678,p 0xba64a5034b1c318818c2),(170,p 0xaa64a503491c318818c2),(678,p 0x2529162108)] ?_
  decide +kernel

theorem step98738 : Forces 14 118 13 [1,3,0,0,0,7,0,9,10,0,5,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step98739 : Forces 14 118 13 [1,3,12,0,0,7,0,9,10,0,5,6,2] [] Required := by
  refine priced 10001 [(526,p 0x1b2d4914a4111ce61a58841842082102),(2106,p 0x16a5111ce61a2108),(2105,p 0x52941ce71a2108)] ?_
  decide +kernel

theorem step165083 : Forces 14 118 15 [1,3,0,12,0,7,0,9,10,0,5,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step165084 : Forces 14 118 15 [1,3,14,12,0,7,0,9,10,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c294a)] ?_
  decide +kernel

theorem step175746 : Forces 14 118 16 [1,3,0,12,14,7,0,9,10,0,5,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step175747 : Forces 14 118 16 [1,3,15,12,14,7,0,9,10,0,5,6,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step181974 : Forces 14 118 17 [1,3,0,12,14,7,15,9,10,0,5,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181975 : Forces 14 118 17 [1,3,16,12,14,7,15,9,10,0,5,6,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step181976 : Forces 14 118 17 [1,3,0,12,14,7,15,9,10,16,5,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step175748 : Forces 14 118 16 [1,3,0,12,14,7,15,9,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step181974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181975⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181976⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175749 : Forces 14 118 16 [1,3,0,12,14,7,0,9,10,15,5,6,2] [] Required := by
  refine collision 3 5 9 12 26 ?_
  decide +kernel

theorem step165085 : Forces 14 118 15 [1,3,0,12,14,7,0,9,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step175746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175747⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175748⟩, True.intro⟩, True.intro⟩, step175749⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165086 : Forces 14 118 15 [1,3,0,12,0,7,14,9,10,0,5,6,2] [] Required := by
  refine priced 9999 [(833,p 0x36629229481e314824418820c2),(1667,p 0xb528314a1c318818c2)] ?_
  decide +kernel

theorem step165087 : Forces 14 118 15 [1,3,0,12,0,7,0,9,10,14,5,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step139774 : Forces 14 118 14 [1,3,0,12,0,7,0,9,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step165083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165084⟩, True.intro⟩, step165085⟩, True.intro⟩, step165086⟩, True.intro⟩, True.intro⟩, step165087⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98740 : Forces 14 118 13 [1,3,0,12,0,7,0,9,10,0,5,6,2] [] Required := by
  refine advance 10 13 ?_ step139774
  decide +kernel

theorem step98741 : Forces 14 118 13 [1,3,0,0,12,7,0,9,10,0,5,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step98742 : Forces 14 118 13 [1,3,0,0,0,7,12,9,10,0,5,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step98743 : Forces 14 118 13 [1,3,0,0,0,7,0,9,10,12,5,6,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step57700 : Forces 14 118 12 [1,3,0,0,0,7,0,9,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step98738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98739⟩, step98740⟩, step98741⟩, True.intro⟩, step98742⟩, True.intro⟩, True.intro⟩, step98743⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31425 : Forces 14 118 11 [1,3,0,0,0,7,0,9,10,0,5,6,2] [] Required := by
  refine advance 10 12 ?_ step57700
  decide +kernel

theorem step31426 : Forces 14 118 11 [1,3,0,0,0,7,0,9,0,10,5,6,2] [] Required := by
  refine priced 3 [(1,p 0x1525282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step17229 : Forces 14 118 10 [1,3,0,0,0,7,0,9,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step31420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31421⟩, step31422⟩, step31423⟩, True.intro⟩, step31424⟩, True.intro⟩, step31425⟩, step31426⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31427 : Forces 14 118 11 [1,3,0,0,0,7,0,0,9,0,5,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step31428 : Forces 14 118 11 [1,3,10,0,0,7,0,0,9,0,5,6,2] [] Required := by
  refine collision 1 3 10 13 13 ?_
  decide +kernel

theorem step31429 : Forces 14 118 11 [1,3,0,10,0,7,0,0,9,0,5,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x365a924d120e61a314824418820c2),(3333,p 0x44739c294a)] ?_
  decide +kernel

theorem step31430 : Forces 14 118 11 [1,3,0,0,10,7,0,0,9,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a5111ce71218c6)] ?_
  decide +kernel

theorem step31431 : Forces 14 118 11 [1,3,0,0,0,7,10,0,9,0,5,6,2] [] Required := by
  refine priced 33 [(2,p 0x366a9254941c4a0c3cd24418820c2),(2,p 0x365a924c941c420c3cd24418820c2),(3,p 0xa52842103491c318818c2),(6,p 0x2108162108)] ?_
  decide +kernel

theorem step98744 : Forces 14 118 13 [1,3,0,0,0,7,0,10,9,0,5,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step98745 : Forces 14 118 13 [1,3,12,0,0,7,0,10,9,0,5,6,2] [] Required := by
  refine priced 10001 [(526,p 0x1b2d4914a4111ce61a58841842082102),(2106,p 0x16a5111ce61a2108),(2105,p 0x52941ce71a2108)] ?_
  decide +kernel

theorem step165088 : Forces 14 118 15 [1,3,0,12,0,7,0,10,9,0,5,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step165089 : Forces 14 118 15 [1,3,14,12,0,7,0,10,9,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x14a50739c294a)] ?_
  decide +kernel

theorem step175750 : Forces 14 118 16 [1,3,0,12,14,7,0,10,9,0,5,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step175751 : Forces 14 118 16 [1,3,15,12,14,7,0,10,9,0,5,6,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step181977 : Forces 14 118 17 [1,3,0,12,14,7,15,10,9,0,5,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181978 : Forces 14 118 17 [1,3,16,12,14,7,15,10,9,0,5,6,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step181979 : Forces 14 118 17 [1,3,0,12,14,7,15,10,9,16,5,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step175752 : Forces 14 118 16 [1,3,0,12,14,7,15,10,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step181977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181978⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181979⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175753 : Forces 14 118 16 [1,3,0,12,14,7,0,10,9,15,5,6,2] [] Required := by
  refine collision 3 5 9 12 26 ?_
  decide +kernel

theorem step165090 : Forces 14 118 15 [1,3,0,12,14,7,0,10,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step175750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175751⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175752⟩, True.intro⟩, True.intro⟩, step175753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165091 : Forces 14 118 15 [1,3,0,12,0,7,14,10,9,0,5,6,2] [] Required := by
  refine priced 9999 [(833,p 0x36629229481e314824418820c2),(1667,p 0xb528314a1c318818c2)] ?_
  decide +kernel

theorem step165092 : Forces 14 118 15 [1,3,0,12,0,7,0,10,9,14,5,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step139775 : Forces 14 118 14 [1,3,0,12,0,7,0,10,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step165088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165089⟩, True.intro⟩, step165090⟩, True.intro⟩, step165091⟩, True.intro⟩, True.intro⟩, step165092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98746 : Forces 14 118 13 [1,3,0,12,0,7,0,10,9,0,5,6,2] [] Required := by
  refine advance 10 13 ?_ step139775
  decide +kernel

theorem step98747 : Forces 14 118 13 [1,3,0,0,12,7,0,10,9,0,5,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step98748 : Forces 14 118 13 [1,3,0,0,0,7,12,10,9,0,5,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step98749 : Forces 14 118 13 [1,3,0,0,0,7,0,10,9,12,5,6,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step57701 : Forces 14 118 12 [1,3,0,0,0,7,0,10,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step98744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98745⟩, step98746⟩, step98747⟩, True.intro⟩, step98748⟩, True.intro⟩, True.intro⟩, step98749⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31432 : Forces 14 118 11 [1,3,0,0,0,7,0,10,9,0,5,6,2] [] Required := by
  refine advance 10 12 ?_ step57701
  decide +kernel

theorem step31433 : Forces 14 118 11 [1,3,0,0,0,7,0,0,9,10,5,6,2] [] Required := by
  refine priced 58 [(4,p 0xbaa49cc44f34518828c2),(2,p 0xaa641cc3cd24418820c2),(2,p 0x9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step17230 : Forces 14 118 10 [1,3,0,0,0,7,0,0,9,0,5,6,2] [] Required := by
  refine splitGap ?_ step31427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31428⟩, step31429⟩, step31430⟩, True.intro⟩, step31431⟩, step31432⟩, True.intro⟩, step31433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17231 : Forces 14 118 10 [1,3,0,0,0,7,0,0,0,9,5,6,2] [] Required := by
  refine priced 100 [(2,p 0x36aa641cc3cd24418820c2),(3,p 0x36aa241cc3cd24418820c2),(2,p 0x2eaa241cc3cd24418820c2),(1,p 0x2e9a241cc3cd24418820c2),(8,p 0x2e9a241cc3cd24318818c2),(3,p 0x2e9a241cc34d24318818c2),(1,p 0x2a9a241cc34d24318818c2),(1,p 0x2a89e39cc34d24318818c2)] ?_
  decide +kernel

theorem step8357 : Forces 14 118 9 [1,3,0,0,0,7,0,0,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step17224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17225⟩, step17226⟩, step17227⟩, True.intro⟩, step17228⟩, step17229⟩, step17230⟩, step17231⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3466 : Forces 14 118 8 [1,3,0,0,0,7,0,0,0,0,5,6,2] [] Required := by
  refine advance 11 13 ?_ step8357
  decide +kernel

end Pure14L118
