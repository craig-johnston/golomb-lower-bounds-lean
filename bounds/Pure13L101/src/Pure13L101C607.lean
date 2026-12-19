import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step63712 : Forces 13 101 10 [1,4,0,0,7,0,3,0,0,0,2,6] [9] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step117592 : Forces 13 101 11 [1,4,9,0,7,0,3,0,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step117593 : Forces 13 101 11 [1,4,9,10,7,0,3,0,0,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step117594 : Forces 13 101 11 [1,4,9,0,7,10,3,0,0,0,2,6] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step117595 : Forces 13 101 11 [1,4,9,0,7,0,3,10,0,0,2,6] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step187545 : Forces 13 101 12 [1,4,9,0,7,0,3,0,10,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step187546 : Forces 13 101 12 [1,4,9,11,7,0,3,0,10,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step187547 : Forces 13 101 12 [1,4,9,0,7,11,3,0,10,0,2,6] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step187548 : Forces 13 101 12 [1,4,9,0,7,0,3,11,10,0,2,6] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step187549 : Forces 13 101 12 [1,4,9,0,7,0,3,0,10,11,2,6] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step117596 : Forces 13 101 11 [1,4,9,0,7,0,3,0,10,0,2,6] [] Required := by
  refine splitGap ?_ step187545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187546⟩, True.intro⟩, step187547⟩, True.intro⟩, step187548⟩, True.intro⟩, step187549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117597 : Forces 13 101 11 [1,4,9,0,7,0,3,0,0,10,2,6] [] Required := by
  refine priced 5 [(1,p 0x2e990838f1cc5162906),(1,p 0x2689083863182108)] ?_
  decide +kernel

theorem step63713 : Forces 13 101 10 [1,4,9,0,7,0,3,0,0,0,2,6] [] Required := by
  refine splitGap ?_ step117592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step117593⟩, True.intro⟩, step117594⟩, True.intro⟩, step117595⟩, step117596⟩, step117597⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117598 : Forces 13 101 11 [1,4,0,9,7,0,3,0,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step117599 : Forces 13 101 11 [1,4,10,9,7,0,3,0,0,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step117600 : Forces 13 101 11 [1,4,0,9,7,10,3,0,0,0,2,6] [] Required := by
  refine priced 9998 [(270,p 0x196592d0712830841442083c518828c2),(541,p 0xcb29928388418420a2c418820c2),(540,p 0x6594c941c420c24418820c2),(271,p 0x2e9a2420e)] ?_
  decide +kernel

theorem step117601 : Forces 13 101 11 [1,4,0,9,7,0,3,10,0,0,2,6] [] Required := by
  refine priced 10001 [(556,p 0x1964b4a05a4e4c831441882c518828c2),(555,p 0x1964a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step117602 : Forces 13 101 11 [1,4,0,9,7,0,3,0,10,0,2,6] [] Required := by
  refine priced 16 [(1,p 0x1931492e5a0e4c831439882c518828c2),(1,p 0x193149264a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step187550 : Forces 13 101 12 [1,4,0,9,7,0,3,0,0,10,2,6] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step187551 : Forces 13 101 12 [1,4,11,9,7,0,3,0,0,10,2,6] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step187552 : Forces 13 101 12 [1,4,0,9,7,11,3,0,0,10,2,6] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step187553 : Forces 13 101 12 [1,4,0,9,7,0,3,11,0,10,2,6] [] Required := by
  refine priced 10001 [(667,p 0x64b4a05a4e44831439882c518828c2),(333,p 0x64a4a04a4e44831439882c518828c2),(1000,p 0x12948731818c6)] ?_
  decide +kernel

theorem step187554 : Forces 13 101 12 [1,4,0,9,7,0,3,0,11,10,2,6] [] Required := by
  refine priced 16 [(1,p 0x2e5a0e4c831439882c518828c2),(1,p 0x264a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step117603 : Forces 13 101 11 [1,4,0,9,7,0,3,0,0,10,2,6] [] Required := by
  refine splitGap ?_ step187550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187551⟩, True.intro⟩, True.intro⟩, step187552⟩, True.intro⟩, step187553⟩, step187554⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63714 : Forces 13 101 10 [1,4,0,9,7,0,3,0,0,0,2,6] [] Required := by
  refine splitGap ?_ step117598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117599⟩, True.intro⟩, True.intro⟩, step117600⟩, True.intro⟩, step117601⟩, step117602⟩, step117603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117604 : Forces 13 101 11 [1,4,0,0,7,9,3,0,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step117605 : Forces 13 101 11 [1,4,10,0,7,9,3,0,0,0,2,6] [] Required := by
  refine priced 10004 [(417,p 0x19653250710830841478e41852082902),(2500,p 0x6534c841c2908)] ?_
  decide +kernel

theorem step117606 : Forces 13 101 11 [1,4,0,10,7,9,3,0,0,0,2,6] [] Required := by
  refine priced 9998 [(270,p 0x196592d0712830841442083c518828c2),(541,p 0xcb29928388418420a2c418820c2),(540,p 0x6594c941c420c24418820c2),(271,p 0x2e9a2420e)] ?_
  decide +kernel

theorem step117607 : Forces 13 101 11 [1,4,0,0,7,9,3,10,0,0,2,6] [] Required := by
  refine priced 9997 [(120,p 0x1964c4a05a4e25261292913c618830c2),(362,p 0x1964c4a05a4e252612929134518828c2),(120,p 0x1964c4a04a4e252612929134518828c2),(1205,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step187555 : Forces 13 101 12 [1,4,0,0,7,9,3,0,10,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step187556 : Forces 13 101 12 [1,4,11,0,7,9,3,0,10,0,2,6] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step187557 : Forces 13 101 12 [1,4,0,11,7,9,3,0,10,0,2,6] [] Required := by
  refine priced 10003 [(323,p 0xc98a4992d0716830941442083c618830c2),(967,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step187558 : Forces 13 101 12 [1,4,0,0,7,9,3,11,10,0,2,6] [] Required := by
  refine priced 10006 [(385,p 0xc98a48c520628e314616a29344818838c2),(1153,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step187559 : Forces 13 101 12 [1,4,0,0,7,9,3,0,10,11,2,6] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step117608 : Forces 13 101 11 [1,4,0,0,7,9,3,0,10,0,2,6] [] Required := by
  refine splitGap ?_ step187555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187556⟩, step187557⟩, True.intro⟩, True.intro⟩, True.intro⟩, step187558⟩, True.intro⟩, step187559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117609 : Forces 13 101 11 [1,4,0,0,7,9,3,0,0,10,2,6] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step63715 : Forces 13 101 10 [1,4,0,0,7,9,3,0,0,0,2,6] [] Required := by
  refine splitGap ?_ step117604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117605⟩, step117606⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117607⟩, step117608⟩, step117609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117610 : Forces 13 101 11 [1,4,0,0,7,0,3,9,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step187560 : Forces 13 101 12 [1,4,10,0,7,0,3,9,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step187561 : Forces 13 101 12 [1,4,10,11,7,0,3,9,0,0,2,6] [] Required := by
  refine priced 8 [(1,p 0x1964b4a04a4e4483143988)] ?_
  decide +kernel

theorem step187562 : Forces 13 101 12 [1,4,10,0,7,11,3,9,0,0,2,6] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step361295 : Forces 13 101 14 [1,4,10,0,7,0,3,9,11,0,2,6] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step361296 : Forces 13 101 14 [1,4,10,13,7,0,3,9,11,0,2,6] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step361297 : Forces 13 101 14 [1,4,10,0,7,13,3,9,11,0,2,6] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step361298 : Forces 13 101 14 [1,4,10,0,7,0,3,9,11,13,2,6] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step275614 : Forces 13 101 13 [1,4,10,0,7,0,3,9,11,0,2,6] [] Required := by
  refine splitGap ?_ step361295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361296⟩, True.intro⟩, step361297⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187563 : Forces 13 101 12 [1,4,10,0,7,0,3,9,11,0,2,6] [] Required := by
  refine advance 6 8 ?_ step275614
  decide +kernel

theorem step187564 : Forces 13 101 12 [1,4,10,0,7,0,3,9,0,11,2,6] [] Required := by
  refine priced 10000 [(3333,p 0x264a503c63142908),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step117611 : Forces 13 101 11 [1,4,10,0,7,0,3,9,0,0,2,6] [] Required := by
  refine splitGap ?_ step187560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187561⟩, True.intro⟩, step187562⟩, True.intro⟩, True.intro⟩, step187563⟩, step187564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187565 : Forces 13 101 12 [1,4,0,10,7,0,3,9,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step187566 : Forces 13 101 12 [1,4,11,10,7,0,3,9,0,0,2,6] [] Required := by
  refine priced 8 [(1,p 0x1964b4a04a4e4483143988)] ?_
  decide +kernel

theorem step187567 : Forces 13 101 12 [1,4,0,10,7,11,3,9,0,0,2,6] [] Required := by
  refine priced 10006 [(385,p 0xcb26250312718930b4944a4844818838c2),(1153,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step187568 : Forces 13 101 12 [1,4,0,10,7,0,3,9,11,0,2,6] [] Required := by
  refine priced 10003 [(256,p 0xc98a48c520628e4c931441883c518828c2),(257,p 0xc98a48c5205a8e4c8314398834518828c2),(513,p 0x64c5245a9044831439882c518828c2)] ?_
  decide +kernel

theorem step187569 : Forces 13 101 12 [1,4,0,10,7,0,3,9,0,11,2,6] [] Required := by
  refine priced 9999 [(476,p 0x64b4a05a4e4c831441882c518828c2),(476,p 0x64b4a0524e44831439882c518828c2),(477,p 0x25291e318a1c318818c2)] ?_
  decide +kernel

theorem step117612 : Forces 13 101 11 [1,4,0,10,7,0,3,9,0,0,2,6] [] Required := by
  refine splitGap ?_ step187565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187566⟩, True.intro⟩, True.intro⟩, step187567⟩, True.intro⟩, True.intro⟩, step187568⟩, step187569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117613 : Forces 13 101 11 [1,4,0,0,7,10,3,9,0,0,2,6] [] Required := by
  refine priced 9997 [(120,p 0x1964c4a05a4e25261292913c618830c2),(362,p 0x1964c4a05a4e252612929134518828c2),(120,p 0x1964c4a04a4e252612929134518828c2),(1205,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step117614 : Forces 13 101 11 [1,4,0,0,7,0,3,9,10,0,2,6] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992629134518828c2)] ?_
  decide +kernel

theorem step117615 : Forces 13 101 11 [1,4,0,0,7,0,3,9,0,10,2,6] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step63716 : Forces 13 101 10 [1,4,0,0,7,0,3,9,0,0,2,6] [] Required := by
  refine splitGap ?_ step117610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117611⟩, step117612⟩, True.intro⟩, step117613⟩, True.intro⟩, True.intro⟩, step117614⟩, step117615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117616 : Forces 13 101 11 [1,4,0,0,7,0,3,0,9,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step187570 : Forces 13 101 12 [1,4,10,0,7,0,3,0,9,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step187571 : Forces 13 101 12 [1,4,10,11,7,0,3,0,9,0,2,6] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step187572 : Forces 13 101 12 [1,4,10,0,7,11,3,0,9,0,2,6] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step187573 : Forces 13 101 12 [1,4,10,0,7,0,3,11,9,0,2,6] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step187574 : Forces 13 101 12 [1,4,10,0,7,0,3,0,9,11,2,6] [] Required := by
  refine priced 10 [(1,p 0x264a0e44731458a41842082102),(1,p 0x99283911cc5162906)] ?_
  decide +kernel

theorem step117617 : Forces 13 101 11 [1,4,10,0,7,0,3,0,9,0,2,6] [] Required := by
  refine splitGap ?_ step187570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187571⟩, True.intro⟩, step187572⟩, True.intro⟩, step187573⟩, True.intro⟩, step187574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117618 : Forces 13 101 11 [1,4,0,10,7,0,3,0,9,0,2,6] [] Required := by
  refine priced 16 [(1,p 0x1931492e5a0e4c831439882c518828c2),(1,p 0x193149264a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step187575 : Forces 13 101 12 [1,4,0,0,7,10,3,0,9,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step275615 : Forces 13 101 13 [1,4,11,0,7,10,3,0,9,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step275616 : Forces 13 101 13 [1,4,11,12,7,10,3,0,9,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step275617 : Forces 13 101 13 [1,4,11,0,7,10,3,12,9,0,2,6] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step275618 : Forces 13 101 13 [1,4,11,0,7,10,3,0,9,12,2,6] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step187576 : Forces 13 101 12 [1,4,11,0,7,10,3,0,9,0,2,6] [] Required := by
  refine splitGap ?_ step275615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275616⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275617⟩, True.intro⟩, step275618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187577 : Forces 13 101 12 [1,4,0,11,7,10,3,0,9,0,2,6] [] Required := by
  refine priced 10000 [(263,p 0xc98a49931071683094144a083c718838c2),(965,p 0x3262924c941c420c24418820c2),(88,p 0x3262924c941c420c1c318818c2)] ?_
  decide +kernel

theorem step187578 : Forces 13 101 12 [1,4,0,0,7,10,3,11,9,0,2,6] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step187579 : Forces 13 101 12 [1,4,0,0,7,10,3,0,9,11,2,6] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step117619 : Forces 13 101 11 [1,4,0,0,7,10,3,0,9,0,2,6] [] Required := by
  refine splitGap ?_ step187575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187576⟩, step187577⟩, True.intro⟩, True.intro⟩, True.intro⟩, step187578⟩, True.intro⟩, step187579⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117620 : Forces 13 101 11 [1,4,0,0,7,0,3,10,9,0,2,6] [] Required := by
  refine priced 9999 [(794,p 0x19314918a40b51c992628f2c518828c2),(158,p 0xc98a48b520990628f2c518828c2),(159,p 0xe63091c318818c2),(318,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step117621 : Forces 13 101 11 [1,4,0,0,7,0,3,0,9,10,2,6] [] Required := by
  refine priced 10000 [(476,p 0x64b41c990628f2c518828c2),(1429,p 0x4c841c78e628b24318818c2)] ?_
  decide +kernel

theorem step63717 : Forces 13 101 10 [1,4,0,0,7,0,3,0,9,0,2,6] [] Required := by
  refine splitGap ?_ step117616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117617⟩, step117618⟩, True.intro⟩, step117619⟩, True.intro⟩, step117620⟩, True.intro⟩, step117621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117622 : Forces 13 101 11 [1,4,0,0,7,0,3,0,0,9,2,6] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step117623 : Forces 13 101 11 [1,4,10,0,7,0,3,0,0,9,2,6] [] Required := by
  refine priced 5 [(1,p 0x2e990838f1cc5162906),(1,p 0x2689083863182108)] ?_
  decide +kernel

theorem step117624 : Forces 13 101 11 [1,4,0,10,7,0,3,0,0,9,2,6] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step117625 : Forces 13 101 11 [1,4,0,0,7,10,3,0,0,9,2,6] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step117626 : Forces 13 101 11 [1,4,0,0,7,0,3,10,0,9,2,6] [] Required := by
  refine priced 10005 [(455,p 0xc98940c49c990628f2c518828c2),(303,p 0xc96940b49c890628f2c518828c2),(1060,p 0x94a478c628b1c318818c2),(303,p 0x63182108)] ?_
  decide +kernel

theorem step117627 : Forces 13 101 11 [1,4,0,0,7,0,3,0,10,9,2,6] [] Required := by
  refine priced 10000 [(476,p 0x64b41c990628f2c518828c2),(1429,p 0x4c841c78e628b24318818c2)] ?_
  decide +kernel

theorem step63718 : Forces 13 101 10 [1,4,0,0,7,0,3,0,0,9,2,6] [] Required := by
  refine splitGap ?_ step117622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117623⟩, step117624⟩, True.intro⟩, step117625⟩, True.intro⟩, step117626⟩, step117627⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29993 : Forces 13 101 9 [1,4,0,0,7,0,3,0,0,0,2,6] [] Required := by
  refine splitGap ?_ step63712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63713⟩, step63714⟩, True.intro⟩, step63715⟩, True.intro⟩, step63716⟩, step63717⟩, step63718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13805 : Forces 13 101 8 [1,4,0,0,7,0,3,0,0,0,2,6] [] Required := by
  refine advance 10 12 ?_ step29993
  decide +kernel

theorem step13806 : Forces 13 101 8 [1,4,0,0,0,7,3,0,0,0,2,6] [] Required := by
  refine priced 16 [(1,p 0x6594c941c420c44f24418820c2),(1,p 0x6574c941c420c3cd24418820c2),(1,p 0x6574c941c420c3cb24318818c2)] ?_
  decide +kernel

theorem step63719 : Forces 13 101 10 [1,4,0,0,0,0,3,7,0,0,2,6] [9] Required := by
  refine priced 18 [(1,p 0x659312812939344f2c518828c2),(1,p 0x65925281293913cd24418820c2),(1,p 0x32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step63720 : Forces 13 101 10 [1,4,9,0,0,0,3,7,0,0,2,6] [] Required := by
  refine priced 10000 [(3333,p 0x6494a46962108),(6667,p 0x94a46962108)] ?_
  decide +kernel

theorem step187580 : Forces 13 101 12 [1,4,0,9,0,0,3,7,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step187581 : Forces 13 101 12 [1,4,11,9,0,0,3,7,0,0,2,6] [] Required := by
  refine priced 10 [(1,p 0x65925281293913c52902946),(1,p 0x65525281293913c52902946)] ?_
  decide +kernel

theorem step275619 : Forces 13 101 13 [1,4,0,9,11,0,3,7,0,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step275620 : Forces 13 101 13 [1,4,12,9,11,0,3,7,0,0,2,6] [] Required := by
  refine priced 4 [(1,p 0xcaa4a50252722318a)] ?_
  decide +kernel

theorem step275621 : Forces 13 101 13 [1,4,0,9,11,12,3,7,0,0,2,6] [] Required := by
  refine priced 25 [(2,p 0x32c96940b49c4a4c2c518828c2),(1,p 0x194c94a04a4e24418820c2),(1,p 0xb52818c6)] ?_
  decide +kernel

theorem step275622 : Forces 13 101 13 [1,4,0,9,11,0,3,7,12,0,2,6] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e4c831441882c518828c2)] ?_
  decide +kernel

theorem step275623 : Forces 13 101 13 [1,4,0,9,11,0,3,7,0,12,2,6] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step187582 : Forces 13 101 12 [1,4,0,9,11,0,3,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step275619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275620⟩, True.intro⟩, True.intro⟩, step275621⟩, True.intro⟩, True.intro⟩, step275622⟩, step275623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187583 : Forces 13 101 12 [1,4,0,9,0,11,3,7,0,0,2,6] [] Required := by
  refine priced 10000 [(625,p 0x1964b4a05a4e25262241482c518828c2),(312,p 0xcae4a5025271e294824418820c2),(313,p 0xca64a5025271e294824418820c2),(625,p 0xb92948529418c6)] ?_
  decide +kernel

theorem step187584 : Forces 13 101 12 [1,4,0,9,0,0,3,7,11,0,2,6] [] Required := by
  refine priced 10005 [(455,p 0x19314918a40c51c9a6414834518828c2),(909,p 0x64b52489e294824418820c2)] ?_
  decide +kernel

theorem step187585 : Forces 13 101 12 [1,4,0,9,0,0,3,7,0,11,2,6] [] Required := by
  refine priced 40 [(3,p 0xc98940b49c9a241482c518828c2),(2,p 0x94a479629481c318818c2),(2,p 0x25291e294a1c318818c2),(1,p 0x3c529418c6)] ?_
  decide +kernel

theorem step117628 : Forces 13 101 11 [1,4,0,9,0,0,3,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step187580 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187581⟩, True.intro⟩, step187582⟩, step187583⟩, True.intro⟩, True.intro⟩, step187584⟩, step187585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63721 : Forces 13 101 10 [1,4,0,9,0,0,3,7,0,0,2,6] [] Required := by
  refine advance 6 8 ?_ step117628
  decide +kernel

theorem step187586 : Forces 13 101 12 [1,4,0,0,9,0,3,7,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step187587 : Forces 13 101 12 [1,4,11,0,9,0,3,7,0,0,2,6] [] Required := by
  refine priced 10002 [(741,p 0x1964b4a05a4e4c831478a41852082902),(370,p 0x194c94a04a4e44731458841842082102),(741,p 0xb9294873182108)] ?_
  decide +kernel

theorem step275624 : Forces 13 101 13 [1,4,0,11,9,0,3,7,0,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step361299 : Forces 13 101 14 [1,4,12,11,9,0,3,7,0,0,2,6] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step361300 : Forces 13 101 14 [1,4,12,11,9,13,3,7,0,0,2,6] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step361301 : Forces 13 101 14 [1,4,12,11,9,0,3,7,13,0,2,6] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step361302 : Forces 13 101 14 [1,4,12,11,9,0,3,7,0,13,2,6] [] Required := by
  refine priced 9999 [(769,p 0x64b4a05a4e4c83143988),(1539,p 0x94a4398c)] ?_
  decide +kernel

theorem step275625 : Forces 13 101 13 [1,4,12,11,9,0,3,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step361299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361300⟩, True.intro⟩, True.intro⟩, step361301⟩, step361302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275626 : Forces 13 101 13 [1,4,0,11,9,12,3,7,0,0,2,6] [] Required := by
  refine priced 20 [(1,p 0x32c98940b49c4a4c2c518828c2),(2,p 0x194c94a04a4e24318818c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step275627 : Forces 13 101 13 [1,4,0,11,9,0,3,7,12,0,2,6] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e4c831441882c518828c2)] ?_
  decide +kernel

theorem step275628 : Forces 13 101 13 [1,4,0,11,9,0,3,7,0,12,2,6] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step187588 : Forces 13 101 12 [1,4,0,11,9,0,3,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step275624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275625⟩, True.intro⟩, True.intro⟩, step275626⟩, True.intro⟩, True.intro⟩, step275627⟩, step275628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187589 : Forces 13 101 12 [1,4,0,0,9,11,3,7,0,0,2,6] [] Required := by
  refine priced 10006 [(385,p 0x1964c4a0624e312616929344818838c2),(1153,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step187590 : Forces 13 101 12 [1,4,0,0,9,0,3,7,11,0,2,6] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992629134518828c2)] ?_
  decide +kernel

theorem step187591 : Forces 13 101 12 [1,4,0,0,9,0,3,7,0,11,2,6] [] Required := by
  refine priced 9999 [(588,p 0xc98940c49c990628f2c518828c2),(1177,p 0x25290e63091c318818c2),(1176,p 0x4a521cc61218c6)] ?_
  decide +kernel

theorem step117629 : Forces 13 101 11 [1,4,0,0,9,0,3,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step187586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187587⟩, step187588⟩, True.intro⟩, step187589⟩, True.intro⟩, True.intro⟩, step187590⟩, step187591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63722 : Forces 13 101 10 [1,4,0,0,9,0,3,7,0,0,2,6] [] Required := by
  refine advance 6 8 ?_ step117629
  decide +kernel

theorem step63723 : Forces 13 101 10 [1,4,0,0,0,9,3,7,0,0,2,6] [] Required := by
  refine priced 4 [(1,p 0x195494a04a4e3cb24318818c2)] ?_
  decide +kernel

theorem step63724 : Forces 13 101 10 [1,4,0,0,0,0,3,7,9,0,2,6] [] Required := by
  refine priced 10001 [(741,p 0x326292314816a3934cf2c518828c2),(370,p 0xc96a4913cb24418820c2),(370,p 0xf2c91c318818c2)] ?_
  decide +kernel

theorem step63725 : Forces 13 101 10 [1,4,0,0,0,0,3,7,0,9,2,6] [] Required := by
  refine priced 10003 [(741,p 0x19312816939344f2c518828c2),(1111,p 0x12948f2c91c318818c2),(1111,p 0x6962108)] ?_
  decide +kernel

theorem step29994 : Forces 13 101 9 [1,4,0,0,0,0,3,7,0,0,2,6] [] Required := by
  refine splitGap ?_ step63719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63720⟩, step63721⟩, step63722⟩, step63723⟩, True.intro⟩, True.intro⟩, step63724⟩, step63725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13807 : Forces 13 101 8 [1,4,0,0,0,0,3,7,0,0,2,6] [] Required := by
  refine advance 10 12 ?_ step29994
  decide +kernel

theorem step63726 : Forces 13 101 10 [1,4,0,0,0,0,3,0,7,0,2,6] [9] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step63727 : Forces 13 101 10 [1,4,9,0,0,0,3,0,7,0,2,6] [] Required := by
  refine priced 5 [(1,p 0x325a924c941c89e58841842082102)] ?_
  decide +kernel

theorem step63728 : Forces 13 101 10 [1,4,0,9,0,0,3,0,7,0,2,6] [] Required := by
  refine priced 10000 [(667,p 0x3262925ca41c9a239482c518828c2),(666,p 0x3262924c941c89e314824418820c2)] ?_
  decide +kernel

theorem step117630 : Forces 13 101 11 [1,4,0,0,9,0,3,0,7,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step117631 : Forces 13 101 11 [1,4,10,0,9,0,3,0,7,0,2,6] [] Required := by
  refine priced 5 [(1,p 0x192d49264a0e44731458841842082102)] ?_
  decide +kernel

theorem step117632 : Forces 13 101 11 [1,4,0,10,9,0,3,0,7,0,2,6] [] Required := by
  refine priced 16 [(1,p 0x1931492e5a0e4c831439882c518828c2),(1,p 0x193149264a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step187592 : Forces 13 101 12 [1,4,0,0,9,10,3,0,7,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step275629 : Forces 13 101 13 [1,4,11,0,9,10,3,0,7,0,2,6] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step275630 : Forces 13 101 13 [1,4,11,12,9,10,3,0,7,0,2,6] [] Required := by
  refine priced 10002 [(417,p 0x64c5249928389418420a),(1250,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step275631 : Forces 13 101 13 [1,4,11,0,9,10,3,12,7,0,2,6] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step275632 : Forces 13 101 13 [1,4,11,0,9,10,3,0,7,12,2,6] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step187593 : Forces 13 101 12 [1,4,11,0,9,10,3,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step275629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275630⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275631⟩, True.intro⟩, step275632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187594 : Forces 13 101 12 [1,4,0,11,9,10,3,0,7,0,2,6] [] Required := by
  refine priced 9999 [(167,p 0xc98a49931071683094144a083c718838c2),(166,p 0x64c524b9683894184a0a2c518828c2),(1000,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step187595 : Forces 13 101 12 [1,4,0,0,9,10,3,11,7,0,2,6] [] Required := by
  refine priced 20 [(1,p 0x326292314816a38f2c518828c2),(1,p 0x19314918a40f2c518828c2)] ?_
  decide +kernel

theorem step187596 : Forces 13 101 12 [1,4,0,0,9,10,3,0,7,11,2,6] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step117633 : Forces 13 101 11 [1,4,0,0,9,10,3,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step187592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187593⟩, step187594⟩, True.intro⟩, True.intro⟩, True.intro⟩, step187595⟩, True.intro⟩, step187596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117634 : Forces 13 101 11 [1,4,0,0,9,0,3,10,7,0,2,6] [] Required := by
  refine priced 33 [(2,p 0x19314918a40c51c992628f34518828c2),(1,p 0xc98a48c520992628f34518828c2)] ?_
  decide +kernel

theorem step117635 : Forces 13 101 11 [1,4,0,0,9,0,3,0,7,10,2,6] [] Required := by
  refine priced 10000 [(476,p 0x64b41c990628f2c518828c2),(1429,p 0x4c841c78e628b24318818c2)] ?_
  decide +kernel

theorem step63729 : Forces 13 101 10 [1,4,0,0,9,0,3,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step117630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117631⟩, step117632⟩, True.intro⟩, step117633⟩, True.intro⟩, step117634⟩, True.intro⟩, step117635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117636 : Forces 13 101 11 [1,4,0,0,0,9,3,0,7,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step117637 : Forces 13 101 11 [1,4,10,0,0,9,3,0,7,0,2,6] [] Required := by
  refine priced 11 [(1,p 0x193149264a0e25061e68841842082102),(1,p 0x192d49264a0e21061e58841842082102)] ?_
  decide +kernel

theorem step117638 : Forces 13 101 11 [1,4,0,10,0,9,3,0,7,0,2,6] [] Required := by
  refine priced 4998 [(128,p 0x19314932620e31062649483c718838c2),(513,p 0x193149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step187597 : Forces 13 101 12 [1,4,0,0,10,9,3,0,7,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step187598 : Forces 13 101 12 [1,4,11,0,10,9,3,0,7,0,2,6] [] Required := by
  refine priced 5 [(1,p 0x64b524992838841858841842082102)] ?_
  decide +kernel

theorem step187599 : Forces 13 101 12 [1,4,0,11,10,9,3,0,7,0,2,6] [] Required := by
  refine priced 9999 [(167,p 0xc98a49931071683094144a083c718838c2),(166,p 0x64c524b9683894184a0a2c518828c2),(1000,p 0x3262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step187600 : Forces 13 101 12 [1,4,0,0,10,9,3,11,7,0,2,6] [] Required := by
  refine priced 9997 [(370,p 0x64c52462902d4716a3113c618830c2),(741,p 0x19314914a40d24418820c2),(741,p 0x18c6)] ?_
  decide +kernel

theorem step187601 : Forces 13 101 12 [1,4,0,0,10,9,3,0,7,11,2,6] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step117639 : Forces 13 101 11 [1,4,0,0,10,9,3,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step187597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187598⟩, step187599⟩, True.intro⟩, True.intro⟩, True.intro⟩, step187600⟩, True.intro⟩, step187601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117640 : Forces 13 101 11 [1,4,0,0,0,9,3,10,7,0,2,6] [] Required := by
  refine priced 10000 [(545,p 0xc98a48c5205a8e4d12c518828c2),(728,p 0x325a923cb24418820c2),(182,p 0x5a943491c318818c2),(181,p 0x59218c6)] ?_
  decide +kernel

theorem step117641 : Forces 13 101 11 [1,4,0,0,0,9,3,0,7,10,2,6] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step63730 : Forces 13 101 10 [1,4,0,0,0,9,3,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step117636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117637⟩, step117638⟩, step117639⟩, True.intro⟩, True.intro⟩, step117640⟩, True.intro⟩, step117641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63731 : Forces 13 101 10 [1,4,0,0,0,0,3,9,7,0,2,6] [] Required := by
  refine priced 10001 [(741,p 0x326292314816a3934cf2c518828c2),(370,p 0xc96a4913cb24418820c2),(370,p 0xf2c91c318818c2)] ?_
  decide +kernel

theorem step63732 : Forces 13 101 10 [1,4,0,0,0,0,3,0,7,9,2,6] [] Required := by
  refine priced 3 [(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step29995 : Forces 13 101 9 [1,4,0,0,0,0,3,0,7,0,2,6] [] Required := by
  refine splitGap ?_ step63726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63727⟩, step63728⟩, step63729⟩, step63730⟩, True.intro⟩, step63731⟩, True.intro⟩, step63732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13808 : Forces 13 101 8 [1,4,0,0,0,0,3,0,7,0,2,6] [] Required := by
  refine advance 10 12 ?_ step29995
  decide +kernel

end Pure13L101
