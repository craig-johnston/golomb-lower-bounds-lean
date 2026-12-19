import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22578 : Forces 13 101 9 [1,2,0,0,5,7,0,0,0,0,4,6] [8] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step22579 : Forces 13 101 9 [1,2,8,0,5,7,0,0,0,0,4,6] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step22580 : Forces 13 101 9 [1,2,0,8,5,7,0,0,0,0,4,6] [] Required := by
  refine priced 9999 [(526,p 0x32cb2a92730839441c834618830c2),(176,p 0x32cae992730839441c834618830c2),(175,p 0x32cae990730739439c82c518828c2),(702,p 0x2e9a239ce),(526,p 0x5494a439ce)] ?_
  decide +kernel

theorem step50741 : Forces 13 101 10 [1,2,0,0,5,7,8,0,0,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step50742 : Forces 13 101 10 [1,2,9,0,5,7,8,0,0,0,4,6] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step50743 : Forces 13 101 10 [1,2,0,9,5,7,8,0,0,0,4,6] [] Required := by
  refine priced 84 [(1,p 0x19659310716830a4144a083c718838c2),(3,p 0x196592d0714830941442083c718838c2),(4,p 0x6594c941c420c24418820c2)] ?_
  decide +kernel

theorem step50744 : Forces 13 101 10 [1,2,0,0,5,7,8,9,0,0,4,6] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step166109 : Forces 13 101 12 [1,2,0,0,5,7,8,0,9,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step166110 : Forces 13 101 12 [1,2,11,0,5,7,8,0,9,0,4,6] [] Required := by
  refine priced 10000 [(625,p 0xc98a499250712830941478c41862083102),(208,p 0xc96a4894202108),(1042,p 0x16a5094202108),(625,p 0x16a5084202108)] ?_
  decide +kernel

theorem step166111 : Forces 13 101 12 [1,2,0,11,5,7,8,0,9,0,4,6] [] Required := by
  refine priced 10002 [(444,p 0x64c524c9483894184a0a3c618830c2),(223,p 0x64c524c9483894184a0a34518828c2),(666,p 0x192d4926420e1c318818c2)] ?_
  decide +kernel

theorem step166112 : Forces 13 101 12 [1,2,0,0,5,7,8,11,9,0,4,6] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step166113 : Forces 13 101 12 [1,2,0,0,5,7,8,0,9,11,4,6] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step101304 : Forces 13 101 11 [1,2,0,0,5,7,8,0,9,0,4,6] [] Required := by
  refine splitGap ?_ step166109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166110⟩, step166111⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166112⟩, True.intro⟩, step166113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50745 : Forces 13 101 10 [1,2,0,0,5,7,8,0,9,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101304
  decide +kernel

theorem step50746 : Forces 13 101 10 [1,2,0,0,5,7,8,0,0,9,4,6] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(1667,p 0x1544841c2908)] ?_
  decide +kernel

theorem step22581 : Forces 13 101 9 [1,2,0,0,5,7,8,0,0,0,4,6] [] Required := by
  refine splitGap ?_ step50741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50742⟩, step50743⟩, True.intro⟩, True.intro⟩, True.intro⟩, step50744⟩, step50745⟩, step50746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50747 : Forces 13 101 10 [1,2,0,0,5,7,0,8,0,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step50748 : Forces 13 101 10 [1,2,9,0,5,7,0,8,0,0,4,6] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step50749 : Forces 13 101 10 [1,2,0,9,5,7,0,8,0,0,4,6] [] Required := by
  refine priced 9997 [(476,p 0x1964c4a0a92730839441c834618830c2),(476,p 0x1964c4a0992730839439c82c518828c2),(477,p 0xa52839ce)] ?_
  decide +kernel

theorem step50750 : Forces 13 101 10 [1,2,0,0,5,7,9,8,0,0,4,6] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step166114 : Forces 13 101 12 [1,2,0,0,5,7,0,8,9,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step166115 : Forces 13 101 12 [1,2,11,0,5,7,0,8,9,0,4,6] [] Required := by
  refine priced 10000 [(625,p 0xc98a48c520992730939478c41862083102),(208,p 0x325a923c73982108),(1667,p 0x5a943c73982108)] ?_
  decide +kernel

theorem step166116 : Forces 13 101 12 [1,2,0,11,5,7,0,8,9,0,4,6] [] Required := by
  refine priced 9997 [(568,p 0xc98a48c520a94730939441c834618830c2),(227,p 0xc98a48c520992730839439c834618830c2),(114,p 0x32529244839839ca24318818c2),(1250,p 0x5294)] ?_
  decide +kernel

theorem step166117 : Forces 13 101 12 [1,2,0,0,5,7,11,8,9,0,4,6] [] Required := by
  refine priced 10003 [(667,p 0x326292314816a38f34618830c2),(666,p 0xc94a48b1c318818c2)] ?_
  decide +kernel

theorem step166118 : Forces 13 101 12 [1,2,0,0,5,7,0,8,9,11,4,6] [] Required := by
  refine priced 10003 [(667,p 0x1724e612728f34618830c2),(666,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step101305 : Forces 13 101 11 [1,2,0,0,5,7,0,8,9,0,4,6] [] Required := by
  refine splitGap ?_ step166114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166115⟩, step166116⟩, True.intro⟩, True.intro⟩, step166117⟩, True.intro⟩, True.intro⟩, step166118⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50751 : Forces 13 101 10 [1,2,0,0,5,7,0,8,9,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101305
  decide +kernel

theorem step166119 : Forces 13 101 12 [1,2,0,0,5,7,0,8,0,9,4,6] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step166120 : Forces 13 101 12 [1,2,11,0,5,7,0,8,0,9,4,6] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step166121 : Forces 13 101 12 [1,2,0,11,5,7,0,8,0,9,4,6] [] Required := by
  refine priced 9997 [(417,p 0x64c4a0b92730939441c834618830c2),(416,p 0x64c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step166122 : Forces 13 101 12 [1,2,0,0,5,7,11,8,0,9,4,6] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step166123 : Forces 13 101 12 [1,2,0,0,5,7,0,8,11,9,4,6] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step101306 : Forces 13 101 11 [1,2,0,0,5,7,0,8,0,9,4,6] [] Required := by
  refine splitGap ?_ step166119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166120⟩, step166121⟩, True.intro⟩, True.intro⟩, step166122⟩, True.intro⟩, step166123⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50752 : Forces 13 101 10 [1,2,0,0,5,7,0,8,0,9,4,6] [] Required := by
  refine advance 10 12 ?_ step101306
  decide +kernel

theorem step22582 : Forces 13 101 9 [1,2,0,0,5,7,0,8,0,0,4,6] [] Required := by
  refine splitGap ?_ step50747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50748⟩, step50749⟩, True.intro⟩, True.intro⟩, step50750⟩, True.intro⟩, step50751⟩, step50752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50753 : Forces 13 101 10 [1,2,0,0,5,7,0,0,8,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step50754 : Forces 13 101 10 [1,2,9,0,5,7,0,0,8,0,4,6] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step50755 : Forces 13 101 10 [1,2,0,9,5,7,0,0,8,0,4,6] [] Required := by
  refine priced 9997 [(238,p 0x19314932a94730939441c834618830c2),(476,p 0x19314932a92730939439c834618830c2),(476,p 0xc96a4933c739839ca1c318818c2),(239,p 0xa52839ce)] ?_
  decide +kernel

theorem step166124 : Forces 13 101 12 [1,2,0,0,5,7,9,0,8,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step166125 : Forces 13 101 12 [1,2,11,0,5,7,9,0,8,0,4,6] [] Required := by
  refine priced 10000 [(625,p 0xc98a499250712830941478c41862083102),(208,p 0xc96a4894202108),(1042,p 0x16a5094202108),(625,p 0x16a5084202108)] ?_
  decide +kernel

theorem step166126 : Forces 13 101 12 [1,2,0,11,5,7,9,0,8,0,4,6] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step166127 : Forces 13 101 12 [1,2,0,0,5,7,9,11,8,0,4,6] [] Required := by
  refine priced 10003 [(667,p 0x326292314816a38f34618830c2),(666,p 0xc94a48b1c318818c2)] ?_
  decide +kernel

theorem step166128 : Forces 13 101 12 [1,2,0,0,5,7,9,0,8,11,4,6] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step101307 : Forces 13 101 11 [1,2,0,0,5,7,9,0,8,0,4,6] [] Required := by
  refine splitGap ?_ step166124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166125⟩, step166126⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166127⟩, True.intro⟩, step166128⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50756 : Forces 13 101 10 [1,2,0,0,5,7,9,0,8,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101307
  decide +kernel

theorem step50757 : Forces 13 101 10 [1,2,0,0,5,7,0,9,8,0,4,6] [] Required := by
  refine priced 9997 [(694,p 0x19314918a41724e612728f34618830c2),(278,p 0xc96a4911ce60e728b1c318818c2),(139,p 0x64b52488e730b1c318818c2),(139,p 0x2d4a0e73891c318818c2)] ?_
  decide +kernel

theorem step50758 : Forces 13 101 10 [1,2,0,0,5,7,0,0,8,9,4,6] [] Required := by
  refine priced 9997 [(370,p 0x65524e610728f34618830c2),(1111,p 0x5511ce60e728d1c318818c2),(371,p 0x4cf1ce60e728d1c318818c2),(370,p 0x2678e730b1c318818c2)] ?_
  decide +kernel

theorem step22583 : Forces 13 101 9 [1,2,0,0,5,7,0,0,8,0,4,6] [] Required := by
  refine splitGap ?_ step50753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50754⟩, step50755⟩, True.intro⟩, True.intro⟩, step50756⟩, step50757⟩, True.intro⟩, step50758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22584 : Forces 13 101 9 [1,2,0,0,5,7,0,0,0,8,4,6] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step10552 : Forces 13 101 8 [1,2,0,0,5,7,0,0,0,0,4,6] [] Required := by
  refine splitGap ?_ step22578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22579⟩, step22580⟩, True.intro⟩, True.intro⟩, step22581⟩, step22582⟩, step22583⟩, step22584⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22585 : Forces 13 101 9 [1,2,0,0,5,0,7,0,0,0,4,6] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step22586 : Forces 13 101 9 [1,2,8,0,5,0,7,0,0,0,4,6] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step22587 : Forces 13 101 9 [1,2,0,8,5,0,7,0,0,0,4,6] [] Required := by
  refine priced 9999 [(370,p 0x32cb2520e4c831441882c518828c2),(556,p 0x32caa4a0e44831439882c518828c2),(185,p 0x32caa4a0e44731439882c518828c2),(556,p 0x174c8420318c)] ?_
  decide +kernel

theorem step50759 : Forces 13 101 10 [1,2,0,0,5,8,7,0,0,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step50760 : Forces 13 101 10 [1,2,9,0,5,8,7,0,0,0,4,6] [] Required := by
  refine priced 10004 [(667,p 0x19659250712830941478c41862083102),(1333,p 0x194c84202108),(333,p 0x264210),(1000,p 0x4210)] ?_
  decide +kernel

theorem step50761 : Forces 13 101 10 [1,2,0,9,5,8,7,0,0,0,4,6] [] Required := by
  refine priced 9998 [(476,p 0x19659290714830941442083c718838c2),(476,p 0x6594c941c420c24418820c2),(953,p 0xba64210)] ?_
  decide +kernel

theorem step50762 : Forces 13 101 10 [1,2,0,0,5,8,7,9,0,0,4,6] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step166129 : Forces 13 101 12 [1,2,0,0,5,8,7,0,9,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step166130 : Forces 13 101 12 [1,2,11,0,5,8,7,0,9,0,4,6] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step166131 : Forces 13 101 12 [1,2,0,11,5,8,7,0,9,0,4,6] [] Required := by
  refine priced 10001 [(952,p 0x64c524b928389418420a2c518828c2),(477,p 0x192d4926420e1c318818c2)] ?_
  decide +kernel

theorem step166132 : Forces 13 101 12 [1,2,0,0,5,8,7,11,9,0,4,6] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step166133 : Forces 13 101 12 [1,2,0,0,5,8,7,0,9,11,4,6] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step101308 : Forces 13 101 11 [1,2,0,0,5,8,7,0,9,0,4,6] [] Required := by
  refine splitGap ?_ step166129 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166130⟩, step166131⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166132⟩, True.intro⟩, step166133⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50763 : Forces 13 101 10 [1,2,0,0,5,8,7,0,9,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101308
  decide +kernel

theorem step50764 : Forces 13 101 10 [1,2,0,0,5,8,7,0,0,9,4,6] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step22588 : Forces 13 101 9 [1,2,0,0,5,8,7,0,0,0,4,6] [] Required := by
  refine splitGap ?_ step50759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50760⟩, step50761⟩, True.intro⟩, True.intro⟩, True.intro⟩, step50762⟩, step50763⟩, step50764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50765 : Forces 13 101 10 [1,2,0,0,5,0,7,8,0,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step50766 : Forces 13 101 10 [1,2,9,0,5,0,7,8,0,0,4,6] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step50767 : Forces 13 101 10 [1,2,0,9,5,0,7,8,0,0,4,6] [] Required := by
  refine priced 9 [(1,p 0x1964b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step50768 : Forces 13 101 10 [1,2,0,0,5,9,7,8,0,0,4,6] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step50769 : Forces 13 101 10 [1,2,0,0,5,0,7,8,9,0,4,6] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step166134 : Forces 13 101 12 [1,2,0,0,5,0,7,8,0,9,4,6] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step166135 : Forces 13 101 12 [1,2,11,0,5,0,7,8,0,9,4,6] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step166136 : Forces 13 101 12 [1,2,0,11,5,0,7,8,0,9,4,6] [] Required := by
  refine priced 10000 [(278,p 0x64c4a05a4e4c831441882c518828c2),(833,p 0x64b4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step253425 : Forces 13 101 13 [1,2,0,0,5,11,7,8,0,9,4,6] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step253426 : Forces 13 101 13 [1,2,12,0,5,11,7,8,0,9,4,6] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step404112 : Forces 13 101 15 [1,2,0,12,5,11,7,8,0,9,4,6] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404113 : Forces 13 101 15 [1,2,14,12,5,11,7,8,0,9,4,6] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step404114 : Forces 13 101 15 [1,2,0,12,5,11,7,8,14,9,4,6] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step349348 : Forces 13 101 14 [1,2,0,12,5,11,7,8,0,9,4,6] [] Required := by
  refine splitGap ?_ step404112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404113⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404114⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step253427 : Forces 13 101 13 [1,2,0,12,5,11,7,8,0,9,4,6] [] Required := by
  refine advance 9 11 ?_ step349348
  decide +kernel

theorem step253428 : Forces 13 101 13 [1,2,0,0,5,11,7,8,12,9,4,6] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step166137 : Forces 13 101 12 [1,2,0,0,5,11,7,8,0,9,4,6] [] Required := by
  refine splitGap ?_ step253425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step253426⟩, step253427⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step253428⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166138 : Forces 13 101 12 [1,2,0,0,5,0,7,8,11,9,4,6] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step101309 : Forces 13 101 11 [1,2,0,0,5,0,7,8,0,9,4,6] [] Required := by
  refine splitGap ?_ step166134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166135⟩, step166136⟩, True.intro⟩, step166137⟩, True.intro⟩, True.intro⟩, step166138⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50770 : Forces 13 101 10 [1,2,0,0,5,0,7,8,0,9,4,6] [] Required := by
  refine advance 10 12 ?_ step101309
  decide +kernel

theorem step22589 : Forces 13 101 9 [1,2,0,0,5,0,7,8,0,0,4,6] [] Required := by
  refine splitGap ?_ step50765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50766⟩, step50767⟩, True.intro⟩, step50768⟩, True.intro⟩, True.intro⟩, step50769⟩, step50770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50771 : Forces 13 101 10 [1,2,0,0,5,0,7,0,8,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step50772 : Forces 13 101 10 [1,2,9,0,5,0,7,0,8,0,4,6] [] Required := by
  refine priced 9 [(1,p 0x1931492a4a0e44731468a41852082902),(2,p 0x14a508420318c),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step50773 : Forces 13 101 10 [1,2,0,9,5,0,7,0,8,0,4,6] [] Required := by
  refine priced 9999 [(833,p 0x1931492e520e4c831439882c518828c2),(278,p 0x1931492a4a0e44731439882c518828c2),(556,p 0xa528318c)] ?_
  decide +kernel

theorem step166139 : Forces 13 101 12 [1,2,0,0,5,9,7,0,8,0,4,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step166140 : Forces 13 101 12 [1,2,11,0,5,9,7,0,8,0,4,6] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step166141 : Forces 13 101 12 [1,2,0,11,5,9,7,0,8,0,4,6] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step166142 : Forces 13 101 12 [1,2,0,0,5,9,7,11,8,0,4,6] [] Required := by
  refine priced 10000 [(926,p 0x3262922d4814a38f2c518828c2),(185,p 0xc96a48b1c318818c2),(370,p 0x16a5091c318818c2)] ?_
  decide +kernel

theorem step166143 : Forces 13 101 12 [1,2,0,0,5,9,7,0,8,11,4,6] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step101310 : Forces 13 101 11 [1,2,0,0,5,9,7,0,8,0,4,6] [] Required := by
  refine splitGap ?_ step166139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166140⟩, step166141⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166142⟩, True.intro⟩, step166143⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50774 : Forces 13 101 10 [1,2,0,0,5,9,7,0,8,0,4,6] [] Required := by
  refine advance 10 12 ?_ step101310
  decide +kernel

theorem step50775 : Forces 13 101 10 [1,2,0,0,5,0,7,9,8,0,4,6] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step50776 : Forces 13 101 10 [1,2,0,0,5,0,7,0,8,9,4,6] [] Required := by
  refine priced 10002 [(111,p 0x64b41c990628f2c518828c2),(556,p 0x5ca41c88e628f2c518828c2),(222,p 0x54a41c88e628f24418820c2),(889,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step22590 : Forces 13 101 9 [1,2,0,0,5,0,7,0,8,0,4,6] [] Required := by
  refine splitGap ?_ step50771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50772⟩, step50773⟩, True.intro⟩, step50774⟩, True.intro⟩, step50775⟩, True.intro⟩, step50776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50777 : Forces 13 101 10 [1,2,0,0,5,0,7,0,0,8,4,6] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step50778 : Forces 13 101 10 [1,2,9,0,5,0,7,0,0,8,4,6] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step50779 : Forces 13 101 10 [1,2,0,9,5,0,7,0,0,8,4,6] [] Required := by
  refine priced 9 [(1,p 0xcae520e44831439882c518828c2)] ?_
  decide +kernel

theorem step50780 : Forces 13 101 10 [1,2,0,0,5,9,7,0,0,8,4,6] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(1667,p 0x1544841c2908)] ?_
  decide +kernel

theorem step166144 : Forces 13 101 12 [1,2,0,0,5,0,7,9,0,8,4,6] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step166145 : Forces 13 101 12 [1,2,11,0,5,0,7,9,0,8,4,6] [] Required := by
  refine priced 10000 [(714,p 0x64c4a0524e44831478a41852082902),(715,p 0x2a4a503c73142908),(714,p 0x4a523463142908)] ?_
  decide +kernel

theorem step166146 : Forces 13 101 12 [1,2,0,11,5,0,7,9,0,8,4,6] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step166147 : Forces 13 101 12 [1,2,0,0,5,11,7,9,0,8,4,6] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step166148 : Forces 13 101 12 [1,2,0,0,5,0,7,9,11,8,4,6] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step101311 : Forces 13 101 11 [1,2,0,0,5,0,7,9,0,8,4,6] [] Required := by
  refine splitGap ?_ step166144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166145⟩, step166146⟩, True.intro⟩, step166147⟩, True.intro⟩, True.intro⟩, step166148⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50781 : Forces 13 101 10 [1,2,0,0,5,0,7,9,0,8,4,6] [] Required := by
  refine advance 10 12 ?_ step101311
  decide +kernel

theorem step50782 : Forces 13 101 10 [1,2,0,0,5,0,7,0,9,8,4,6] [] Required := by
  refine priced 10002 [(111,p 0x64b41c990628f2c518828c2),(556,p 0x5ca41c88e628f2c518828c2),(222,p 0x54a41c88e628f24418820c2),(889,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step22591 : Forces 13 101 9 [1,2,0,0,5,0,7,0,0,8,4,6] [] Required := by
  refine splitGap ?_ step50777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50778⟩, step50779⟩, True.intro⟩, step50780⟩, True.intro⟩, step50781⟩, step50782⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10553 : Forces 13 101 8 [1,2,0,0,5,0,7,0,0,0,4,6] [] Required := by
  refine splitGap ?_ step22585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22586⟩, step22587⟩, True.intro⟩, step22588⟩, True.intro⟩, step22589⟩, step22590⟩, step22591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22592 : Forces 13 101 9 [1,2,0,0,5,0,0,7,0,0,4,6] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step22593 : Forces 13 101 9 [1,2,8,0,5,0,0,7,0,0,4,6] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step22594 : Forces 13 101 9 [1,2,0,8,5,0,0,7,0,0,4,6] [] Required := by
  refine priced 21 [(1,p 0x32c9894174c8314418834618830c2),(1,p 0x32c96941544831439882c518828c2)] ?_
  decide +kernel

theorem step50783 : Forces 13 101 10 [1,2,0,0,5,8,0,7,0,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step50784 : Forces 13 101 10 [1,2,9,0,5,8,0,7,0,0,4,6] [] Required := by
  refine priced 10002 [(488,p 0x1964b4a0992730939478c41862083102),(1219,p 0xca64a504473982908),(1220,p 0x2e992940739c2108),(244,p 0x94a439ce)] ?_
  decide +kernel

theorem step50785 : Forces 13 101 10 [1,2,0,9,5,8,0,7,0,0,4,6] [] Required := by
  refine priced 9997 [(476,p 0x1964c4a0a92730839441c834618830c2),(476,p 0x1964c4a0992730839439c82c518828c2),(477,p 0xa52839ce)] ?_
  decide +kernel

theorem step50786 : Forces 13 101 10 [1,2,0,0,5,8,9,7,0,0,4,6] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step50787 : Forces 13 101 10 [1,2,0,0,5,8,0,7,9,0,4,6] [] Required := by
  refine priced 9997 [(317,p 0x19314918a41724e612728f34618830c2),(477,p 0x19314918a41524e612728d2c518828c2),(158,p 0x19314918a41324e610728d2c518828c2),(159,p 0x2d4a0e73891c318818c2)] ?_
  decide +kernel

theorem step50788 : Forces 13 101 10 [1,2,0,0,5,8,0,7,0,9,4,6] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step22595 : Forces 13 101 9 [1,2,0,0,5,8,0,7,0,0,4,6] [] Required := by
  refine splitGap ?_ step50783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50784⟩, step50785⟩, True.intro⟩, True.intro⟩, step50786⟩, True.intro⟩, step50787⟩, step50788⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50789 : Forces 13 101 10 [1,2,0,0,5,0,8,7,0,0,4,6] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step50790 : Forces 13 101 10 [1,2,9,0,5,0,8,7,0,0,4,6] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step50791 : Forces 13 101 10 [1,2,0,9,5,0,8,7,0,0,4,6] [] Required := by
  refine priced 9 [(1,p 0x1964b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step50792 : Forces 13 101 10 [1,2,0,0,5,9,8,7,0,0,4,6] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step50793 : Forces 13 101 10 [1,2,0,0,5,0,8,7,9,0,4,6] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step166149 : Forces 13 101 12 [1,2,0,0,5,0,8,7,0,9,4,6] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step166150 : Forces 13 101 12 [1,2,11,0,5,0,8,7,0,9,4,6] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step166151 : Forces 13 101 12 [1,2,0,11,5,0,8,7,0,9,4,6] [] Required := by
  refine priced 10000 [(278,p 0x64c4a05a4e4c831441882c518828c2),(833,p 0x64b4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step166152 : Forces 13 101 12 [1,2,0,0,5,11,8,7,0,9,4,6] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step166153 : Forces 13 101 12 [1,2,0,0,5,0,8,7,11,9,4,6] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step101312 : Forces 13 101 11 [1,2,0,0,5,0,8,7,0,9,4,6] [] Required := by
  refine splitGap ?_ step166149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166150⟩, step166151⟩, True.intro⟩, step166152⟩, True.intro⟩, True.intro⟩, step166153⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50794 : Forces 13 101 10 [1,2,0,0,5,0,8,7,0,9,4,6] [] Required := by
  refine advance 10 12 ?_ step101312
  decide +kernel

theorem step22596 : Forces 13 101 9 [1,2,0,0,5,0,8,7,0,0,4,6] [] Required := by
  refine splitGap ?_ step50789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50790⟩, step50791⟩, True.intro⟩, step50792⟩, True.intro⟩, True.intro⟩, step50793⟩, step50794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22597 : Forces 13 101 9 [1,2,0,0,5,0,0,7,8,0,4,6] [] Required := by
  refine priced 10000 [(270,p 0x32629231482a992628f34618830c2),(451,p 0x32629231482a992628d2c518828c2),(270,p 0x32629231482a990628d2c518828c2),(90,p 0xa52879a318a1c318818c2)] ?_
  decide +kernel

theorem step50795 : Forces 13 101 10 [1,2,0,0,5,0,0,7,0,8,4,6] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step50796 : Forces 13 101 10 [1,2,9,0,5,0,0,7,0,8,4,6] [] Required := by
  refine collision 0 3 9 11 12 ?_
  decide +kernel

theorem step50797 : Forces 13 101 10 [1,2,0,9,5,0,0,7,0,8,4,6] [] Required := by
  refine priced 10000 [(333,p 0xc9894174c8314418834618830c2),(334,p 0xc98941544831439882c518828c2),(333,p 0xc96941344831439882c518828c2),(333,p 0x1e318c)] ?_
  decide +kernel

theorem step166154 : Forces 13 101 12 [1,2,0,0,5,9,0,7,0,8,4,6] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step166155 : Forces 13 101 12 [1,2,11,0,5,9,0,7,0,8,4,6] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step166156 : Forces 13 101 12 [1,2,0,11,5,9,0,7,0,8,4,6] [] Required := by
  refine priced 9 [(1,p 0x64c4a0990730839439c82c518828c2),(1,p 0x39ce)] ?_
  decide +kernel

theorem step166157 : Forces 13 101 12 [1,2,0,0,5,9,11,7,0,8,4,6] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step166158 : Forces 13 101 12 [1,2,0,0,5,9,0,7,11,8,4,6] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step101313 : Forces 13 101 11 [1,2,0,0,5,9,0,7,0,8,4,6] [] Required := by
  refine splitGap ?_ step166154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166155⟩, step166156⟩, True.intro⟩, True.intro⟩, step166157⟩, True.intro⟩, step166158⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50798 : Forces 13 101 10 [1,2,0,0,5,9,0,7,0,8,4,6] [] Required := by
  refine advance 10 12 ?_ step101313
  decide +kernel

theorem step166159 : Forces 13 101 12 [1,2,0,0,5,0,9,7,0,8,4,6] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step166160 : Forces 13 101 12 [1,2,11,0,5,0,9,7,0,8,4,6] [] Required := by
  refine priced 10000 [(714,p 0x64c4a0524e44831478a41852082902),(715,p 0x2a4a503c73142908),(714,p 0x4a523463142908)] ?_
  decide +kernel

theorem step166161 : Forces 13 101 12 [1,2,0,11,5,0,9,7,0,8,4,6] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step166162 : Forces 13 101 12 [1,2,0,0,5,11,9,7,0,8,4,6] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step166163 : Forces 13 101 12 [1,2,0,0,5,0,9,7,11,8,4,6] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step101314 : Forces 13 101 11 [1,2,0,0,5,0,9,7,0,8,4,6] [] Required := by
  refine splitGap ?_ step166159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166160⟩, step166161⟩, True.intro⟩, step166162⟩, True.intro⟩, True.intro⟩, step166163⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50799 : Forces 13 101 10 [1,2,0,0,5,0,9,7,0,8,4,6] [] Required := by
  refine advance 10 12 ?_ step101314
  decide +kernel

theorem step50800 : Forces 13 101 10 [1,2,0,0,5,0,0,7,9,8,4,6] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step22598 : Forces 13 101 9 [1,2,0,0,5,0,0,7,0,8,4,6] [] Required := by
  refine splitGap ?_ step50795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step50796⟩, step50797⟩, True.intro⟩, step50798⟩, step50799⟩, True.intro⟩, step50800⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10554 : Forces 13 101 8 [1,2,0,0,5,0,0,7,0,0,4,6] [] Required := by
  refine splitGap ?_ step22592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22593⟩, step22594⟩, True.intro⟩, step22595⟩, step22596⟩, True.intro⟩, step22597⟩, step22598⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
