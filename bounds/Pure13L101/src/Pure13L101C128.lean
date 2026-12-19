import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10853 : Forces 13 101 8 [1,2,0,0,0,0,5,6,0,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x19659312812939344f2c518828c2),(1,p 0x1965925281293913cd24418820c2),(1,p 0xcb2992940f34b1c318818c2)] ?_
  decide +kernel

theorem step10854 : Forces 13 101 8 [1,2,7,0,0,0,5,6,0,0,0,4] [] Required := by
  refine priced 10000 [(290,p 0xcb2c96940a49c8a258a41852082902),(72,p 0xcb2a94940949c8a258a41852082902),(725,p 0xcb2a94940949c8a258841842082102),(290,p 0xcb2a94940949c89e58841842082102),(72,p 0xcb2a92940949c89e58841842082102),(1667,p 0x195494a46962108)] ?_
  decide +kernel

theorem step23761 : Forces 13 101 9 [1,2,0,7,0,0,5,6,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c9a239482c518828c2),(1,p 0xcb2c92940949c89e314824418820c2),(1,p 0x6594c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step23762 : Forces 13 101 9 [1,2,8,7,0,0,5,6,0,0,0,4] [] Required := by
  refine collision 0 3 6 8 11 ?_
  decide +kernel

theorem step23763 : Forces 13 101 9 [1,2,0,7,8,0,5,6,0,0,0,4] [] Required := by
  refine priced 10000 [(370,p 0x65964c4a0524e4c831441882c518828c2),(186,p 0x65964b4a0524e4c831441882c518828c2),(370,p 0x65964b4a04a4e4c831439882c518828c2),(185,p 0x6595494a04a4e44731431882c518828c2),(926,p 0x2e5294)] ?_
  decide +kernel

theorem step23764 : Forces 13 101 9 [1,2,0,7,0,8,5,6,0,0,0,4] [] Required := by
  refine priced 10002 [(833,p 0x6595ca4a04a4e252622394824418820c2),(834,p 0x32caa525025271e314824418820c2),(833,p 0x2e5294)] ?_
  decide +kernel

theorem step23765 : Forces 13 101 9 [1,2,0,7,0,0,5,6,8,0,0,4] [] Required := by
  refine priced 9999 [(909,p 0x659314918a40a51c9a239482c518828c2),(121,p 0x32c96a48a52099a294824418820c2),(182,p 0x64a52889a294824418820c2),(485,p 0xb5ac318c)] ?_
  decide +kernel

theorem step53106 : Forces 13 101 10 [1,2,0,7,0,0,5,6,0,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step53107 : Forces 13 101 10 [1,2,9,7,0,0,5,6,0,8,0,4] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step53108 : Forces 13 101 10 [1,2,0,7,9,0,5,6,0,8,0,4] [] Required := by
  refine priced 10001 [(556,p 0x3262d464c4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step53109 : Forces 13 101 10 [1,2,0,7,0,9,5,6,0,8,0,4] [] Required := by
  refine priced 10002 [(476,p 0x3262d464b4a0524e25262241482c518828c2),(476,p 0x19316a2e525025271e314824418820c2),(477,p 0x19316a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step53110 : Forces 13 101 10 [1,2,0,7,0,0,5,6,9,8,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step104115 : Forces 13 101 11 [1,2,0,7,0,0,5,6,0,8,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step104116 : Forces 13 101 11 [1,2,10,7,0,0,5,6,0,8,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step104117 : Forces 13 101 11 [1,2,0,7,10,0,5,6,0,8,9,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step104118 : Forces 13 101 11 [1,2,0,7,0,10,5,6,0,8,9,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step104119 : Forces 13 101 11 [1,2,0,7,0,0,5,6,10,8,9,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step53111 : Forces 13 101 10 [1,2,0,7,0,0,5,6,0,8,9,4] [] Required := by
  refine splitGap ?_ step104115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104116⟩, True.intro⟩, step104117⟩, step104118⟩, True.intro⟩, True.intro⟩, step104119⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23766 : Forces 13 101 9 [1,2,0,7,0,0,5,6,0,8,0,4] [] Required := by
  refine splitGap ?_ step53106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53107⟩, True.intro⟩, step53108⟩, step53109⟩, True.intro⟩, True.intro⟩, step53110⟩, True.intro⟩, step53111⟩, True.intro⟩
  decide +kernel

theorem step53112 : Forces 13 101 10 [1,2,0,7,0,0,5,6,0,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step53113 : Forces 13 101 10 [1,2,9,7,0,0,5,6,0,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step53114 : Forces 13 101 10 [1,2,0,7,9,0,5,6,0,0,8,4] [] Required := by
  refine priced 10000 [(556,p 0x1964b4a0524e4c831441882c518828c2),(555,p 0x1964a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step104120 : Forces 13 101 11 [1,2,0,7,0,9,5,6,0,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step104121 : Forces 13 101 11 [1,2,10,7,0,9,5,6,0,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step104122 : Forces 13 101 11 [1,2,0,7,10,9,5,6,0,0,8,4] [] Required := by
  refine priced 9999 [(417,p 0x659312816938a4984a4a3c718838c2),(416,p 0x32c96940a49c4a4c2c518828c2),(1250,p 0x5294)] ?_
  decide +kernel

theorem step104123 : Forces 13 101 11 [1,2,0,7,0,9,5,6,10,0,8,4] [] Required := by
  refine priced 9996 [(333,p 0xc98a48c5205a8e294626414834618830c2),(1000,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step350616 : Forces 13 101 14 [1,2,0,7,0,9,5,6,0,10,8,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step350617 : Forces 13 101 14 [1,2,13,7,0,9,5,6,0,10,8,4] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step350618 : Forces 13 101 14 [1,2,0,7,13,9,5,6,0,10,8,4] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step350619 : Forces 13 101 14 [1,2,0,7,0,9,5,6,13,10,8,4] [] Required := by
  refine priced 10002 [(556,p 0x22394824418820c2),(555,p 0x1e394824418820c2),(556,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step257390 : Forces 13 101 13 [1,2,0,7,0,9,5,6,0,10,8,4] [] Required := by
  refine splitGap ?_ step350616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350617⟩, True.intro⟩, step350618⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350619⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169707 : Forces 13 101 12 [1,2,0,7,0,9,5,6,0,10,8,4] [] Required := by
  refine advance 10 12 ?_ step257390
  decide +kernel

theorem step104124 : Forces 13 101 11 [1,2,0,7,0,9,5,6,0,10,8,4] [] Required := by
  refine advance 6 8 ?_ step169707
  decide +kernel

theorem step53115 : Forces 13 101 10 [1,2,0,7,0,9,5,6,0,0,8,4] [] Required := by
  refine splitGap ?_ step104120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104121⟩, True.intro⟩, step104122⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104123⟩, step104124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53116 : Forces 13 101 10 [1,2,0,7,0,0,5,6,9,0,8,4] [] Required := by
  refine priced 10002 [(794,p 0x19314916a40a51c9a239482c518828c2),(105,p 0x19314916a40a51c99e314824418820c2),(212,p 0xc96a48a52099e314824418820c2),(159,p 0x64a52489a294824418820c2)] ?_
  decide +kernel

theorem step104125 : Forces 13 101 11 [1,2,0,7,0,0,5,6,0,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step104126 : Forces 13 101 11 [1,2,10,7,0,0,5,6,0,9,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step104127 : Forces 13 101 11 [1,2,0,7,10,0,5,6,0,9,8,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step104128 : Forces 13 101 11 [1,2,0,7,0,10,5,6,0,9,8,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step104129 : Forces 13 101 11 [1,2,0,7,0,0,5,6,10,9,8,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step53117 : Forces 13 101 10 [1,2,0,7,0,0,5,6,0,9,8,4] [] Required := by
  refine splitGap ?_ step104125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104126⟩, True.intro⟩, step104127⟩, step104128⟩, True.intro⟩, True.intro⟩, step104129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23767 : Forces 13 101 9 [1,2,0,7,0,0,5,6,0,0,8,4] [] Required := by
  refine splitGap ?_ step53112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53113⟩, True.intro⟩, step53114⟩, step53115⟩, True.intro⟩, True.intro⟩, step53116⟩, step53117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10855 : Forces 13 101 8 [1,2,0,7,0,0,5,6,0,0,0,4] [] Required := by
  refine splitGap ?_ step23761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23762⟩, True.intro⟩, step23763⟩, step23764⟩, True.intro⟩, True.intro⟩, step23765⟩, step23766⟩, step23767⟩, True.intro⟩
  decide +kernel

theorem step23768 : Forces 13 101 9 [1,2,0,0,7,0,5,6,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step23769 : Forces 13 101 9 [1,2,8,0,7,0,5,6,0,0,0,4] [] Required := by
  refine collision 0 3 6 8 11 ?_
  decide +kernel

theorem step23770 : Forces 13 101 9 [1,2,0,8,7,0,5,6,0,0,0,4] [] Required := by
  refine priced 10000 [(370,p 0x65964c4a0524e4c831441882c518828c2),(186,p 0x65964b4a0524e4c831441882c518828c2),(370,p 0x65964b4a04a4e4c831439882c518828c2),(185,p 0x6595494a04a4e44731431882c518828c2),(926,p 0x2e5294)] ?_
  decide +kernel

theorem step23771 : Forces 13 101 9 [1,2,0,0,7,8,5,6,0,0,0,4] [] Required := by
  refine priced 10002 [(152,p 0x65964c4a0624e312616929344818840c2),(101,p 0x65964c4a0624e2d2614929344818840c2),(151,p 0x65964c4a0624e2d2614929334618830c2),(1212,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step23772 : Forces 13 101 9 [1,2,0,0,7,0,5,6,8,0,0,4] [] Required := by
  refine priced 9 [(1,p 0x659314916a40a51c992628d2c518828c2)] ?_
  decide +kernel

theorem step53118 : Forces 13 101 10 [1,2,0,0,7,0,5,6,0,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step53119 : Forces 13 101 10 [1,2,9,0,7,0,5,6,0,8,0,4] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step53120 : Forces 13 101 10 [1,2,0,9,7,0,5,6,0,8,0,4] [] Required := by
  refine priced 10001 [(556,p 0x3262d464c4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step53121 : Forces 13 101 10 [1,2,0,0,7,9,5,6,0,8,0,4] [] Required := by
  refine priced 9998 [(333,p 0x3262d464c4a0624e29261492913c718838c2),(1000,p 0x64c5a8a92940d1c318818c2),(334,p 0x64c5a8a92940b1c318818c2),(333,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step53122 : Forces 13 101 10 [1,2,0,0,7,0,5,6,9,8,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step104130 : Forces 13 101 11 [1,2,0,0,7,0,5,6,0,8,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step104131 : Forces 13 101 11 [1,2,10,0,7,0,5,6,0,8,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step104132 : Forces 13 101 11 [1,2,0,10,7,0,5,6,0,8,9,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step104133 : Forces 13 101 11 [1,2,0,0,7,10,5,6,0,8,9,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step104134 : Forces 13 101 11 [1,2,0,0,7,0,5,6,10,8,9,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step53123 : Forces 13 101 10 [1,2,0,0,7,0,5,6,0,8,9,4] [] Required := by
  refine splitGap ?_ step104130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104131⟩, step104132⟩, True.intro⟩, step104133⟩, True.intro⟩, True.intro⟩, step104134⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23773 : Forces 13 101 9 [1,2,0,0,7,0,5,6,0,8,0,4] [] Required := by
  refine splitGap ?_ step53118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53119⟩, step53120⟩, True.intro⟩, step53121⟩, True.intro⟩, True.intro⟩, step53122⟩, True.intro⟩, step53123⟩, True.intro⟩
  decide +kernel

theorem step53124 : Forces 13 101 10 [1,2,0,0,7,0,5,6,0,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step53125 : Forces 13 101 10 [1,2,9,0,7,0,5,6,0,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step53126 : Forces 13 101 10 [1,2,0,9,7,0,5,6,0,0,8,4] [] Required := by
  refine priced 10000 [(556,p 0x1964b4a0524e4c831441882c518828c2),(555,p 0x1964a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step53127 : Forces 13 101 10 [1,2,0,0,7,9,5,6,0,0,8,4] [] Required := by
  refine priced 10006 [(417,p 0x1964c4a0624e2d261492933c718838c2),(1250,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step53128 : Forces 13 101 10 [1,2,0,0,7,0,5,6,9,0,8,4] [] Required := by
  refine priced 9999 [(952,p 0x19314918a40a51c992628f2c518828c2),(477,p 0x294a0c63091c318818c2)] ?_
  decide +kernel

theorem step104135 : Forces 13 101 11 [1,2,0,0,7,0,5,6,0,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step104136 : Forces 13 101 11 [1,2,10,0,7,0,5,6,0,9,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step104137 : Forces 13 101 11 [1,2,0,10,7,0,5,6,0,9,8,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step104138 : Forces 13 101 11 [1,2,0,0,7,10,5,6,0,9,8,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step104139 : Forces 13 101 11 [1,2,0,0,7,0,5,6,10,9,8,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step53129 : Forces 13 101 10 [1,2,0,0,7,0,5,6,0,9,8,4] [] Required := by
  refine splitGap ?_ step104135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104136⟩, step104137⟩, True.intro⟩, step104138⟩, True.intro⟩, True.intro⟩, step104139⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23774 : Forces 13 101 9 [1,2,0,0,7,0,5,6,0,0,8,4] [] Required := by
  refine splitGap ?_ step53124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53125⟩, step53126⟩, True.intro⟩, step53127⟩, True.intro⟩, True.intro⟩, step53128⟩, step53129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10856 : Forces 13 101 8 [1,2,0,0,7,0,5,6,0,0,0,4] [] Required := by
  refine splitGap ?_ step23768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23769⟩, step23770⟩, True.intro⟩, step23771⟩, True.intro⟩, True.intro⟩, step23772⟩, step23773⟩, step23774⟩, True.intro⟩
  decide +kernel

theorem step23775 : Forces 13 101 9 [1,2,0,0,0,7,5,6,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c4a4c44f2c518828c2),(1,p 0x6596494a04a4e3cd24418820c2),(1,p 0x32ca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step23776 : Forces 13 101 9 [1,2,8,0,0,7,5,6,0,0,0,4] [] Required := by
  refine collision 0 3 6 8 11 ?_
  decide +kernel

theorem step23777 : Forces 13 101 9 [1,2,0,8,0,7,5,6,0,0,0,4] [] Required := by
  refine priced 10002 [(833,p 0x6595ca4a04a4e252622394824418820c2),(834,p 0x32caa525025271e314824418820c2),(833,p 0x2e5294)] ?_
  decide +kernel

theorem step23778 : Forces 13 101 9 [1,2,0,0,8,7,5,6,0,0,0,4] [] Required := by
  refine priced 10002 [(152,p 0x65964c4a0624e312616929344818840c2),(101,p 0x65964c4a0624e2d2614929344818840c2),(151,p 0x65964c4a0624e2d2614929334618830c2),(1212,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step23779 : Forces 13 101 9 [1,2,0,0,0,7,5,6,8,0,0,4] [] Required := by
  refine priced 10002 [(250,p 0x659314918a40b51c528c4d13c618830c2),(438,p 0x659314916a40a51c528c4cd24418820c2),(187,p 0xcb262923cd24418820c2),(500,p 0xcae52923cb24418820c2)] ?_
  decide +kernel

theorem step53130 : Forces 13 101 10 [1,2,0,0,0,7,5,6,0,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step53131 : Forces 13 101 10 [1,2,9,0,0,7,5,6,0,8,0,4] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step53132 : Forces 13 101 10 [1,2,0,9,0,7,5,6,0,8,0,4] [] Required := by
  refine priced 10002 [(556,p 0x3262d464a4a0524e252622394824418820c2),(277,p 0x19316a2e5250252722394824418820c2),(834,p 0x19316a2a4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step53133 : Forces 13 101 10 [1,2,0,0,9,7,5,6,0,8,0,4] [] Required := by
  refine priced 9998 [(333,p 0x3262d464c4a0624e29261492913c718838c2),(1000,p 0x64c5a8a92940d1c318818c2),(334,p 0x64c5a8a92940b1c318818c2),(333,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step53134 : Forces 13 101 10 [1,2,0,0,0,7,5,6,9,8,0,4] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step104140 : Forces 13 101 11 [1,2,0,0,0,7,5,6,0,8,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step104141 : Forces 13 101 11 [1,2,10,0,0,7,5,6,0,8,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step404653 : Forces 13 101 15 [1,2,0,10,0,7,5,6,0,8,9,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step404654 : Forces 13 101 15 [1,2,14,10,0,7,5,6,0,8,9,4] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step404655 : Forces 13 101 15 [1,2,0,10,14,7,5,6,0,8,9,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step404656 : Forces 13 101 15 [1,2,0,10,0,7,5,6,14,8,9,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step350620 : Forces 13 101 14 [1,2,0,10,0,7,5,6,0,8,9,4] [] Required := by
  refine splitGap ?_ step404653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404654⟩, True.intro⟩, step404655⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404656⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257391 : Forces 13 101 13 [1,2,0,10,0,7,5,6,0,8,9,4] [] Required := by
  refine advance 10 12 ?_ step350620
  decide +kernel

theorem step169708 : Forces 13 101 12 [1,2,0,10,0,7,5,6,0,8,9,4] [] Required := by
  refine advance 5 7 ?_ step257391
  decide +kernel

theorem step104142 : Forces 13 101 11 [1,2,0,10,0,7,5,6,0,8,9,4] [] Required := by
  refine advance 6 8 ?_ step169708
  decide +kernel

theorem step104143 : Forces 13 101 11 [1,2,0,0,10,7,5,6,0,8,9,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step104144 : Forces 13 101 11 [1,2,0,0,0,7,5,6,10,8,9,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step53135 : Forces 13 101 10 [1,2,0,0,0,7,5,6,0,8,9,4] [] Required := by
  refine splitGap ?_ step104140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104141⟩, step104142⟩, step104143⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104144⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23780 : Forces 13 101 9 [1,2,0,0,0,7,5,6,0,8,0,4] [] Required := by
  refine splitGap ?_ step53130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53131⟩, step53132⟩, step53133⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53134⟩, True.intro⟩, step53135⟩, True.intro⟩
  decide +kernel

theorem step23781 : Forces 13 101 9 [1,2,0,0,0,7,5,6,0,0,8,4] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step10857 : Forces 13 101 8 [1,2,0,0,0,7,5,6,0,0,0,4] [] Required := by
  refine splitGap ?_ step23775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23776⟩, step23777⟩, step23778⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23779⟩, step23780⟩, step23781⟩, True.intro⟩
  decide +kernel

theorem step10858 : Forces 13 101 8 [1,2,0,0,0,0,5,6,7,0,0,4] [] Required := by
  refine priced 10003 [(247,p 0xcb26292314818a3954d134618830c2),(494,p 0xcb26292314816a3954cf2c518828c2),(864,p 0xc94a50d2c91c318818c2)] ?_
  decide +kernel

theorem step23782 : Forces 13 101 9 [1,2,0,0,0,0,5,6,0,7,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step23783 : Forces 13 101 9 [1,2,8,0,0,0,5,6,0,7,0,4] [] Required := by
  refine collision 0 3 6 8 11 ?_
  decide +kernel

theorem step53136 : Forces 13 101 10 [1,2,0,8,0,0,5,6,0,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step53137 : Forces 13 101 10 [1,2,9,8,0,0,5,6,0,7,0,4] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step53138 : Forces 13 101 10 [1,2,0,8,9,0,5,6,0,7,0,4] [] Required := by
  refine priced 10001 [(556,p 0x3262d464c4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step53139 : Forces 13 101 10 [1,2,0,8,0,9,5,6,0,7,0,4] [] Required := by
  refine priced 10002 [(159,p 0x3262d464c4a05a4e29262241482c518828c2),(317,p 0x3262d464b4a0524e25262241482c518828c2),(953,p 0x19316a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step53140 : Forces 13 101 10 [1,2,0,8,0,0,5,6,9,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step104145 : Forces 13 101 11 [1,2,0,8,0,0,5,6,0,7,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step104146 : Forces 13 101 11 [1,2,10,8,0,0,5,6,0,7,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step257392 : Forces 13 101 13 [1,2,0,8,10,0,5,6,0,7,9,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step257393 : Forces 13 101 13 [1,2,12,8,10,0,5,6,0,7,9,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step404657 : Forces 13 101 15 [1,2,0,8,10,12,5,6,0,7,9,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404658 : Forces 13 101 15 [1,2,14,8,10,12,5,6,0,7,9,4] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step404659 : Forces 13 101 15 [1,2,0,8,10,12,5,6,14,7,9,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step350621 : Forces 13 101 14 [1,2,0,8,10,12,5,6,0,7,9,4] [] Required := by
  refine splitGap ?_ step404657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404658⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404659⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257394 : Forces 13 101 13 [1,2,0,8,10,12,5,6,0,7,9,4] [] Required := by
  refine advance 10 12 ?_ step350621
  decide +kernel

theorem step257395 : Forces 13 101 13 [1,2,0,8,10,0,5,6,12,7,9,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step169709 : Forces 13 101 12 [1,2,0,8,10,0,5,6,0,7,9,4] [] Required := by
  refine splitGap ?_ step257392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257393⟩, True.intro⟩, True.intro⟩, step257394⟩, True.intro⟩, True.intro⟩, step257395⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104147 : Forces 13 101 11 [1,2,0,8,10,0,5,6,0,7,9,4] [] Required := by
  refine advance 6 8 ?_ step169709
  decide +kernel

theorem step257396 : Forces 13 101 13 [1,2,0,8,0,10,5,6,0,7,9,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step257397 : Forces 13 101 13 [1,2,12,8,0,10,5,6,0,7,9,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step257398 : Forces 13 101 13 [1,2,0,8,12,10,5,6,0,7,9,4] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step257399 : Forces 13 101 13 [1,2,0,8,0,10,5,6,12,7,9,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step169710 : Forces 13 101 12 [1,2,0,8,0,10,5,6,0,7,9,4] [] Required := by
  refine splitGap ?_ step257396 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257397⟩, True.intro⟩, step257398⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257399⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104148 : Forces 13 101 11 [1,2,0,8,0,10,5,6,0,7,9,4] [] Required := by
  refine advance 6 8 ?_ step169710
  decide +kernel

theorem step104149 : Forces 13 101 11 [1,2,0,8,0,0,5,6,10,7,9,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step53141 : Forces 13 101 10 [1,2,0,8,0,0,5,6,0,7,9,4] [] Required := by
  refine splitGap ?_ step104145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104146⟩, True.intro⟩, step104147⟩, step104148⟩, True.intro⟩, True.intro⟩, step104149⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23784 : Forces 13 101 9 [1,2,0,8,0,0,5,6,0,7,0,4] [] Required := by
  refine splitGap ?_ step53136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53137⟩, True.intro⟩, step53138⟩, step53139⟩, True.intro⟩, True.intro⟩, step53140⟩, True.intro⟩, step53141⟩, True.intro⟩
  decide +kernel

theorem step53142 : Forces 13 101 10 [1,2,0,0,8,0,5,6,0,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step53143 : Forces 13 101 10 [1,2,9,0,8,0,5,6,0,7,0,4] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step53144 : Forces 13 101 10 [1,2,0,9,8,0,5,6,0,7,0,4] [] Required := by
  refine priced 10001 [(556,p 0x3262d464c4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step53145 : Forces 13 101 10 [1,2,0,0,8,9,5,6,0,7,0,4] [] Required := by
  refine priced 9998 [(333,p 0x3262d464c4a0624e29261492913c718838c2),(1000,p 0x64c5a8a92940d1c318818c2),(334,p 0x64c5a8a92940b1c318818c2),(333,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step53146 : Forces 13 101 10 [1,2,0,0,8,0,5,6,9,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step104150 : Forces 13 101 11 [1,2,0,0,8,0,5,6,0,7,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step104151 : Forces 13 101 11 [1,2,10,0,8,0,5,6,0,7,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step257400 : Forces 13 101 13 [1,2,0,10,8,0,5,6,0,7,9,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step257401 : Forces 13 101 13 [1,2,12,10,8,0,5,6,0,7,9,4] [] Required := by
  refine priced 10000 [(833,p 0x64b4a0524e4483143988),(834,p 0x15252822318a)] ?_
  decide +kernel

theorem step257402 : Forces 13 101 13 [1,2,0,10,8,12,5,6,0,7,9,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step257403 : Forces 13 101 13 [1,2,0,10,8,0,5,6,12,7,9,4] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step169711 : Forces 13 101 12 [1,2,0,10,8,0,5,6,0,7,9,4] [] Required := by
  refine splitGap ?_ step257400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257401⟩, True.intro⟩, True.intro⟩, step257402⟩, True.intro⟩, True.intro⟩, step257403⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104152 : Forces 13 101 11 [1,2,0,10,8,0,5,6,0,7,9,4] [] Required := by
  refine advance 6 8 ?_ step169711
  decide +kernel

theorem step104153 : Forces 13 101 11 [1,2,0,0,8,10,5,6,0,7,9,4] [] Required := by
  refine priced 10000 [(3333,p 0xa92940b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step104154 : Forces 13 101 11 [1,2,0,0,8,0,5,6,10,7,9,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step53147 : Forces 13 101 10 [1,2,0,0,8,0,5,6,0,7,9,4] [] Required := by
  refine splitGap ?_ step104150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104151⟩, step104152⟩, True.intro⟩, step104153⟩, True.intro⟩, True.intro⟩, step104154⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23785 : Forces 13 101 9 [1,2,0,0,8,0,5,6,0,7,0,4] [] Required := by
  refine splitGap ?_ step53142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53143⟩, step53144⟩, True.intro⟩, step53145⟩, True.intro⟩, True.intro⟩, step53146⟩, True.intro⟩, step53147⟩, True.intro⟩
  decide +kernel

theorem step53148 : Forces 13 101 10 [1,2,0,0,0,8,5,6,0,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step53149 : Forces 13 101 10 [1,2,9,0,0,8,5,6,0,7,0,4] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step53150 : Forces 13 101 10 [1,2,0,9,0,8,5,6,0,7,0,4] [] Required := by
  refine priced 33 [(1,p 0x3262d464c4a05a4e29262241482c518828c2),(2,p 0x19316a2a5250252722314824418820c2),(2,p 0x19316a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step53151 : Forces 13 101 10 [1,2,0,0,9,8,5,6,0,7,0,4] [] Required := by
  refine priced 9998 [(333,p 0x3262d464c4a0624e29261492913c718838c2),(1000,p 0x64c5a8a92940d1c318818c2),(334,p 0x64c5a8a92940b1c318818c2),(333,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step53152 : Forces 13 101 10 [1,2,0,0,0,8,5,6,9,7,0,4] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step53153 : Forces 13 101 10 [1,2,0,0,0,8,5,6,0,7,9,4] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step23786 : Forces 13 101 9 [1,2,0,0,0,8,5,6,0,7,0,4] [] Required := by
  refine splitGap ?_ step53148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53149⟩, step53150⟩, step53151⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53152⟩, True.intro⟩, step53153⟩, True.intro⟩
  decide +kernel

theorem step23787 : Forces 13 101 9 [1,2,0,0,0,0,5,6,8,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step53154 : Forces 13 101 10 [1,2,0,0,0,0,5,6,0,7,8,4] [9] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step53155 : Forces 13 101 10 [1,2,9,0,0,0,5,6,0,7,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step104155 : Forces 13 101 11 [1,2,0,9,0,0,5,6,0,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step104156 : Forces 13 101 11 [1,2,10,9,0,0,5,6,0,7,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step104157 : Forces 13 101 11 [1,2,0,9,10,0,5,6,0,7,8,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step104158 : Forces 13 101 11 [1,2,0,9,0,10,5,6,0,7,8,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step104159 : Forces 13 101 11 [1,2,0,9,0,0,5,6,10,7,8,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step53156 : Forces 13 101 10 [1,2,0,9,0,0,5,6,0,7,8,4] [] Required := by
  refine splitGap ?_ step104155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104156⟩, True.intro⟩, step104157⟩, step104158⟩, True.intro⟩, True.intro⟩, step104159⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104160 : Forces 13 101 11 [1,2,0,0,9,0,5,6,0,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step104161 : Forces 13 101 11 [1,2,10,0,9,0,5,6,0,7,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step104162 : Forces 13 101 11 [1,2,0,10,9,0,5,6,0,7,8,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step104163 : Forces 13 101 11 [1,2,0,0,9,10,5,6,0,7,8,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step104164 : Forces 13 101 11 [1,2,0,0,9,0,5,6,10,7,8,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step53157 : Forces 13 101 10 [1,2,0,0,9,0,5,6,0,7,8,4] [] Required := by
  refine splitGap ?_ step104160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104161⟩, step104162⟩, True.intro⟩, step104163⟩, True.intro⟩, True.intro⟩, step104164⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104165 : Forces 13 101 11 [1,2,0,0,0,9,5,6,0,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step104166 : Forces 13 101 11 [1,2,10,0,0,9,5,6,0,7,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step350622 : Forces 13 101 14 [1,2,0,10,0,9,5,6,0,7,8,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step350623 : Forces 13 101 14 [1,2,13,10,0,9,5,6,0,7,8,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step444605 : Forces 13 101 17 [1,2,0,10,13,9,5,6,0,7,8,4] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step444606 : Forces 13 101 17 [1,2,16,10,13,9,5,6,0,7,8,4] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step444607 : Forces 13 101 17 [1,2,0,10,13,9,5,6,16,7,8,4] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step432528 : Forces 13 101 16 [1,2,0,10,13,9,5,6,0,7,8,4] [] Required := by
  refine splitGap ?_ step444605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444607⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404660 : Forces 13 101 15 [1,2,0,10,13,9,5,6,0,7,8,4] [] Required := by
  refine advance 9 11 ?_ step432528
  decide +kernel

theorem step350624 : Forces 13 101 14 [1,2,0,10,13,9,5,6,0,7,8,4] [] Required := by
  refine advance 5 7 ?_ step404660
  decide +kernel

theorem step350625 : Forces 13 101 14 [1,2,0,10,0,9,5,6,13,7,8,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step257404 : Forces 13 101 13 [1,2,0,10,0,9,5,6,0,7,8,4] [] Required := by
  refine splitGap ?_ step350622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350623⟩, True.intro⟩, step350624⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350625⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169712 : Forces 13 101 12 [1,2,0,10,0,9,5,6,0,7,8,4] [] Required := by
  refine advance 10 12 ?_ step257404
  decide +kernel

theorem step104167 : Forces 13 101 11 [1,2,0,10,0,9,5,6,0,7,8,4] [] Required := by
  refine advance 6 8 ?_ step169712
  decide +kernel

theorem step104168 : Forces 13 101 11 [1,2,0,0,10,9,5,6,0,7,8,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step104169 : Forces 13 101 11 [1,2,0,0,0,9,5,6,10,7,8,4] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step53158 : Forces 13 101 10 [1,2,0,0,0,9,5,6,0,7,8,4] [] Required := by
  refine splitGap ?_ step104165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104166⟩, step104167⟩, step104168⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104169⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53159 : Forces 13 101 10 [1,2,0,0,0,0,5,6,9,7,8,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step23788 : Forces 13 101 9 [1,2,0,0,0,0,5,6,0,7,8,4] [] Required := by
  refine splitGap ?_ step53154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53155⟩, step53156⟩, step53157⟩, step53158⟩, True.intro⟩, True.intro⟩, step53159⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10859 : Forces 13 101 8 [1,2,0,0,0,0,5,6,0,7,0,4] [] Required := by
  refine splitGap ?_ step23782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23783⟩, step23784⟩, step23785⟩, step23786⟩, True.intro⟩, True.intro⟩, step23787⟩, True.intro⟩, step23788⟩, True.intro⟩
  decide +kernel

theorem step10860 : Forces 13 101 8 [1,2,0,0,0,0,5,6,0,0,7,4] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step4325 : Forces 13 101 7 [1,2,0,0,0,0,5,6,0,0,0,4] [] Required := by
  refine splitGap ?_ step10853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10854⟩, step10855⟩, step10856⟩, step10857⟩, True.intro⟩, True.intro⟩, step10858⟩, step10859⟩, step10860⟩, True.intro⟩
  decide +kernel

theorem step10861 : Forces 13 101 8 [1,2,0,0,0,0,5,0,6,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x1964c524c92839344f2c518828c2),(1,p 0x1964c52499283913cd24418820c2),(1,p 0x64c528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step10862 : Forces 13 101 8 [1,2,7,0,0,0,5,0,6,0,0,4] [] Required := by
  refine priced 10001 [(667,p 0xcb2629254a41c9a268a41852082902),(666,p 0xcb25a924c941c79e58841842082102),(667,p 0xc94a5084207962108),(667,p 0x32529421081a294a)] ?_
  decide +kernel

theorem step23789 : Forces 13 101 9 [1,2,0,7,0,0,5,0,6,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a239482c518828c2),(1,p 0xcb262924c941c89e314824418820c2),(1,p 0x3262944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step23790 : Forces 13 101 9 [1,2,8,7,0,0,5,0,6,0,0,4] [] Required := by
  refine priced 10 [(1,p 0x1964c52499283913c52902946),(1,p 0x1964a52499283913c52902946)] ?_
  decide +kernel

theorem step23791 : Forces 13 101 9 [1,2,0,7,8,0,5,0,6,0,0,4] [] Required := by
  refine priced 9999 [(833,p 0x65931492e520e4c831439882c518828c2),(278,p 0x65931492a4a0e44731439882c518828c2),(556,p 0x5ca528318c)] ?_
  decide +kernel

theorem step23792 : Forces 13 101 9 [1,2,0,7,0,8,5,0,6,0,0,4] [] Required := by
  refine priced 10002 [(476,p 0x65931492a520e25062239482c518828c2),(476,p 0x65931492a4a0e25061e394824418820c2),(477,p 0x6593149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step23793 : Forces 13 101 9 [1,2,0,7,0,0,5,8,6,0,0,4] [] Required := by
  refine priced 9999 [(909,p 0x659314918a40a51c9a239482c518828c2),(121,p 0x32c96a48a52099a294824418820c2),(182,p 0x64a52889a294824418820c2),(485,p 0xb5ac318c)] ?_
  decide +kernel

theorem step23794 : Forces 13 101 9 [1,2,0,7,0,0,5,0,6,8,0,4] [] Required := by
  refine priced 9997 [(56,p 0x64c5a862d264b41c9a239482c518828c2),(57,p 0x64c5a862d264b41c99e39482c518828c2),(395,p 0x64c5a862d254a41c89e39482c518828c2),(509,p 0x64c5a862d254a41c89e394824418820c2),(339,p 0x64c5a862d254941c89e394824418820c2),(56,p 0x64c5a862d254941c89e314824418820c2)] ?_
  decide +kernel

theorem step53160 : Forces 13 101 10 [1,2,0,7,0,0,5,0,6,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step53161 : Forces 13 101 10 [1,2,9,7,0,0,5,0,6,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step53162 : Forces 13 101 10 [1,2,0,7,9,0,5,0,6,0,8,4] [] Required := by
  refine priced 16 [(1,p 0x1931492e520e4c831439882c518828c2),(1,p 0x1931492a4a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step53163 : Forces 13 101 10 [1,2,0,7,0,9,5,0,6,0,8,4] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step53164 : Forces 13 101 10 [1,2,0,7,0,0,5,9,6,0,8,4] [] Required := by
  refine priced 10002 [(794,p 0x19314916a40a51c9a239482c518828c2),(105,p 0x19314916a40a51c99e314824418820c2),(212,p 0xc96a48a52099e314824418820c2),(159,p 0x64a52489a294824418820c2)] ?_
  decide +kernel

theorem step53165 : Forces 13 101 10 [1,2,0,7,0,0,5,0,6,9,8,4] [] Required := by
  refine priced 9999 [(156,p 0x64a41c9a239482c518828c2),(313,p 0x5ca41c89e39482c518828c2),(156,p 0x54a41c89e39482c418820c2),(625,p 0x54941c89e394824418820c2),(156,p 0x54941c89e314824418820c2)] ?_
  decide +kernel

theorem step23795 : Forces 13 101 9 [1,2,0,7,0,0,5,0,6,0,8,4] [] Required := by
  refine splitGap ?_ step53160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53161⟩, True.intro⟩, step53162⟩, step53163⟩, True.intro⟩, step53164⟩, True.intro⟩, step53165⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10863 : Forces 13 101 8 [1,2,0,7,0,0,5,0,6,0,0,4] [] Required := by
  refine splitGap ?_ step23789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23790⟩, True.intro⟩, step23791⟩, step23792⟩, True.intro⟩, step23793⟩, True.intro⟩, step23794⟩, step23795⟩, True.intro⟩
  decide +kernel

end Pure13L101
