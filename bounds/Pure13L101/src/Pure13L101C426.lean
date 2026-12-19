import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step60112 : Forces 13 101 10 [1,4,0,0,7,0,6,2,0,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step60113 : Forces 13 101 10 [1,4,9,0,7,0,6,2,0,0,0,3] [] Required := by
  refine priced 6 [(1,p 0x65954a4a0524e44831458a41842082102)] ?_
  decide +kernel

theorem step60114 : Forces 13 101 10 [1,4,0,9,7,0,6,2,0,0,0,3] [] Required := by
  refine priced 10001 [(278,p 0x65964c4a0624e54931441882c518828c2),(833,p 0x6595ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step60115 : Forces 13 101 10 [1,4,0,0,7,9,6,2,0,0,0,3] [] Required := by
  refine priced 4 [(1,p 0x19655252812938d24318818c2)] ?_
  decide +kernel

theorem step60116 : Forces 13 101 10 [1,4,0,0,7,0,6,2,9,0,0,3] [] Required := by
  refine priced 9999 [(278,p 0x659314918a40c51ca9462912c518828c2),(139,p 0x659314918a40a51c992628f2c518828c2),(416,p 0x32c98a48c520990628f2c518828c2),(139,p 0x32c98a48a520990628f2c518828c2),(1250,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step112610 : Forces 13 101 11 [1,4,0,0,7,0,6,2,0,9,0,3] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step112611 : Forces 13 101 11 [1,4,10,0,7,0,6,2,0,9,0,3] [] Required := by
  refine priced 10000 [(385,p 0x3262d464c4a0524e4c831468a41852082902),(1025,p 0x3262d454a4a04a4e44831458a41842082102),(128,p 0xc98b515292812939120c5162106)] ?_
  decide +kernel

theorem step112612 : Forces 13 101 11 [1,4,0,10,7,0,6,2,0,9,0,3] [] Required := by
  refine priced 10000 [(556,p 0x3262d464b4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step112613 : Forces 13 101 11 [1,4,0,0,7,10,6,2,0,9,0,3] [] Required := by
  refine priced 10005 [(320,p 0x3262d464c4a0624e312614929344818840c2),(91,p 0x3262d464c4a0624e31261492912c518828c2),(1142,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step112614 : Forces 13 101 11 [1,4,0,0,7,0,6,2,10,9,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step180168 : Forces 13 101 12 [1,4,0,0,7,0,6,2,0,9,10,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step268125 : Forces 13 101 13 [1,4,11,0,7,0,6,2,0,9,10,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step268126 : Forces 13 101 13 [1,4,11,12,7,0,6,2,0,9,10,3] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step268127 : Forces 13 101 13 [1,4,11,0,7,12,6,2,0,9,10,3] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step268128 : Forces 13 101 13 [1,4,11,0,7,0,6,2,12,9,10,3] [] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step180169 : Forces 13 101 12 [1,4,11,0,7,0,6,2,0,9,10,3] [] Required := by
  refine splitGap ?_ step268125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step268126⟩, True.intro⟩, step268127⟩, True.intro⟩, True.intro⟩, step268128⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180170 : Forces 13 101 12 [1,4,0,11,7,0,6,2,0,9,10,3] [] Required := by
  refine priced 10000 [(185,p 0x64c4a05a4e4c831441882c518828c2),(371,p 0x64a4a0524e4c831441882c518828c2),(555,p 0x64a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step180171 : Forces 13 101 12 [1,4,0,0,7,11,6,2,0,9,10,3] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step180172 : Forces 13 101 12 [1,4,0,0,7,0,6,2,11,9,10,3] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step112615 : Forces 13 101 11 [1,4,0,0,7,0,6,2,0,9,10,3] [] Required := by
  refine splitGap ?_ step180168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180169⟩, step180170⟩, True.intro⟩, step180171⟩, True.intro⟩, True.intro⟩, step180172⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60117 : Forces 13 101 10 [1,4,0,0,7,0,6,2,0,9,0,3] [] Required := by
  refine splitGap ?_ step112610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112611⟩, step112612⟩, True.intro⟩, step112613⟩, True.intro⟩, True.intro⟩, step112614⟩, True.intro⟩, step112615⟩, True.intro⟩
  decide +kernel

theorem step112616 : Forces 13 101 11 [1,4,0,0,7,0,6,2,0,0,9,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step180173 : Forces 13 101 12 [1,4,10,0,7,0,6,2,0,0,9,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step180174 : Forces 13 101 12 [1,4,10,11,7,0,6,2,0,0,9,3] [] Required := by
  refine priced 8 [(1,p 0x1964a4a0524e4483143988)] ?_
  decide +kernel

theorem step180175 : Forces 13 101 12 [1,4,10,0,7,11,6,2,0,0,9,3] [] Required := by
  refine priced 10000 [(1667,p 0x6532528162106),(1666,p 0x174c94a02908),(1667,p 0x154c94a02108)] ?_
  decide +kernel

theorem step180176 : Forces 13 101 12 [1,4,10,0,7,0,6,2,11,0,9,3] [] Required := by
  refine priced 42 [(1,p 0xc98a48c520628e4c931478c41852082902),(2,p 0xc98a48c520528e4c931478c41852082902),(1,p 0xc98a48c520528e4c931468a41852082902)] ?_
  decide +kernel

theorem step357632 : Forces 13 101 14 [1,4,10,0,7,0,6,2,0,11,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step357633 : Forces 13 101 14 [1,4,10,13,7,0,6,2,0,11,9,3] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step357634 : Forces 13 101 14 [1,4,10,0,7,13,6,2,0,11,9,3] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step357635 : Forces 13 101 14 [1,4,10,0,7,0,6,2,13,11,9,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step268129 : Forces 13 101 13 [1,4,10,0,7,0,6,2,0,11,9,3] [] Required := by
  refine splitGap ?_ step357632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step357633⟩, True.intro⟩, step357634⟩, True.intro⟩, True.intro⟩, step357635⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180177 : Forces 13 101 12 [1,4,10,0,7,0,6,2,0,11,9,3] [] Required := by
  refine advance 10 12 ?_ step268129
  decide +kernel

theorem step112617 : Forces 13 101 11 [1,4,10,0,7,0,6,2,0,0,9,3] [] Required := by
  refine splitGap ?_ step180173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180174⟩, True.intro⟩, step180175⟩, True.intro⟩, True.intro⟩, step180176⟩, step180177⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112618 : Forces 13 101 11 [1,4,0,10,7,0,6,2,0,0,9,3] [] Required := by
  refine priced 10001 [(741,p 0x1964c4a0524e4c831441882c518828c2),(370,p 0x1954a4a04a4e44831431882c518828c2),(741,p 0x5294)] ?_
  decide +kernel

theorem step112619 : Forces 13 101 11 [1,4,0,0,7,10,6,2,0,0,9,3] [] Required := by
  refine priced 9994 [(169,p 0x1964c4a0624e312614929344818840c2),(339,p 0x1964c4a05a4e252612929134518828c2),(1187,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step112620 : Forces 13 101 11 [1,4,0,0,7,0,6,2,10,0,9,3] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step180178 : Forces 13 101 12 [1,4,0,0,7,0,6,2,0,10,9,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step357636 : Forces 13 101 14 [1,4,11,0,7,0,6,2,0,10,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step408195 : Forces 13 101 15 [1,4,11,13,7,0,6,2,0,10,9,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step408196 : Forces 13 101 15 [1,4,11,13,7,14,6,2,0,10,9,3] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step408197 : Forces 13 101 15 [1,4,11,13,7,0,6,2,14,10,9,3] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step357637 : Forces 13 101 14 [1,4,11,13,7,0,6,2,0,10,9,3] [] Required := by
  refine splitGap ?_ step408195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408196⟩, True.intro⟩, True.intro⟩, step408197⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357638 : Forces 13 101 14 [1,4,11,0,7,13,6,2,0,10,9,3] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step357639 : Forces 13 101 14 [1,4,11,0,7,0,6,2,13,10,9,3] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step268130 : Forces 13 101 13 [1,4,11,0,7,0,6,2,0,10,9,3] [] Required := by
  refine splitGap ?_ step357636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step357637⟩, True.intro⟩, step357638⟩, True.intro⟩, True.intro⟩, step357639⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180179 : Forces 13 101 12 [1,4,11,0,7,0,6,2,0,10,9,3] [] Required := by
  refine advance 10 12 ?_ step268130
  decide +kernel

theorem step180180 : Forces 13 101 12 [1,4,0,11,7,0,6,2,0,10,9,3] [] Required := by
  refine priced 10001 [(741,p 0x64c4a0524e4c831441882c518828c2),(370,p 0x54a4a04a4e44831431882c418820c2),(741,p 0x18c6)] ?_
  decide +kernel

theorem step180181 : Forces 13 101 12 [1,4,0,0,7,11,6,2,0,10,9,3] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step180182 : Forces 13 101 12 [1,4,0,0,7,0,6,2,11,10,9,3] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step112621 : Forces 13 101 11 [1,4,0,0,7,0,6,2,0,10,9,3] [] Required := by
  refine splitGap ?_ step180178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180179⟩, step180180⟩, True.intro⟩, step180181⟩, True.intro⟩, True.intro⟩, step180182⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60118 : Forces 13 101 10 [1,4,0,0,7,0,6,2,0,0,9,3] [] Required := by
  refine splitGap ?_ step112616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112617⟩, step112618⟩, True.intro⟩, step112619⟩, True.intro⟩, True.intro⟩, step112620⟩, step112621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28021 : Forces 13 101 9 [1,4,0,0,7,0,6,2,0,0,0,3] [] Required := by
  refine splitGap ?_ step60112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60113⟩, step60114⟩, True.intro⟩, step60115⟩, True.intro⟩, True.intro⟩, step60116⟩, step60117⟩, step60118⟩, True.intro⟩
  decide +kernel

theorem step12779 : Forces 13 101 8 [1,4,0,0,7,0,6,2,0,0,0,3] [] Required := by
  refine advance 6 8 ?_ step28021
  decide +kernel

theorem step12780 : Forces 13 101 8 [1,4,0,0,0,7,6,2,0,0,0,3] [] Required := by
  refine priced 9997 [(46,p 0xcb2c98940c49c624c4d344818840c2),(1019,p 0xcb2b94940949c4a4c44d24418820c2),(185,p 0x6595494a04a4e3cd24418820c2),(648,p 0x32ca64a5034b1c318818c2),(509,p 0x5ca5282108)] ?_
  decide +kernel

theorem step12781 : Forces 13 101 8 [1,4,0,0,0,0,6,2,7,0,0,3] [] Required := by
  refine priced 10003 [(194,p 0xcb26292314818a3954d13c518828c2),(583,p 0xcb26292314818a3934cf2c518828c2),(485,p 0xc94a5112c91c318818c2),(388,p 0x62d62c91c318818c2)] ?_
  decide +kernel

theorem step60119 : Forces 13 101 10 [1,4,0,0,0,0,6,2,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step60120 : Forces 13 101 10 [1,4,9,0,0,0,6,2,0,7,0,3] [] Required := by
  refine priced 5 [(1,p 0x64c5a8a94940949c89e58841842082102),(1,p 0xb5ac294a)] ?_
  decide +kernel

theorem step112622 : Forces 13 101 11 [1,4,0,9,0,0,6,2,0,7,0,3] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step112623 : Forces 13 101 11 [1,4,10,9,0,0,6,2,0,7,0,3] [] Required := by
  refine priced 5 [(1,p 0x64c5a8a94940949c89e2948)] ?_
  decide +kernel

theorem step112624 : Forces 13 101 11 [1,4,0,9,10,0,6,2,0,7,0,3] [] Required := by
  refine priced 10000 [(556,p 0x3262d464b4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step112625 : Forces 13 101 11 [1,4,0,9,0,10,6,2,0,7,0,3] [] Required := by
  refine priced 9999 [(370,p 0x3262d464c4a0624e292626414844618830c2),(93,p 0x3262d464c4a05a4e292622414834518828c2),(648,p 0x19316a2a525025271e294824418820c2)] ?_
  decide +kernel

theorem step112626 : Forces 13 101 11 [1,4,0,9,0,0,6,2,10,7,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step180183 : Forces 13 101 12 [1,4,0,9,0,0,6,2,0,7,10,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step180184 : Forces 13 101 12 [1,4,11,9,0,0,6,2,0,7,10,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step180185 : Forces 13 101 12 [1,4,0,9,11,0,6,2,0,7,10,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step180186 : Forces 13 101 12 [1,4,0,9,0,11,6,2,0,7,10,3] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step180187 : Forces 13 101 12 [1,4,0,9,0,0,6,2,11,7,10,3] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step112627 : Forces 13 101 11 [1,4,0,9,0,0,6,2,0,7,10,3] [] Required := by
  refine splitGap ?_ step180183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180184⟩, True.intro⟩, step180185⟩, step180186⟩, True.intro⟩, True.intro⟩, step180187⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60121 : Forces 13 101 10 [1,4,0,9,0,0,6,2,0,7,0,3] [] Required := by
  refine splitGap ?_ step112622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112623⟩, True.intro⟩, step112624⟩, step112625⟩, True.intro⟩, True.intro⟩, step112626⟩, True.intro⟩, step112627⟩, True.intro⟩
  decide +kernel

theorem step112628 : Forces 13 101 11 [1,4,0,0,9,0,6,2,0,7,0,3] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step112629 : Forces 13 101 11 [1,4,10,0,9,0,6,2,0,7,0,3] [] Required := by
  refine priced 10000 [(385,p 0x3262d464c4a0524e4c831468a41852082902),(1025,p 0x3262d454a4a04a4e44831458a41842082102),(128,p 0xc98b515292812939120c5162106)] ?_
  decide +kernel

theorem step112630 : Forces 13 101 11 [1,4,0,10,9,0,6,2,0,7,0,3] [] Required := by
  refine priced 10000 [(556,p 0x3262d464b4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step112631 : Forces 13 101 11 [1,4,0,0,9,10,6,2,0,7,0,3] [] Required := by
  refine priced 9997 [(526,p 0x3262d464c4a0624e29261292913c618830c2),(1053,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step112632 : Forces 13 101 11 [1,4,0,0,9,0,6,2,10,7,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step180188 : Forces 13 101 12 [1,4,0,0,9,0,6,2,0,7,10,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step268131 : Forces 13 101 13 [1,4,11,0,9,0,6,2,0,7,10,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step408198 : Forces 13 101 15 [1,4,11,12,9,0,6,2,0,7,10,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step408199 : Forces 13 101 15 [1,4,11,12,9,14,6,2,0,7,10,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step408200 : Forces 13 101 15 [1,4,11,12,9,0,6,2,14,7,10,3] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step357640 : Forces 13 101 14 [1,4,11,12,9,0,6,2,0,7,10,3] [] Required := by
  refine splitGap ?_ step408198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408199⟩, True.intro⟩, True.intro⟩, step408200⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268132 : Forces 13 101 13 [1,4,11,12,9,0,6,2,0,7,10,3] [] Required := by
  refine advance 10 12 ?_ step357640
  decide +kernel

theorem step268133 : Forces 13 101 13 [1,4,11,0,9,12,6,2,0,7,10,3] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step268134 : Forces 13 101 13 [1,4,11,0,9,0,6,2,12,7,10,3] [] Required := by
  refine collision 6 9 9 12 20 ?_
  decide +kernel

theorem step180189 : Forces 13 101 12 [1,4,11,0,9,0,6,2,0,7,10,3] [] Required := by
  refine splitGap ?_ step268131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step268132⟩, True.intro⟩, step268133⟩, True.intro⟩, True.intro⟩, step268134⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180190 : Forces 13 101 12 [1,4,0,11,9,0,6,2,0,7,10,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step180191 : Forces 13 101 12 [1,4,0,0,9,11,6,2,0,7,10,3] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step180192 : Forces 13 101 12 [1,4,0,0,9,0,6,2,11,7,10,3] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step112633 : Forces 13 101 11 [1,4,0,0,9,0,6,2,0,7,10,3] [] Required := by
  refine splitGap ?_ step180188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180189⟩, step180190⟩, True.intro⟩, step180191⟩, True.intro⟩, True.intro⟩, step180192⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60122 : Forces 13 101 10 [1,4,0,0,9,0,6,2,0,7,0,3] [] Required := by
  refine splitGap ?_ step112628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112629⟩, step112630⟩, True.intro⟩, step112631⟩, True.intro⟩, True.intro⟩, step112632⟩, True.intro⟩, step112633⟩, True.intro⟩
  decide +kernel

theorem step60123 : Forces 13 101 10 [1,4,0,0,0,9,6,2,0,7,0,3] [] Required := by
  refine priced 80 [(3,p 0x64c5a8c98940c49c524c45134518828c2),(6,p 0x3262d454a4a04a4e44d24418820c2),(2,p 0x19316a264a5034b24318818c2),(2,p 0x19316a264a502c91c318818c2)] ?_
  decide +kernel

theorem step60124 : Forces 13 101 10 [1,4,0,0,0,0,6,2,9,7,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step112634 : Forces 13 101 11 [1,4,0,0,0,0,6,2,0,7,9,3] [10] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step112635 : Forces 13 101 11 [1,4,10,0,0,0,6,2,0,7,9,3] [] Required := by
  refine priced 5 [(1,p 0xa94940949c89e58841842082102)] ?_
  decide +kernel

theorem step180193 : Forces 13 101 12 [1,4,0,10,0,0,6,2,0,7,9,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step180194 : Forces 13 101 12 [1,4,11,10,0,0,6,2,0,7,9,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step357641 : Forces 13 101 14 [1,4,0,10,11,0,6,2,0,7,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step408201 : Forces 13 101 15 [1,4,13,10,11,0,6,2,0,7,9,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step433865 : Forces 13 101 16 [1,4,13,10,11,14,6,2,0,7,9,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step433866 : Forces 13 101 16 [1,4,13,10,11,14,6,2,15,7,9,3] [] Required := by
  refine collision 2 5 8 12 34 ?_
  decide +kernel

theorem step408202 : Forces 13 101 15 [1,4,13,10,11,14,6,2,0,7,9,3] [] Required := by
  refine splitGap ?_ step433865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433866⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408203 : Forces 13 101 15 [1,4,13,10,11,0,6,2,14,7,9,3] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step357642 : Forces 13 101 14 [1,4,13,10,11,0,6,2,0,7,9,3] [] Required := by
  refine splitGap ?_ step408201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408202⟩, True.intro⟩, True.intro⟩, step408203⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357643 : Forces 13 101 14 [1,4,0,10,11,13,6,2,0,7,9,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step357644 : Forces 13 101 14 [1,4,0,10,11,0,6,2,13,7,9,3] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step268135 : Forces 13 101 13 [1,4,0,10,11,0,6,2,0,7,9,3] [] Required := by
  refine splitGap ?_ step357641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357642⟩, True.intro⟩, True.intro⟩, step357643⟩, True.intro⟩, True.intro⟩, step357644⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180195 : Forces 13 101 12 [1,4,0,10,11,0,6,2,0,7,9,3] [] Required := by
  refine advance 10 12 ?_ step268135
  decide +kernel

theorem step180196 : Forces 13 101 12 [1,4,0,10,0,11,6,2,0,7,9,3] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step180197 : Forces 13 101 12 [1,4,0,10,0,0,6,2,11,7,9,3] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step112636 : Forces 13 101 11 [1,4,0,10,0,0,6,2,0,7,9,3] [] Required := by
  refine splitGap ?_ step180193 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180194⟩, True.intro⟩, step180195⟩, step180196⟩, True.intro⟩, True.intro⟩, step180197⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180198 : Forces 13 101 12 [1,4,0,0,10,0,6,2,0,7,9,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step180199 : Forces 13 101 12 [1,4,11,0,10,0,6,2,0,7,9,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step357645 : Forces 13 101 14 [1,4,0,11,10,0,6,2,0,7,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step408204 : Forces 13 101 15 [1,4,13,11,10,0,6,2,0,7,9,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step408205 : Forces 13 101 15 [1,4,13,11,10,14,6,2,0,7,9,3] [] Required := by
  refine collision 2 4 4 6 24 ?_
  decide +kernel

theorem step408206 : Forces 13 101 15 [1,4,13,11,10,0,6,2,14,7,9,3] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step357646 : Forces 13 101 14 [1,4,13,11,10,0,6,2,0,7,9,3] [] Required := by
  refine splitGap ?_ step408204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408205⟩, True.intro⟩, True.intro⟩, step408206⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357647 : Forces 13 101 14 [1,4,0,11,10,13,6,2,0,7,9,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step357648 : Forces 13 101 14 [1,4,0,11,10,0,6,2,13,7,9,3] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step268136 : Forces 13 101 13 [1,4,0,11,10,0,6,2,0,7,9,3] [] Required := by
  refine splitGap ?_ step357645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357646⟩, True.intro⟩, True.intro⟩, step357647⟩, True.intro⟩, True.intro⟩, step357648⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180200 : Forces 13 101 12 [1,4,0,11,10,0,6,2,0,7,9,3] [] Required := by
  refine advance 10 12 ?_ step268136
  decide +kernel

theorem step180201 : Forces 13 101 12 [1,4,0,0,10,11,6,2,0,7,9,3] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step180202 : Forces 13 101 12 [1,4,0,0,10,0,6,2,11,7,9,3] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step112637 : Forces 13 101 11 [1,4,0,0,10,0,6,2,0,7,9,3] [] Required := by
  refine splitGap ?_ step180198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180199⟩, step180200⟩, True.intro⟩, step180201⟩, True.intro⟩, True.intro⟩, step180202⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112638 : Forces 13 101 11 [1,4,0,0,0,10,6,2,0,7,9,3] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step112639 : Forces 13 101 11 [1,4,0,0,0,0,6,2,10,7,9,3] [] Required := by
  refine collision 7 9 10 12 12 ?_
  decide +kernel

theorem step60125 : Forces 13 101 10 [1,4,0,0,0,0,6,2,0,7,9,3] [] Required := by
  refine splitGap ?_ step112634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112635⟩, step112636⟩, step112637⟩, step112638⟩, True.intro⟩, True.intro⟩, step112639⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28022 : Forces 13 101 9 [1,4,0,0,0,0,6,2,0,7,0,3] [] Required := by
  refine splitGap ?_ step60119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60120⟩, step60121⟩, step60122⟩, step60123⟩, True.intro⟩, True.intro⟩, step60124⟩, True.intro⟩, step60125⟩, True.intro⟩
  decide +kernel

theorem step12782 : Forces 13 101 8 [1,4,0,0,0,0,6,2,0,7,0,3] [] Required := by
  refine advance 6 8 ?_ step28022
  decide +kernel

end Pure13L101
