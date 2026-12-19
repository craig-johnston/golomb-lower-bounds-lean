import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step58894 : Forces 13 101 10 [1,4,0,0,7,0,2,6,0,0,0,3] [9] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step58895 : Forces 13 101 10 [1,4,9,0,7,0,2,6,0,0,0,3] [] Required := by
  refine priced 6 [(1,p 0x65954a4a0524e44831458a41842082102)] ?_
  decide +kernel

theorem step58896 : Forces 13 101 10 [1,4,0,9,7,0,2,6,0,0,0,3] [] Required := by
  refine priced 10001 [(278,p 0x65964c4a0624e54931441882c518828c2),(833,p 0x6595ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step58897 : Forces 13 101 10 [1,4,0,0,7,9,2,6,0,0,0,3] [] Required := by
  refine priced 9999 [(357,p 0x65964c4a0624e312618929544718838c2),(1072,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step58898 : Forces 13 101 10 [1,4,0,0,7,0,2,6,9,0,0,3] [] Required := by
  refine priced 9999 [(278,p 0x659314918a40c51ca9462912c518828c2),(139,p 0x659314918a40a51c992628f2c518828c2),(416,p 0x32c98a48c520990628f2c518828c2),(139,p 0x32c98a48a520990628f2c518828c2),(1250,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step111287 : Forces 13 101 11 [1,4,0,0,7,0,2,6,0,9,0,3] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step111288 : Forces 13 101 11 [1,4,10,0,7,0,2,6,0,9,0,3] [] Required := by
  refine priced 10002 [(435,p 0x3262d464b4a0524e4c831478a41852082902),(435,p 0x3262d464a4a0524e4c831478a41852082902),(434,p 0xc98b51525281293911cc5162106)] ?_
  decide +kernel

theorem step111289 : Forces 13 101 11 [1,4,0,10,7,0,2,6,0,9,0,3] [] Required := by
  refine priced 10003 [(233,p 0x3262d464c4a0624e549314418844718838c2),(697,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step111290 : Forces 13 101 11 [1,4,0,0,7,10,2,6,0,9,0,3] [] Required := by
  refine priced 9998 [(333,p 0x3262d464c4a0624e312618929544718838c2),(1334,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step111291 : Forces 13 101 11 [1,4,0,0,7,0,2,6,10,9,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step178605 : Forces 13 101 12 [1,4,0,0,7,0,2,6,0,9,10,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step266575 : Forces 13 101 13 [1,4,11,0,7,0,2,6,0,9,10,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step266576 : Forces 13 101 13 [1,4,11,12,7,0,2,6,0,9,10,3] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step266577 : Forces 13 101 13 [1,4,11,0,7,12,2,6,0,9,10,3] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step266578 : Forces 13 101 13 [1,4,11,0,7,0,2,6,12,9,10,3] [] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step178606 : Forces 13 101 12 [1,4,11,0,7,0,2,6,0,9,10,3] [] Required := by
  refine splitGap ?_ step266575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step266576⟩, True.intro⟩, step266577⟩, True.intro⟩, True.intro⟩, step266578⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178607 : Forces 13 101 12 [1,4,0,11,7,0,2,6,0,9,10,3] [] Required := by
  refine priced 10000 [(185,p 0x64c4a05a4e4c831441882c518828c2),(371,p 0x64a4a0524e4c831441882c518828c2),(555,p 0x64a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step178608 : Forces 13 101 12 [1,4,0,0,7,11,2,6,0,9,10,3] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step178609 : Forces 13 101 12 [1,4,0,0,7,0,2,6,11,9,10,3] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step111292 : Forces 13 101 11 [1,4,0,0,7,0,2,6,0,9,10,3] [] Required := by
  refine splitGap ?_ step178605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178606⟩, step178607⟩, True.intro⟩, step178608⟩, True.intro⟩, True.intro⟩, step178609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58899 : Forces 13 101 10 [1,4,0,0,7,0,2,6,0,9,0,3] [] Required := by
  refine splitGap ?_ step111287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111288⟩, step111289⟩, True.intro⟩, step111290⟩, True.intro⟩, True.intro⟩, step111291⟩, True.intro⟩, step111292⟩, True.intro⟩
  decide +kernel

theorem step111293 : Forces 13 101 11 [1,4,0,0,7,0,2,6,0,0,9,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step178610 : Forces 13 101 12 [1,4,10,0,7,0,2,6,0,0,9,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step178611 : Forces 13 101 12 [1,4,10,11,7,0,2,6,0,0,9,3] [] Required := by
  refine priced 8 [(1,p 0x1964a4a0524e4483143988)] ?_
  decide +kernel

theorem step178612 : Forces 13 101 12 [1,4,10,0,7,11,2,6,0,0,9,3] [] Required := by
  refine priced 3 [(1,p 0x32992940949c2908)] ?_
  decide +kernel

theorem step178613 : Forces 13 101 12 [1,4,10,0,7,0,2,6,11,0,9,3] [] Required := by
  refine priced 23 [(1,p 0xc98a48c520628e4c931478e41852082902),(1,p 0xc98a48c5205a8e4c931478c41852082902)] ?_
  decide +kernel

theorem step356301 : Forces 13 101 14 [1,4,10,0,7,0,2,6,0,11,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step356302 : Forces 13 101 14 [1,4,10,13,7,0,2,6,0,11,9,3] [] Required := by
  refine collision 2 4 9 12 23 ?_
  decide +kernel

theorem step356303 : Forces 13 101 14 [1,4,10,0,7,13,2,6,0,11,9,3] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step356304 : Forces 13 101 14 [1,4,10,0,7,0,2,6,13,11,9,3] [] Required := by
  refine priced 9996 [(76,p 0x54a31499041882084102),(687,p 0x4c931478a41852082902),(153,p 0x4c831478a41852082902)] ?_
  decide +kernel

theorem step266579 : Forces 13 101 13 [1,4,10,0,7,0,2,6,0,11,9,3] [] Required := by
  refine splitGap ?_ step356301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356302⟩, True.intro⟩, step356303⟩, True.intro⟩, True.intro⟩, step356304⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178614 : Forces 13 101 12 [1,4,10,0,7,0,2,6,0,11,9,3] [] Required := by
  refine advance 10 12 ?_ step266579
  decide +kernel

theorem step111294 : Forces 13 101 11 [1,4,10,0,7,0,2,6,0,0,9,3] [] Required := by
  refine splitGap ?_ step178610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178611⟩, True.intro⟩, step178612⟩, True.intro⟩, True.intro⟩, step178613⟩, step178614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111295 : Forces 13 101 11 [1,4,0,10,7,0,2,6,0,0,9,3] [] Required := by
  refine priced 9997 [(357,p 0x1964b4a05a4e4c831441882c518828c2),(357,p 0x1964a4a0524e4c831441882c518828c2),(357,p 0x1964a4a0524e44831439882c518828c2),(358,p 0xa52818c6)] ?_
  decide +kernel

theorem step111296 : Forces 13 101 11 [1,4,0,0,7,10,2,6,0,0,9,3] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step111297 : Forces 13 101 11 [1,4,0,0,7,0,2,6,10,0,9,3] [] Required := by
  refine priced 9997 [(833,p 0x19314918a40c51c992629134518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step178615 : Forces 13 101 12 [1,4,0,0,7,0,2,6,0,10,9,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step356305 : Forces 13 101 14 [1,4,11,0,7,0,2,6,0,10,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step407514 : Forces 13 101 15 [1,4,11,13,7,0,2,6,0,10,9,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step407515 : Forces 13 101 15 [1,4,11,13,7,14,2,6,0,10,9,3] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step407516 : Forces 13 101 15 [1,4,11,13,7,0,2,6,14,10,9,3] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step356306 : Forces 13 101 14 [1,4,11,13,7,0,2,6,0,10,9,3] [] Required := by
  refine splitGap ?_ step407514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407515⟩, True.intro⟩, True.intro⟩, step407516⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356307 : Forces 13 101 14 [1,4,11,0,7,13,2,6,0,10,9,3] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step356308 : Forces 13 101 14 [1,4,11,0,7,0,2,6,13,10,9,3] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step266580 : Forces 13 101 13 [1,4,11,0,7,0,2,6,0,10,9,3] [] Required := by
  refine splitGap ?_ step356305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step356306⟩, True.intro⟩, step356307⟩, True.intro⟩, True.intro⟩, step356308⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178616 : Forces 13 101 12 [1,4,11,0,7,0,2,6,0,10,9,3] [] Required := by
  refine advance 10 12 ?_ step266580
  decide +kernel

theorem step178617 : Forces 13 101 12 [1,4,0,11,7,0,2,6,0,10,9,3] [] Required := by
  refine priced 10000 [(185,p 0x64c4a05a4e4c831441882c518828c2),(371,p 0x64a4a0524e4c831441882c518828c2),(555,p 0x64a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step178618 : Forces 13 101 12 [1,4,0,0,7,11,2,6,0,10,9,3] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step178619 : Forces 13 101 12 [1,4,0,0,7,0,2,6,11,10,9,3] [] Required := by
  refine collision 6 9 9 11 19 ?_
  decide +kernel

theorem step111298 : Forces 13 101 11 [1,4,0,0,7,0,2,6,0,10,9,3] [] Required := by
  refine splitGap ?_ step178615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178616⟩, step178617⟩, True.intro⟩, step178618⟩, True.intro⟩, True.intro⟩, step178619⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58900 : Forces 13 101 10 [1,4,0,0,7,0,2,6,0,0,9,3] [] Required := by
  refine splitGap ?_ step111293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111294⟩, step111295⟩, True.intro⟩, step111296⟩, True.intro⟩, True.intro⟩, step111297⟩, step111298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27194 : Forces 13 101 9 [1,4,0,0,7,0,2,6,0,0,0,3] [] Required := by
  refine splitGap ?_ step58894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58895⟩, step58896⟩, True.intro⟩, step58897⟩, True.intro⟩, True.intro⟩, step58898⟩, step58899⟩, step58900⟩, True.intro⟩
  decide +kernel

theorem step12426 : Forces 13 101 8 [1,4,0,0,7,0,2,6,0,0,0,3] [] Required := by
  refine advance 6 8 ?_ step27194
  decide +kernel

theorem step12427 : Forces 13 101 8 [1,4,0,0,0,7,2,6,0,0,0,3] [] Required := by
  refine priced 9997 [(46,p 0xcb2c98940c49c624c4d344818840c2),(1019,p 0xcb2b94940949c4a4c44d24418820c2),(185,p 0x6595494a04a4e3cd24418820c2),(648,p 0x32ca64a5034b1c318818c2),(509,p 0x5ca5282108)] ?_
  decide +kernel

theorem step12428 : Forces 13 101 8 [1,4,0,0,0,0,2,6,7,0,0,3] [] Required := by
  refine priced 10003 [(194,p 0xcb26292314818a3954d13c518828c2),(583,p 0xcb26292314818a3934cf2c518828c2),(485,p 0xc94a5112c91c318818c2),(388,p 0x62d62c91c318818c2)] ?_
  decide +kernel

theorem step58901 : Forces 13 101 10 [1,4,0,0,0,0,2,6,0,7,0,3] [9] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step58902 : Forces 13 101 10 [1,4,9,0,0,0,2,6,0,7,0,3] [] Required := by
  refine priced 5 [(1,p 0x64c5a8a94940949c89e58841842082102),(1,p 0xb5ac294a)] ?_
  decide +kernel

theorem step111299 : Forces 13 101 11 [1,4,0,9,0,0,2,6,0,7,0,3] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step111300 : Forces 13 101 11 [1,4,10,9,0,0,2,6,0,7,0,3] [] Required := by
  refine priced 5 [(1,p 0x64c5a8a94940949c89e2948)] ?_
  decide +kernel

theorem step111301 : Forces 13 101 11 [1,4,0,9,10,0,2,6,0,7,0,3] [] Required := by
  refine priced 10000 [(556,p 0x3262d464b4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step111302 : Forces 13 101 11 [1,4,0,9,0,10,2,6,0,7,0,3] [] Required := by
  refine priced 9999 [(769,p 0x3262d464a4a0524e25262239482c418820c2),(257,p 0x19316a2a4a50252722394824418820c2),(512,p 0x19316a2a4a5025271e294824418820c2)] ?_
  decide +kernel

theorem step111303 : Forces 13 101 11 [1,4,0,9,0,0,2,6,10,7,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step178620 : Forces 13 101 12 [1,4,0,9,0,0,2,6,0,7,10,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step178621 : Forces 13 101 12 [1,4,11,9,0,0,2,6,0,7,10,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step178622 : Forces 13 101 12 [1,4,0,9,11,0,2,6,0,7,10,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step178623 : Forces 13 101 12 [1,4,0,9,0,11,2,6,0,7,10,3] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step178624 : Forces 13 101 12 [1,4,0,9,0,0,2,6,11,7,10,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step111304 : Forces 13 101 11 [1,4,0,9,0,0,2,6,0,7,10,3] [] Required := by
  refine splitGap ?_ step178620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178621⟩, True.intro⟩, step178622⟩, step178623⟩, True.intro⟩, True.intro⟩, step178624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58903 : Forces 13 101 10 [1,4,0,9,0,0,2,6,0,7,0,3] [] Required := by
  refine splitGap ?_ step111299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111300⟩, True.intro⟩, step111301⟩, step111302⟩, True.intro⟩, True.intro⟩, step111303⟩, True.intro⟩, step111304⟩, True.intro⟩
  decide +kernel

theorem step111305 : Forces 13 101 11 [1,4,0,0,9,0,2,6,0,7,0,3] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step111306 : Forces 13 101 11 [1,4,10,0,9,0,2,6,0,7,0,3] [] Required := by
  refine priced 6 [(1,p 0x3262d454a4a0524e44831458a41842082102)] ?_
  decide +kernel

theorem step111307 : Forces 13 101 11 [1,4,0,10,9,0,2,6,0,7,0,3] [] Required := by
  refine priced 10000 [(556,p 0x3262d464b4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step111308 : Forces 13 101 11 [1,4,0,0,9,10,2,6,0,7,0,3] [] Required := by
  refine priced 10005 [(320,p 0x3262d464c4a0624e312614929344818840c2),(91,p 0x3262d464c4a0624e31261492912c518828c2),(1142,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step111309 : Forces 13 101 11 [1,4,0,0,9,0,2,6,10,7,0,3] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step178625 : Forces 13 101 12 [1,4,0,0,9,0,2,6,0,7,10,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step266581 : Forces 13 101 13 [1,4,11,0,9,0,2,6,0,7,10,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step407517 : Forces 13 101 15 [1,4,11,12,9,0,2,6,0,7,10,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step407518 : Forces 13 101 15 [1,4,11,12,9,14,2,6,0,7,10,3] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step407519 : Forces 13 101 15 [1,4,11,12,9,0,2,6,14,7,10,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step356309 : Forces 13 101 14 [1,4,11,12,9,0,2,6,0,7,10,3] [] Required := by
  refine splitGap ?_ step407517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407518⟩, True.intro⟩, True.intro⟩, step407519⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step266582 : Forces 13 101 13 [1,4,11,12,9,0,2,6,0,7,10,3] [] Required := by
  refine advance 10 12 ?_ step356309
  decide +kernel

theorem step266583 : Forces 13 101 13 [1,4,11,0,9,12,2,6,0,7,10,3] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step266584 : Forces 13 101 13 [1,4,11,0,9,0,2,6,12,7,10,3] [] Required := by
  refine collision 6 9 9 12 20 ?_
  decide +kernel

theorem step178626 : Forces 13 101 12 [1,4,11,0,9,0,2,6,0,7,10,3] [] Required := by
  refine splitGap ?_ step266581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step266582⟩, True.intro⟩, step266583⟩, True.intro⟩, True.intro⟩, step266584⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178627 : Forces 13 101 12 [1,4,0,11,9,0,2,6,0,7,10,3] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step178628 : Forces 13 101 12 [1,4,0,0,9,11,2,6,0,7,10,3] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step178629 : Forces 13 101 12 [1,4,0,0,9,0,2,6,11,7,10,3] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step111310 : Forces 13 101 11 [1,4,0,0,9,0,2,6,0,7,10,3] [] Required := by
  refine splitGap ?_ step178625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178626⟩, step178627⟩, True.intro⟩, step178628⟩, True.intro⟩, True.intro⟩, step178629⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58904 : Forces 13 101 10 [1,4,0,0,9,0,2,6,0,7,0,3] [] Required := by
  refine splitGap ?_ step111305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111306⟩, step111307⟩, True.intro⟩, step111308⟩, True.intro⟩, True.intro⟩, step111309⟩, True.intro⟩, step111310⟩, True.intro⟩
  decide +kernel

theorem step58905 : Forces 13 101 10 [1,4,0,0,0,9,2,6,0,7,0,3] [] Required := by
  refine priced 9999 [(1176,p 0x64c5a8b94940a49c4a4c44f2c418820c2),(589,p 0x64b5a84a522c91c318818c2)] ?_
  decide +kernel

theorem step58906 : Forces 13 101 10 [1,4,0,0,0,0,2,6,9,7,0,3] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step111311 : Forces 13 101 11 [1,4,0,0,0,0,2,6,0,7,9,3] [10] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step111312 : Forces 13 101 11 [1,4,10,0,0,0,2,6,0,7,9,3] [] Required := by
  refine priced 9998 [(588,p 0xc98940c49c9a278a41852082902),(2353,p 0x94a47962108)] ?_
  decide +kernel

theorem step178630 : Forces 13 101 12 [1,4,0,10,0,0,2,6,0,7,9,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step178631 : Forces 13 101 12 [1,4,11,10,0,0,2,6,0,7,9,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step356310 : Forces 13 101 14 [1,4,0,10,11,0,2,6,0,7,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step407520 : Forces 13 101 15 [1,4,13,10,11,0,2,6,0,7,9,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step407521 : Forces 13 101 15 [1,4,13,10,11,14,2,6,0,7,9,3] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step407522 : Forces 13 101 15 [1,4,13,10,11,0,2,6,14,7,9,3] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step356311 : Forces 13 101 14 [1,4,13,10,11,0,2,6,0,7,9,3] [] Required := by
  refine splitGap ?_ step407520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407521⟩, True.intro⟩, True.intro⟩, step407522⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356312 : Forces 13 101 14 [1,4,0,10,11,13,2,6,0,7,9,3] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step356313 : Forces 13 101 14 [1,4,0,10,11,0,2,6,13,7,9,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step266585 : Forces 13 101 13 [1,4,0,10,11,0,2,6,0,7,9,3] [] Required := by
  refine splitGap ?_ step356310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356311⟩, True.intro⟩, True.intro⟩, step356312⟩, True.intro⟩, True.intro⟩, step356313⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178632 : Forces 13 101 12 [1,4,0,10,11,0,2,6,0,7,9,3] [] Required := by
  refine advance 10 12 ?_ step266585
  decide +kernel

theorem step178633 : Forces 13 101 12 [1,4,0,10,0,11,2,6,0,7,9,3] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step178634 : Forces 13 101 12 [1,4,0,10,0,0,2,6,11,7,9,3] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step111313 : Forces 13 101 11 [1,4,0,10,0,0,2,6,0,7,9,3] [] Required := by
  refine splitGap ?_ step178630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178631⟩, True.intro⟩, step178632⟩, step178633⟩, True.intro⟩, True.intro⟩, step178634⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178635 : Forces 13 101 12 [1,4,0,0,10,0,2,6,0,7,9,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step178636 : Forces 13 101 12 [1,4,11,0,10,0,2,6,0,7,9,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step356314 : Forces 13 101 14 [1,4,0,11,10,0,2,6,0,7,9,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step407523 : Forces 13 101 15 [1,4,13,11,10,0,2,6,0,7,9,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step407524 : Forces 13 101 15 [1,4,13,11,10,14,2,6,0,7,9,3] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step407525 : Forces 13 101 15 [1,4,13,11,10,0,2,6,14,7,9,3] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step356315 : Forces 13 101 14 [1,4,13,11,10,0,2,6,0,7,9,3] [] Required := by
  refine splitGap ?_ step407523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407524⟩, True.intro⟩, True.intro⟩, step407525⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step356316 : Forces 13 101 14 [1,4,0,11,10,13,2,6,0,7,9,3] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step356317 : Forces 13 101 14 [1,4,0,11,10,0,2,6,13,7,9,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step266586 : Forces 13 101 13 [1,4,0,11,10,0,2,6,0,7,9,3] [] Required := by
  refine splitGap ?_ step356314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step356315⟩, True.intro⟩, True.intro⟩, step356316⟩, True.intro⟩, True.intro⟩, step356317⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178637 : Forces 13 101 12 [1,4,0,11,10,0,2,6,0,7,9,3] [] Required := by
  refine advance 10 12 ?_ step266586
  decide +kernel

theorem step178638 : Forces 13 101 12 [1,4,0,0,10,11,2,6,0,7,9,3] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step178639 : Forces 13 101 12 [1,4,0,0,10,0,2,6,11,7,9,3] [] Required := by
  refine collision 6 9 9 12 19 ?_
  decide +kernel

theorem step111314 : Forces 13 101 11 [1,4,0,0,10,0,2,6,0,7,9,3] [] Required := by
  refine splitGap ?_ step178635 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178636⟩, step178637⟩, True.intro⟩, step178638⟩, True.intro⟩, True.intro⟩, step178639⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111315 : Forces 13 101 11 [1,4,0,0,0,10,2,6,0,7,9,3] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step111316 : Forces 13 101 11 [1,4,0,0,0,0,2,6,10,7,9,3] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step58907 : Forces 13 101 10 [1,4,0,0,0,0,2,6,0,7,9,3] [] Required := by
  refine splitGap ?_ step111311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111312⟩, step111313⟩, step111314⟩, step111315⟩, True.intro⟩, True.intro⟩, step111316⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27195 : Forces 13 101 9 [1,4,0,0,0,0,2,6,0,7,0,3] [] Required := by
  refine splitGap ?_ step58901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58902⟩, step58903⟩, step58904⟩, step58905⟩, True.intro⟩, True.intro⟩, step58906⟩, True.intro⟩, step58907⟩, True.intro⟩
  decide +kernel

theorem step12429 : Forces 13 101 8 [1,4,0,0,0,0,2,6,0,7,0,3] [] Required := by
  refine advance 6 8 ?_ step27195
  decide +kernel

end Pure13L101
