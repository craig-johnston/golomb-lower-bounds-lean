import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step35503 : Forces 13 101 9 [1,4,0,0,3,0,6,7,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step35504 : Forces 13 101 9 [1,4,8,0,3,0,6,7,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step35505 : Forces 13 101 9 [1,4,0,8,3,0,6,7,0,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x65964b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step35506 : Forces 13 101 9 [1,4,0,0,3,8,6,7,0,0,0,2] [] Required := by
  refine priced 9996 [(166,p 0x65964c4a0624e312618929544818840c2),(41,p 0x65964c4a0624e292614929344818840c2),(166,p 0x65964c4a0624e29261492933c618830c2),(83,p 0x19653252812938d1c318818c2),(1204,p 0xcb2992940b1c318818c2),(83,p 0xcaa992940b1c318818c2)] ?_
  decide +kernel

theorem step35507 : Forces 13 101 9 [1,4,0,0,3,0,6,7,8,0,0,2] [] Required := by
  refine priced 9997 [(476,p 0x659314918a40b51c992628f34518828c2),(476,p 0x659314918a40a51c992628f2c518828c2),(953,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step75453 : Forces 13 101 10 [1,4,0,0,3,0,6,7,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step75454 : Forces 13 101 10 [1,4,9,0,3,0,6,7,0,8,0,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step75455 : Forces 13 101 10 [1,4,0,9,3,0,6,7,0,8,0,2] [] Required := by
  refine priced 10000 [(270,p 0x3262d464c4a0524e448314418834518828c2),(541,p 0x3262d464c4a0524e44831441882c518828c2),(270,p 0x3262d464a4a04a4e44831441882c518828c2)] ?_
  decide +kernel

theorem step75456 : Forces 13 101 10 [1,4,0,0,3,9,6,7,0,8,0,2] [] Required := by
  refine priced 10000 [(184,p 0x3262d464c4a0624e292614929344818840c2),(234,p 0x3262d464c4a0624e29261492912c518828c2),(217,p 0x64c5a8a92940f24318818c2),(1238,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step75457 : Forces 13 101 10 [1,4,0,0,3,0,6,7,9,8,0,2] [] Required := by
  refine priced 10002 [(75,p 0x19316a18b48c5a0990628f34518828c2),(373,p 0x19316a18b48c5a0990628f2c518828c2),(74,p 0x19316a18b48c5a0890628f2c518828c2),(299,p 0x19316a18b48c5a0890628d2c518828c2),(75,p 0xc98b50c5a4890628d2c518818c2),(149,p 0x64c5a878e628d1c318818c2),(373,p 0x64c5a878e628b1c318818c2),(149,p 0x64c5a878c628b1c318818c2),(75,p 0x3262d4)] ?_
  decide +kernel

theorem step135365 : Forces 13 101 11 [1,4,0,0,3,0,6,7,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step304614 : Forces 13 101 13 [1,4,10,0,3,0,6,7,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step304615 : Forces 13 101 13 [1,4,10,12,3,0,6,7,0,8,9,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step304616 : Forces 13 101 13 [1,4,10,0,3,12,6,7,0,8,9,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step304617 : Forces 13 101 13 [1,4,10,0,3,0,6,7,12,8,9,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step211990 : Forces 13 101 12 [1,4,10,0,3,0,6,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step304614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step304615⟩, True.intro⟩, step304616⟩, True.intro⟩, True.intro⟩, step304617⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135366 : Forces 13 101 11 [1,4,10,0,3,0,6,7,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step211990
  decide +kernel

theorem step135367 : Forces 13 101 11 [1,4,0,10,3,0,6,7,0,8,9,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step135368 : Forces 13 101 11 [1,4,0,0,3,10,6,7,0,8,9,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step135369 : Forces 13 101 11 [1,4,0,0,3,0,6,7,10,8,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step75458 : Forces 13 101 10 [1,4,0,0,3,0,6,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step135365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135366⟩, step135367⟩, True.intro⟩, step135368⟩, True.intro⟩, True.intro⟩, step135369⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35508 : Forces 13 101 9 [1,4,0,0,3,0,6,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step75453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75454⟩, step75455⟩, True.intro⟩, step75456⟩, True.intro⟩, True.intro⟩, step75457⟩, True.intro⟩, step75458⟩, True.intro⟩
  decide +kernel

theorem step75459 : Forces 13 101 10 [1,4,0,0,3,0,6,7,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step75460 : Forces 13 101 10 [1,4,9,0,3,0,6,7,0,0,8,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step211991 : Forces 13 101 12 [1,4,0,9,3,0,6,7,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step211992 : Forces 13 101 12 [1,4,11,9,3,0,6,7,0,0,8,2] [] Required := by
  refine priced 8 [(1,p 0x195c94a04a4e4473143188),(1,p 0x32992940949c398c)] ?_
  decide +kernel

theorem step211993 : Forces 13 101 12 [1,4,0,9,3,11,6,7,0,0,8,2] [] Required := by
  refine priced 10 [(1,p 0x32c98940949c4a4c34518828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step211994 : Forces 13 101 12 [1,4,0,9,3,0,6,7,11,0,8,2] [] Required := by
  refine priced 84 [(3,p 0xc98a48c520528e4c9314418834518828c2),(4,p 0xc98a48c520528e44831439882c518828c2),(2,p 0x64c524529044831439882c518828c2)] ?_
  decide +kernel

theorem step418607 : Forces 13 101 15 [1,4,0,9,3,0,6,7,0,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step418608 : Forces 13 101 15 [1,4,14,9,3,0,6,7,0,11,8,2] [] Required := by
  refine collision 0 3 9 11 19 ?_
  decide +kernel

theorem step438629 : Forces 13 101 16 [1,4,0,9,3,14,6,7,0,11,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step438630 : Forces 13 101 16 [1,4,15,9,3,14,6,7,0,11,8,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step438631 : Forces 13 101 16 [1,4,0,9,3,14,6,7,15,11,8,2] [] Required := by
  refine collision 3 6 8 10 26 ?_
  decide +kernel

theorem step418609 : Forces 13 101 15 [1,4,0,9,3,14,6,7,0,11,8,2] [] Required := by
  refine splitGap ?_ step438629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438630⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438631⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418610 : Forces 13 101 15 [1,4,0,9,3,0,6,7,14,11,8,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step377741 : Forces 13 101 14 [1,4,0,9,3,0,6,7,0,11,8,2] [] Required := by
  refine splitGap ?_ step418607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418608⟩, True.intro⟩, True.intro⟩, step418609⟩, True.intro⟩, True.intro⟩, step418610⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304618 : Forces 13 101 13 [1,4,0,9,3,0,6,7,0,11,8,2] [] Required := by
  refine advance 6 8 ?_ step377741
  decide +kernel

theorem step211995 : Forces 13 101 12 [1,4,0,9,3,0,6,7,0,11,8,2] [] Required := by
  refine advance 3 5 ?_ step304618
  decide +kernel

theorem step135370 : Forces 13 101 11 [1,4,0,9,3,0,6,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step211991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211992⟩, True.intro⟩, True.intro⟩, step211993⟩, True.intro⟩, True.intro⟩, step211994⟩, step211995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75461 : Forces 13 101 10 [1,4,0,9,3,0,6,7,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step135370
  decide +kernel

theorem step75462 : Forces 13 101 10 [1,4,0,0,3,9,6,7,0,0,8,2] [] Required := by
  refine priced 10006 [(323,p 0x1964c4a0624e292614929344718838c2),(645,p 0x655252812938d1c318818c2),(967,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step211996 : Forces 13 101 12 [1,4,0,0,3,0,6,7,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step211997 : Forces 13 101 12 [1,4,11,0,3,0,6,7,9,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step211998 : Forces 13 101 12 [1,4,0,11,3,0,6,7,9,0,8,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step211999 : Forces 13 101 12 [1,4,0,0,3,11,6,7,9,0,8,2] [] Required := by
  refine priced 10000 [(625,p 0x326292314814a39134518828c2),(833,p 0xc94a48b1c318818c2),(417,p 0x14a50b1c318818c2)] ?_
  decide +kernel

theorem step212000 : Forces 13 101 12 [1,4,0,0,3,0,6,7,9,11,8,2] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step135371 : Forces 13 101 11 [1,4,0,0,3,0,6,7,9,0,8,2] [] Required := by
  refine splitGap ?_ step211996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step211997⟩, step211998⟩, True.intro⟩, step211999⟩, True.intro⟩, True.intro⟩, True.intro⟩, step212000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75463 : Forces 13 101 10 [1,4,0,0,3,0,6,7,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step135371
  decide +kernel

theorem step212001 : Forces 13 101 12 [1,4,0,0,3,0,6,7,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step304619 : Forces 13 101 13 [1,4,11,0,3,0,6,7,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step304620 : Forces 13 101 13 [1,4,11,12,3,0,6,7,0,9,8,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step304621 : Forces 13 101 13 [1,4,11,0,3,12,6,7,0,9,8,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step304622 : Forces 13 101 13 [1,4,11,0,3,0,6,7,12,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step212002 : Forces 13 101 12 [1,4,11,0,3,0,6,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step304619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step304620⟩, True.intro⟩, step304621⟩, True.intro⟩, True.intro⟩, step304622⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304623 : Forces 13 101 13 [1,4,0,11,3,0,6,7,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step304624 : Forces 13 101 13 [1,4,12,11,3,0,6,7,0,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step446716 : Forces 13 101 17 [1,4,0,11,3,12,6,7,0,9,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step446717 : Forces 13 101 17 [1,4,16,11,3,12,6,7,0,9,8,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step446718 : Forces 13 101 17 [1,4,0,11,3,12,6,7,16,9,8,2] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step438632 : Forces 13 101 16 [1,4,0,11,3,12,6,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step446716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446718⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step418611 : Forces 13 101 15 [1,4,0,11,3,12,6,7,0,9,8,2] [] Required := by
  refine advance 4 6 ?_ step438632
  decide +kernel

theorem step377742 : Forces 13 101 14 [1,4,0,11,3,12,6,7,0,9,8,2] [] Required := by
  refine advance 3 5 ?_ step418611
  decide +kernel

theorem step304625 : Forces 13 101 13 [1,4,0,11,3,12,6,7,0,9,8,2] [] Required := by
  refine advance 6 8 ?_ step377742
  decide +kernel

theorem step304626 : Forces 13 101 13 [1,4,0,11,3,0,6,7,12,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step212003 : Forces 13 101 12 [1,4,0,11,3,0,6,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step304623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304624⟩, True.intro⟩, True.intro⟩, step304625⟩, True.intro⟩, True.intro⟩, step304626⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212004 : Forces 13 101 12 [1,4,0,0,3,11,6,7,0,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step212005 : Forces 13 101 12 [1,4,0,0,3,0,6,7,11,9,8,2] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step135372 : Forces 13 101 11 [1,4,0,0,3,0,6,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step212001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212002⟩, step212003⟩, True.intro⟩, step212004⟩, True.intro⟩, True.intro⟩, step212005⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75464 : Forces 13 101 10 [1,4,0,0,3,0,6,7,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step135372
  decide +kernel

theorem step35509 : Forces 13 101 9 [1,4,0,0,3,0,6,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step75459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75460⟩, step75461⟩, True.intro⟩, step75462⟩, True.intro⟩, True.intro⟩, step75463⟩, step75464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15852 : Forces 13 101 8 [1,4,0,0,3,0,6,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step35503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35504⟩, step35505⟩, True.intro⟩, step35506⟩, True.intro⟩, True.intro⟩, step35507⟩, step35508⟩, step35509⟩, True.intro⟩
  decide +kernel

theorem step35510 : Forces 13 101 9 [1,4,0,0,3,0,6,0,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step75465 : Forces 13 101 10 [1,4,8,0,3,0,6,0,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step75466 : Forces 13 101 10 [1,4,8,9,3,0,6,0,7,0,0,2] [] Required := by
  refine collision 1 3 3 5 12 ?_
  decide +kernel

theorem step75467 : Forces 13 101 10 [1,4,8,0,3,9,6,0,7,0,0,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step135373 : Forces 13 101 11 [1,4,8,0,3,0,6,9,7,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c52462904c831478a41852082902),(1,p 0xcb2629244731468841842082102),(1,p 0x3262943c63142908)] ?_
  decide +kernel

theorem step135374 : Forces 13 101 11 [1,4,8,10,3,0,6,9,7,0,0,2] [] Required := by
  refine collision 1 4 6 9 22 ?_
  decide +kernel

theorem step135375 : Forces 13 101 11 [1,4,8,0,3,10,6,9,7,0,0,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step135376 : Forces 13 101 11 [1,4,8,0,3,0,6,9,7,10,0,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98b50c5a462d04c931468a41852082902),(556,p 0x62d6)] ?_
  decide +kernel

theorem step135377 : Forces 13 101 11 [1,4,8,0,3,0,6,9,7,0,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step75468 : Forces 13 101 10 [1,4,8,0,3,0,6,9,7,0,0,2] [] Required := by
  refine splitGap ?_ step135373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135374⟩, True.intro⟩, step135375⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135376⟩, step135377⟩, True.intro⟩
  decide +kernel

theorem step135378 : Forces 13 101 11 [1,4,8,0,3,0,6,0,7,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step135379 : Forces 13 101 11 [1,4,8,10,3,0,6,0,7,9,0,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step135380 : Forces 13 101 11 [1,4,8,0,3,10,6,0,7,9,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step135381 : Forces 13 101 11 [1,4,8,0,3,0,6,10,7,9,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step135382 : Forces 13 101 11 [1,4,8,0,3,0,6,0,7,9,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step75469 : Forces 13 101 10 [1,4,8,0,3,0,6,0,7,9,0,2] [] Required := by
  refine splitGap ?_ step135378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135379⟩, True.intro⟩, step135380⟩, True.intro⟩, step135381⟩, True.intro⟩, True.intro⟩, step135382⟩, True.intro⟩
  decide +kernel

theorem step135383 : Forces 13 101 11 [1,4,8,0,3,0,6,0,7,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step135384 : Forces 13 101 11 [1,4,8,10,3,0,6,0,7,0,9,2] [] Required := by
  refine collision 0 3 3 5 13 ?_
  decide +kernel

theorem step135385 : Forces 13 101 11 [1,4,8,0,3,10,6,0,7,0,9,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step418612 : Forces 13 101 15 [1,4,8,0,3,0,6,10,7,0,9,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step418613 : Forces 13 101 15 [1,4,8,14,3,0,6,10,7,0,9,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step418614 : Forces 13 101 15 [1,4,8,0,3,14,6,10,7,0,9,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step418615 : Forces 13 101 15 [1,4,8,0,3,0,6,10,7,14,9,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step377743 : Forces 13 101 14 [1,4,8,0,3,0,6,10,7,0,9,2] [] Required := by
  refine splitGap ?_ step418612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418613⟩, True.intro⟩, step418614⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304627 : Forces 13 101 13 [1,4,8,0,3,0,6,10,7,0,9,2] [] Required := by
  refine advance 0 3 ?_ step377743
  decide +kernel

theorem step212006 : Forces 13 101 12 [1,4,8,0,3,0,6,10,7,0,9,2] [] Required := by
  refine advance 1 3 ?_ step304627
  decide +kernel

theorem step135386 : Forces 13 101 11 [1,4,8,0,3,0,6,10,7,0,9,2] [] Required := by
  refine advance 10 12 ?_ step212006
  decide +kernel

theorem step418616 : Forces 13 101 15 [1,4,8,0,3,0,6,0,7,10,9,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step418617 : Forces 13 101 15 [1,4,8,14,3,0,6,0,7,10,9,2] [] Required := by
  refine collision 1 4 8 11 26 ?_
  decide +kernel

theorem step418618 : Forces 13 101 15 [1,4,8,0,3,14,6,0,7,10,9,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step418619 : Forces 13 101 15 [1,4,8,0,3,0,6,14,7,10,9,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step377744 : Forces 13 101 14 [1,4,8,0,3,0,6,0,7,10,9,2] [] Required := by
  refine splitGap ?_ step418616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step418617⟩, True.intro⟩, step418618⟩, True.intro⟩, step418619⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304628 : Forces 13 101 13 [1,4,8,0,3,0,6,0,7,10,9,2] [] Required := by
  refine advance 0 3 ?_ step377744
  decide +kernel

theorem step212007 : Forces 13 101 12 [1,4,8,0,3,0,6,0,7,10,9,2] [] Required := by
  refine advance 1 3 ?_ step304628
  decide +kernel

theorem step135387 : Forces 13 101 11 [1,4,8,0,3,0,6,0,7,10,9,2] [] Required := by
  refine advance 10 12 ?_ step212007
  decide +kernel

theorem step75470 : Forces 13 101 10 [1,4,8,0,3,0,6,0,7,0,9,2] [] Required := by
  refine splitGap ?_ step135383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135384⟩, True.intro⟩, step135385⟩, True.intro⟩, step135386⟩, True.intro⟩, step135387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35511 : Forces 13 101 9 [1,4,8,0,3,0,6,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step75465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75466⟩, True.intro⟩, step75467⟩, True.intro⟩, step75468⟩, True.intro⟩, step75469⟩, step75470⟩, True.intro⟩
  decide +kernel

theorem step75471 : Forces 13 101 10 [1,4,0,8,3,0,6,0,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831439882c518828c2),(1,p 0x6593149264a0e447314318824418820c2),(1,p 0xc98a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step75472 : Forces 13 101 10 [1,4,9,8,3,0,6,0,7,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step75473 : Forces 13 101 10 [1,4,0,8,3,9,6,0,7,0,0,2] [] Required := by
  refine priced 33 [(1,p 0x32c98a499310714830a4144a083c718838c2),(3,p 0xcb262924c941c420c24418820c2),(1,p 0x325294)] ?_
  decide +kernel

theorem step75474 : Forces 13 101 10 [1,4,0,8,3,0,6,9,7,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x1964c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step75475 : Forces 13 101 10 [1,4,0,8,3,0,6,0,7,9,0,2] [] Required := by
  refine priced 9999 [(270,p 0x3262d4316932520e4c9314418834518828c2),(811,p 0x3262d431692a520e44831439882c518828c2),(270,p 0xc5ac318c)] ?_
  decide +kernel

theorem step75476 : Forces 13 101 10 [1,4,0,8,3,0,6,0,7,0,9,2] [] Required := by
  refine collision 3 5 10 12 11 ?_
  decide +kernel

theorem step35512 : Forces 13 101 9 [1,4,0,8,3,0,6,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step75471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75472⟩, True.intro⟩, True.intro⟩, step75473⟩, True.intro⟩, step75474⟩, True.intro⟩, step75475⟩, step75476⟩, True.intro⟩
  decide +kernel

theorem step75477 : Forces 13 101 10 [1,4,0,0,3,8,6,0,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step75478 : Forces 13 101 10 [1,4,9,0,3,8,6,0,7,0,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step75479 : Forces 13 101 10 [1,4,0,9,3,8,6,0,7,0,0,2] [] Required := by
  refine priced 33 [(1,p 0x32c98a499310714830a4144a083c718838c2),(3,p 0xcb262924c941c420c24418820c2),(1,p 0x325294)] ?_
  decide +kernel

theorem step75480 : Forces 13 101 10 [1,4,0,0,3,8,6,9,7,0,0,2] [] Required := by
  refine priced 10000 [(833,p 0x659314918a40f2c518828c2),(834,p 0xc98a50b1c318818c2)] ?_
  decide +kernel

theorem step135388 : Forces 13 101 11 [1,4,0,0,3,8,6,0,7,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step135389 : Forces 13 101 11 [1,4,10,0,3,8,6,0,7,9,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step135390 : Forces 13 101 11 [1,4,0,10,3,8,6,0,7,9,0,2] [] Required := by
  refine priced 13 [(1,p 0x19316a18b499290712830941442083c618830c2)] ?_
  decide +kernel

theorem step135391 : Forces 13 101 11 [1,4,0,0,3,8,6,10,7,9,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step135392 : Forces 13 101 11 [1,4,0,0,3,8,6,0,7,9,10,2] [] Required := by
  refine priced 3 [(1,p 0x990838d1c318818c2)] ?_
  decide +kernel

theorem step75481 : Forces 13 101 10 [1,4,0,0,3,8,6,0,7,9,0,2] [] Required := by
  refine splitGap ?_ step135388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135389⟩, step135390⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135391⟩, True.intro⟩, True.intro⟩, step135392⟩, True.intro⟩
  decide +kernel

theorem step75482 : Forces 13 101 10 [1,4,0,0,3,8,6,0,7,0,9,2] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step35513 : Forces 13 101 9 [1,4,0,0,3,8,6,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step75477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75478⟩, step75479⟩, True.intro⟩, True.intro⟩, True.intro⟩, step75480⟩, True.intro⟩, step75481⟩, step75482⟩, True.intro⟩
  decide +kernel

theorem step35514 : Forces 13 101 9 [1,4,0,0,3,0,6,8,7,0,0,2] [] Required := by
  refine priced 9997 [(476,p 0x659314918a40b51c992628f34518828c2),(476,p 0x659314918a40a51c992628f2c518828c2),(953,p 0xb5ac18c6)] ?_
  decide +kernel

theorem step75483 : Forces 13 101 10 [1,4,0,0,3,0,6,0,7,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step135393 : Forces 13 101 11 [1,4,9,0,3,0,6,0,7,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step135394 : Forces 13 101 11 [1,4,9,10,3,0,6,0,7,8,0,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step135395 : Forces 13 101 11 [1,4,9,0,3,10,6,0,7,8,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step135396 : Forces 13 101 11 [1,4,9,0,3,0,6,10,7,8,0,2] [] Required := by
  refine priced 10000 [(1111,p 0xc98b50c5a462d04c931468a41852082902),(556,p 0x62d6)] ?_
  decide +kernel

theorem step212008 : Forces 13 101 12 [1,4,9,0,3,0,6,0,7,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step212009 : Forces 13 101 12 [1,4,9,11,3,0,6,0,7,8,10,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step212010 : Forces 13 101 12 [1,4,9,0,3,11,6,0,7,8,10,2] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step212011 : Forces 13 101 12 [1,4,9,0,3,0,6,11,7,8,10,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step135397 : Forces 13 101 11 [1,4,9,0,3,0,6,0,7,8,10,2] [] Required := by
  refine splitGap ?_ step212008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step212009⟩, True.intro⟩, step212010⟩, True.intro⟩, step212011⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75484 : Forces 13 101 10 [1,4,9,0,3,0,6,0,7,8,0,2] [] Required := by
  refine splitGap ?_ step135393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135394⟩, True.intro⟩, step135395⟩, True.intro⟩, step135396⟩, True.intro⟩, True.intro⟩, step135397⟩, True.intro⟩
  decide +kernel

theorem step135398 : Forces 13 101 11 [1,4,0,9,3,0,6,0,7,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831439882c518828c2),(1,p 0x3262d43169264a0e447314318824418820c2),(1,p 0xc98b51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step135399 : Forces 13 101 11 [1,4,10,9,3,0,6,0,7,8,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step135400 : Forces 13 101 11 [1,4,0,9,3,10,6,0,7,8,0,2] [] Required := by
  refine priced 9998 [(238,p 0x19316a18b499310714830a4144a083c718838c2),(714,p 0xc98b50c5a4a948388418420a2c518828c2),(1667,p 0x62d6)] ?_
  decide +kernel

theorem step135401 : Forces 13 101 11 [1,4,0,9,3,0,6,10,7,8,0,2] [] Required := by
  refine priced 10000 [(833,p 0xc98b50c5a462d04c831439882c518828c2),(834,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step135402 : Forces 13 101 11 [1,4,0,9,3,0,6,0,7,8,10,2] [] Required := by
  refine collision 3 5 10 12 12 ?_
  decide +kernel

theorem step75485 : Forces 13 101 10 [1,4,0,9,3,0,6,0,7,8,0,2] [] Required := by
  refine splitGap ?_ step135398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135399⟩, True.intro⟩, True.intro⟩, step135400⟩, True.intro⟩, step135401⟩, True.intro⟩, True.intro⟩, step135402⟩, True.intro⟩
  decide +kernel

theorem step75486 : Forces 13 101 10 [1,4,0,0,3,9,6,0,7,8,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step75487 : Forces 13 101 10 [1,4,0,0,3,0,6,9,7,8,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step135403 : Forces 13 101 11 [1,4,0,0,3,0,6,0,7,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step135404 : Forces 13 101 11 [1,4,10,0,3,0,6,0,7,8,9,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step304629 : Forces 13 101 13 [1,4,0,10,3,0,6,0,7,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step304630 : Forces 13 101 13 [1,4,12,10,3,0,6,0,7,8,9,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step304631 : Forces 13 101 13 [1,4,0,10,3,12,6,0,7,8,9,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step304632 : Forces 13 101 13 [1,4,0,10,3,0,6,12,7,8,9,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step212012 : Forces 13 101 12 [1,4,0,10,3,0,6,0,7,8,9,2] [] Required := by
  refine splitGap ?_ step304629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304630⟩, True.intro⟩, True.intro⟩, step304631⟩, True.intro⟩, step304632⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135405 : Forces 13 101 11 [1,4,0,10,3,0,6,0,7,8,9,2] [] Required := by
  refine advance 10 12 ?_ step212012
  decide +kernel

theorem step135406 : Forces 13 101 11 [1,4,0,0,3,10,6,0,7,8,9,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step135407 : Forces 13 101 11 [1,4,0,0,3,0,6,10,7,8,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step75488 : Forces 13 101 10 [1,4,0,0,3,0,6,0,7,8,9,2] [] Required := by
  refine splitGap ?_ step135403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135404⟩, step135405⟩, True.intro⟩, step135406⟩, True.intro⟩, step135407⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35515 : Forces 13 101 9 [1,4,0,0,3,0,6,0,7,8,0,2] [] Required := by
  refine splitGap ?_ step75483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75484⟩, step75485⟩, True.intro⟩, step75486⟩, True.intro⟩, step75487⟩, True.intro⟩, True.intro⟩, step75488⟩, True.intro⟩
  decide +kernel

theorem step75489 : Forces 13 101 10 [1,4,0,0,3,0,6,0,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step212013 : Forces 13 101 12 [1,4,9,0,3,0,6,0,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step212014 : Forces 13 101 12 [1,4,9,11,3,0,6,0,7,0,8,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step212015 : Forces 13 101 12 [1,4,9,0,3,11,6,0,7,0,8,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step304633 : Forces 13 101 13 [1,4,9,0,3,0,6,11,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step304634 : Forces 13 101 13 [1,4,9,12,3,0,6,11,7,0,8,2] [] Required := by
  refine collision 2 5 6 9 24 ?_
  decide +kernel

theorem step304635 : Forces 13 101 13 [1,4,9,0,3,12,6,11,7,0,8,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step438633 : Forces 13 101 16 [1,4,9,0,3,0,6,11,7,12,8,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step438634 : Forces 13 101 16 [1,4,9,15,3,0,6,11,7,12,8,2] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step438635 : Forces 13 101 16 [1,4,9,0,3,15,6,11,7,12,8,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step418620 : Forces 13 101 15 [1,4,9,0,3,0,6,11,7,12,8,2] [] Required := by
  refine splitGap ?_ step438633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438634⟩, True.intro⟩, step438635⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377745 : Forces 13 101 14 [1,4,9,0,3,0,6,11,7,12,8,2] [] Required := by
  refine advance 0 3 ?_ step418620
  decide +kernel

theorem step304636 : Forces 13 101 13 [1,4,9,0,3,0,6,11,7,12,8,2] [] Required := by
  refine advance 1 3 ?_ step377745
  decide +kernel

theorem step212016 : Forces 13 101 12 [1,4,9,0,3,0,6,11,7,0,8,2] [] Required := by
  refine splitGap ?_ step304633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step304634⟩, True.intro⟩, step304635⟩, True.intro⟩, True.intro⟩, True.intro⟩, step304636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step304637 : Forces 13 101 13 [1,4,9,0,3,0,6,0,7,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step304638 : Forces 13 101 13 [1,4,9,12,3,0,6,0,7,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step304639 : Forces 13 101 13 [1,4,9,0,3,12,6,0,7,11,8,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step304640 : Forces 13 101 13 [1,4,9,0,3,0,6,12,7,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step212017 : Forces 13 101 12 [1,4,9,0,3,0,6,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step304637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step304638⟩, True.intro⟩, step304639⟩, True.intro⟩, step304640⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135408 : Forces 13 101 11 [1,4,9,0,3,0,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step212013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step212014⟩, True.intro⟩, step212015⟩, True.intro⟩, step212016⟩, True.intro⟩, step212017⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75490 : Forces 13 101 10 [1,4,9,0,3,0,6,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step135408
  decide +kernel

theorem step212018 : Forces 13 101 12 [1,4,0,9,3,0,6,0,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step212019 : Forces 13 101 12 [1,4,11,9,3,0,6,0,7,0,8,2] [] Required := by
  refine priced 10003 [(1429,p 0x1931492a4a0e4473143188),(1428,p 0x8420318c)] ?_
  decide +kernel

theorem step377746 : Forces 13 101 14 [1,4,0,9,3,11,6,0,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step377747 : Forces 13 101 14 [1,4,13,9,3,11,6,0,7,0,8,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step377748 : Forces 13 101 14 [1,4,0,9,3,11,6,13,7,0,8,2] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step377749 : Forces 13 101 14 [1,4,0,9,3,11,6,0,7,13,8,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step304641 : Forces 13 101 13 [1,4,0,9,3,11,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step377746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377747⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377748⟩, True.intro⟩, step377749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212020 : Forces 13 101 12 [1,4,0,9,3,11,6,0,7,0,8,2] [] Required := by
  refine advance 3 5 ?_ step304641
  decide +kernel

theorem step212021 : Forces 13 101 12 [1,4,0,9,3,0,6,11,7,0,8,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step377750 : Forces 13 101 14 [1,4,0,9,3,0,6,0,7,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step377751 : Forces 13 101 14 [1,4,13,9,3,0,6,0,7,11,8,2] [] Required := by
  refine collision 1 4 8 11 26 ?_
  decide +kernel

theorem step377752 : Forces 13 101 14 [1,4,0,9,3,13,6,0,7,11,8,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step377753 : Forces 13 101 14 [1,4,0,9,3,0,6,13,7,11,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step304642 : Forces 13 101 13 [1,4,0,9,3,0,6,0,7,11,8,2] [] Required := by
  refine splitGap ?_ step377750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377751⟩, True.intro⟩, True.intro⟩, step377752⟩, True.intro⟩, step377753⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212022 : Forces 13 101 12 [1,4,0,9,3,0,6,0,7,11,8,2] [] Required := by
  refine advance 3 5 ?_ step304642
  decide +kernel

theorem step135409 : Forces 13 101 11 [1,4,0,9,3,0,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step212018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212019⟩, True.intro⟩, True.intro⟩, step212020⟩, True.intro⟩, step212021⟩, True.intro⟩, step212022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75491 : Forces 13 101 10 [1,4,0,9,3,0,6,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step135409
  decide +kernel

theorem step212023 : Forces 13 101 12 [1,4,0,0,3,9,6,0,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step212024 : Forces 13 101 12 [1,4,11,0,3,9,6,0,7,0,8,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step377754 : Forces 13 101 14 [1,4,0,11,3,9,6,0,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step377755 : Forces 13 101 14 [1,4,13,11,3,9,6,0,7,0,8,2] [] Required := by
  refine collision 0 3 4 7 18 ?_
  decide +kernel

theorem step377756 : Forces 13 101 14 [1,4,0,11,3,9,6,13,7,0,8,2] [] Required := by
  refine priced 10000 [(278,p 0xc98a48c520628e2c518828c2),(833,p 0xc98a48a520528e2c518828c2)] ?_
  decide +kernel

theorem step377757 : Forces 13 101 14 [1,4,0,11,3,9,6,0,7,13,8,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step304643 : Forces 13 101 13 [1,4,0,11,3,9,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step377754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377755⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377756⟩, True.intro⟩, step377757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212025 : Forces 13 101 12 [1,4,0,11,3,9,6,0,7,0,8,2] [] Required := by
  refine advance 4 6 ?_ step304643
  decide +kernel

theorem step212026 : Forces 13 101 12 [1,4,0,0,3,9,6,11,7,0,8,2] [] Required := by
  refine collision 4 7 7 9 18 ?_
  decide +kernel

theorem step212027 : Forces 13 101 12 [1,4,0,0,3,9,6,0,7,11,8,2] [] Required := by
  refine collision 4 7 8 10 18 ?_
  decide +kernel

theorem step135410 : Forces 13 101 11 [1,4,0,0,3,9,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step212023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212024⟩, step212025⟩, True.intro⟩, True.intro⟩, True.intro⟩, step212026⟩, True.intro⟩, step212027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75492 : Forces 13 101 10 [1,4,0,0,3,9,6,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step135410
  decide +kernel

theorem step212028 : Forces 13 101 12 [1,4,0,0,3,0,6,9,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step212029 : Forces 13 101 12 [1,4,11,0,3,0,6,9,7,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step212030 : Forces 13 101 12 [1,4,0,11,3,0,6,9,7,0,8,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520528e4c831439882c518828c2),(555,p 0xc98a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step212031 : Forces 13 101 12 [1,4,0,0,3,11,6,9,7,0,8,2] [] Required := by
  refine priced 9999 [(952,p 0x326292314814a38f2c518828c2),(477,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step212032 : Forces 13 101 12 [1,4,0,0,3,0,6,9,7,11,8,2] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step135411 : Forces 13 101 11 [1,4,0,0,3,0,6,9,7,0,8,2] [] Required := by
  refine splitGap ?_ step212028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212029⟩, step212030⟩, True.intro⟩, step212031⟩, True.intro⟩, True.intro⟩, True.intro⟩, step212032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75493 : Forces 13 101 10 [1,4,0,0,3,0,6,9,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step135411
  decide +kernel

theorem step212033 : Forces 13 101 12 [1,4,0,0,3,0,6,0,7,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step212034 : Forces 13 101 12 [1,4,11,0,3,0,6,0,7,9,8,2] [] Required := by
  refine collision 0 3 8 10 16 ?_
  decide +kernel

theorem step304644 : Forces 13 101 13 [1,4,0,11,3,0,6,0,7,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step304645 : Forces 13 101 13 [1,4,12,11,3,0,6,0,7,9,8,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step304646 : Forces 13 101 13 [1,4,0,11,3,12,6,0,7,9,8,2] [] Required := by
  refine collision 3 6 8 12 26 ?_
  decide +kernel

theorem step304647 : Forces 13 101 13 [1,4,0,11,3,0,6,12,7,9,8,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step212035 : Forces 13 101 12 [1,4,0,11,3,0,6,0,7,9,8,2] [] Required := by
  refine splitGap ?_ step304644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step304645⟩, True.intro⟩, True.intro⟩, step304646⟩, True.intro⟩, step304647⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212036 : Forces 13 101 12 [1,4,0,0,3,11,6,0,7,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step212037 : Forces 13 101 12 [1,4,0,0,3,0,6,11,7,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step135412 : Forces 13 101 11 [1,4,0,0,3,0,6,0,7,9,8,2] [] Required := by
  refine splitGap ?_ step212033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212034⟩, step212035⟩, True.intro⟩, step212036⟩, True.intro⟩, step212037⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75494 : Forces 13 101 10 [1,4,0,0,3,0,6,0,7,9,8,2] [] Required := by
  refine advance 10 12 ?_ step135412
  decide +kernel

theorem step35516 : Forces 13 101 9 [1,4,0,0,3,0,6,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step75489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75490⟩, step75491⟩, True.intro⟩, step75492⟩, True.intro⟩, step75493⟩, True.intro⟩, step75494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15853 : Forces 13 101 8 [1,4,0,0,3,0,6,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step35510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35511⟩, step35512⟩, True.intro⟩, step35513⟩, True.intro⟩, step35514⟩, True.intro⟩, step35515⟩, step35516⟩, True.intro⟩
  decide +kernel

end Pure13L101
