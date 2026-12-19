import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46081 : Forces 13 101 9 [3,1,0,0,5,7,0,6,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f2c518828c2),(1,p 0xcb2c92941320e60e728d24418820c2),(1,p 0x6594c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step46082 : Forces 13 101 9 [3,1,8,0,5,7,0,6,0,0,0,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step46083 : Forces 13 101 9 [3,1,0,8,5,7,0,6,0,0,0,2] [] Required := by
  refine priced 9997 [(833,p 0x65964c4a0a92730839441c834618830c2),(834,p 0x195494a439ce),(833,p 0x2e5294)] ?_
  decide +kernel

theorem step46084 : Forces 13 101 9 [3,1,0,0,5,7,8,6,0,0,0,2] [] Required := by
  refine priced 10007 [(137,p 0x65964c4a0624e312618929544818840c2),(99,p 0x65964c4a0624e2d2614929344818840c2),(137,p 0x65964c4a0624e2d261492933c718830c2),(1279,p 0xcb2992940b1c318818c2),(25,p 0x195494a42108),(162,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step46085 : Forces 13 101 9 [3,1,0,0,5,7,0,6,8,0,0,2] [] Required := by
  refine priced 20 [(1,p 0x659314918a41524e612728d34618828c2),(1,p 0x659314918a41524e612728d2c518828c2)] ?_
  decide +kernel

theorem step94520 : Forces 13 101 10 [3,1,0,0,5,7,0,6,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step94521 : Forces 13 101 10 [3,1,9,0,5,7,0,6,0,8,0,2] [] Required := by
  refine priced 9998 [(263,p 0x3262d464c4a0a94730939478c41862083102),(263,p 0x3262d464c4a0a92730839478c41862083102),(263,p 0x3262d464c4a0a92730839468c41862083102),(395,p 0x62d64c94a039ce),(1448,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step94522 : Forces 13 101 10 [3,1,0,9,5,7,0,6,0,8,0,2] [] Required := by
  refine priced 9997 [(833,p 0x3262d464c4a0a92730839441c834618830c2),(834,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step94523 : Forces 13 101 10 [3,1,0,0,5,7,9,6,0,8,0,2] [] Required := by
  refine priced 9999 [(588,p 0x19316a326250292712931134618828c2),(1177,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step94524 : Forces 13 101 10 [3,1,0,0,5,7,0,6,9,8,0,2] [] Required := by
  refine priced 9999 [(370,p 0x3262d4316918b41524e610728d34618828c2),(741,p 0x3262d4316918b41524e610728d2c518820c2)] ?_
  decide +kernel

theorem step158786 : Forces 13 101 11 [3,1,0,0,5,7,0,6,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step158787 : Forces 13 101 11 [3,1,10,0,5,7,0,6,0,8,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step158788 : Forces 13 101 11 [3,1,0,10,5,7,0,6,0,8,9,2] [] Required := by
  refine priced 9997 [(417,p 0x64c4a0b92730939441c834618830c2),(416,p 0x64c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step158789 : Forces 13 101 11 [3,1,0,0,5,7,10,6,0,8,9,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step397981 : Forces 13 101 14 [3,1,0,0,5,7,0,6,10,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step397982 : Forces 13 101 14 [3,1,13,0,5,7,0,6,10,8,9,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step397983 : Forces 13 101 14 [3,1,0,13,5,7,0,6,10,8,9,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step397984 : Forces 13 101 14 [3,1,0,0,5,7,13,6,10,8,9,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step338316 : Forces 13 101 13 [3,1,0,0,5,7,0,6,10,8,9,2] [] Required := by
  refine splitGap ?_ step397981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397982⟩, step397983⟩, True.intro⟩, True.intro⟩, step397984⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242535 : Forces 13 101 12 [3,1,0,0,5,7,0,6,10,8,9,2] [] Required := by
  refine advance 4 6 ?_ step338316
  decide +kernel

theorem step158790 : Forces 13 101 11 [3,1,0,0,5,7,0,6,10,8,9,2] [] Required := by
  refine advance 10 12 ?_ step242535
  decide +kernel

theorem step94525 : Forces 13 101 10 [3,1,0,0,5,7,0,6,0,8,9,2] [] Required := by
  refine splitGap ?_ step158786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158787⟩, step158788⟩, True.intro⟩, True.intro⟩, step158789⟩, True.intro⟩, step158790⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46086 : Forces 13 101 9 [3,1,0,0,5,7,0,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step94520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94521⟩, step94522⟩, True.intro⟩, True.intro⟩, step94523⟩, True.intro⟩, step94524⟩, True.intro⟩, step94525⟩, True.intro⟩
  decide +kernel

theorem step94526 : Forces 13 101 10 [3,1,0,0,5,7,0,6,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step94527 : Forces 13 101 10 [3,1,9,0,5,7,0,6,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step94528 : Forces 13 101 10 [3,1,0,9,5,7,0,6,0,0,8,2] [] Required := by
  refine priced 12 [(1,p 0x1964c4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step94529 : Forces 13 101 10 [3,1,0,0,5,7,9,6,0,0,8,2] [] Required := by
  refine priced 10006 [(370,p 0x1964c4a0624e292612929134618830c2),(186,p 0x1964c4a0524e252612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step242536 : Forces 13 101 12 [3,1,0,0,5,7,0,6,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step242537 : Forces 13 101 12 [3,1,11,0,5,7,0,6,9,0,8,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step242538 : Forces 13 101 12 [3,1,0,11,5,7,0,6,9,0,8,2] [] Required := by
  refine priced 9999 [(351,p 0xc98a48c520b92730939441c834618830c2),(526,p 0xc98a48c520992730839439c834618828c2),(702,p 0xb52839ce)] ?_
  decide +kernel

theorem step242539 : Forces 13 101 12 [3,1,0,0,5,7,11,6,9,0,8,2] [] Required := by
  refine priced 10004 [(667,p 0xc98a48c520628e294614a29134618830c2),(666,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step397985 : Forces 13 101 14 [3,1,0,0,5,7,0,6,9,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step448965 : Forces 13 101 17 [3,1,13,0,5,7,0,6,9,11,8,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step448966 : Forces 13 101 17 [3,1,13,16,5,7,0,6,9,11,8,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step448967 : Forces 13 101 17 [3,1,13,0,5,7,16,6,9,11,8,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step443501 : Forces 13 101 16 [3,1,13,0,5,7,0,6,9,11,8,2] [] Required := by
  refine splitGap ?_ step448965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448966⟩, True.intro⟩, True.intro⟩, step448967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step429835 : Forces 13 101 15 [3,1,13,0,5,7,0,6,9,11,8,2] [] Required := by
  refine advance 7 9 ?_ step443501
  decide +kernel

theorem step397986 : Forces 13 101 14 [3,1,13,0,5,7,0,6,9,11,8,2] [] Required := by
  refine advance 1 3 ?_ step429835
  decide +kernel

theorem step397987 : Forces 13 101 14 [3,1,0,13,5,7,0,6,9,11,8,2] [] Required := by
  refine priced 9996 [(208,p 0xc94730939441c834618830c2),(625,p 0xa92730939439c834618830c2)] ?_
  decide +kernel

theorem step397988 : Forces 13 101 14 [3,1,0,0,5,7,13,6,9,11,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step338317 : Forces 13 101 13 [3,1,0,0,5,7,0,6,9,11,8,2] [] Required := by
  refine splitGap ?_ step397985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397986⟩, step397987⟩, True.intro⟩, True.intro⟩, step397988⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242540 : Forces 13 101 12 [3,1,0,0,5,7,0,6,9,11,8,2] [] Required := by
  refine advance 4 6 ?_ step338317
  decide +kernel

theorem step158791 : Forces 13 101 11 [3,1,0,0,5,7,0,6,9,0,8,2] [] Required := by
  refine splitGap ?_ step242536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242537⟩, step242538⟩, True.intro⟩, True.intro⟩, step242539⟩, True.intro⟩, True.intro⟩, step242540⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94530 : Forces 13 101 10 [3,1,0,0,5,7,0,6,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step158791
  decide +kernel

theorem step242541 : Forces 13 101 12 [3,1,0,0,5,7,0,6,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step242542 : Forces 13 101 12 [3,1,11,0,5,7,0,6,0,9,8,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step242543 : Forces 13 101 12 [3,1,0,11,5,7,0,6,0,9,8,2] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step242544 : Forces 13 101 12 [3,1,0,0,5,7,11,6,0,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step242545 : Forces 13 101 12 [3,1,0,0,5,7,0,6,11,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step158792 : Forces 13 101 11 [3,1,0,0,5,7,0,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step242541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242542⟩, step242543⟩, True.intro⟩, True.intro⟩, step242544⟩, True.intro⟩, step242545⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94531 : Forces 13 101 10 [3,1,0,0,5,7,0,6,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step158792
  decide +kernel

theorem step46087 : Forces 13 101 9 [3,1,0,0,5,7,0,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step94526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94527⟩, step94528⟩, True.intro⟩, True.intro⟩, step94529⟩, True.intro⟩, step94530⟩, step94531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20262 : Forces 13 101 8 [3,1,0,0,5,7,0,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step46081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46082⟩, step46083⟩, True.intro⟩, True.intro⟩, step46084⟩, True.intro⟩, step46085⟩, step46086⟩, step46087⟩, True.intro⟩
  decide +kernel

theorem step46088 : Forces 13 101 9 [3,1,0,0,5,0,7,6,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step46089 : Forces 13 101 9 [3,1,8,0,5,0,7,6,0,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x65964a4a0524e44831468a41852082902),(1,p 0x65954a4a04a4e44831458a41852082102),(3,p 0x195494a4318c)] ?_
  decide +kernel

theorem step46090 : Forces 13 101 9 [3,1,0,8,5,0,7,6,0,0,0,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step46091 : Forces 13 101 9 [3,1,0,0,5,8,7,6,0,0,0,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step46092 : Forces 13 101 9 [3,1,0,0,5,0,7,6,8,0,0,2] [] Required := by
  refine priced 10003 [(171,p 0x659314918a40c51c992628f2c518828c2),(684,p 0x659314916a40a51c992628f2c518828c2),(171,p 0x659314916a40a51c990628b2c518828c2),(85,p 0x64a52878c62891c318818c2),(171,p 0x3252941c318818c2)] ?_
  decide +kernel

theorem step94532 : Forces 13 101 10 [3,1,0,0,5,0,7,6,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step94533 : Forces 13 101 10 [3,1,9,0,5,0,7,6,0,8,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step94534 : Forces 13 101 10 [3,1,0,9,5,0,7,6,0,8,0,2] [] Required := by
  refine priced 9999 [(185,p 0x3262d464c4a05a4e4c831441882c518828c2),(185,p 0x3262d464c4a0524e44831441882c518828c2),(556,p 0x3262d464a4a0524e44831441882c518828c2),(185,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step94535 : Forces 13 101 10 [3,1,0,0,5,9,7,6,0,8,0,2] [] Required := by
  refine priced 9999 [(588,p 0x19316a326250292712931134618828c2),(1177,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step94536 : Forces 13 101 10 [3,1,0,0,5,0,7,6,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step158793 : Forces 13 101 11 [3,1,0,0,5,0,7,6,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step158794 : Forces 13 101 11 [3,1,10,0,5,0,7,6,0,8,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step158795 : Forces 13 101 11 [3,1,0,10,5,0,7,6,0,8,9,2] [] Required := by
  refine priced 9999 [(222,p 0x64c4a0524e4c831441882c518828c2),(222,p 0x64c4a0524e44831441882c518828c2),(445,p 0x64a4a0524e44831441882c518828c2),(222,p 0x64a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step158796 : Forces 13 101 11 [3,1,0,0,5,10,7,6,0,8,9,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step158797 : Forces 13 101 11 [3,1,0,0,5,0,7,6,10,8,9,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step94537 : Forces 13 101 10 [3,1,0,0,5,0,7,6,0,8,9,2] [] Required := by
  refine splitGap ?_ step158793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158794⟩, step158795⟩, True.intro⟩, step158796⟩, True.intro⟩, True.intro⟩, step158797⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46093 : Forces 13 101 9 [3,1,0,0,5,0,7,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step94532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94533⟩, step94534⟩, True.intro⟩, step94535⟩, True.intro⟩, True.intro⟩, step94536⟩, True.intro⟩, step94537⟩, True.intro⟩
  decide +kernel

theorem step94538 : Forces 13 101 10 [3,1,0,0,5,0,7,6,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step94539 : Forces 13 101 10 [3,1,9,0,5,0,7,6,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step94540 : Forces 13 101 10 [3,1,0,9,5,0,7,6,0,0,8,2] [] Required := by
  refine priced 10000 [(556,p 0x1964b4a0524e4c831441882c518828c2),(277,p 0x1964b4a0524e44831439882c518828c2),(278,p 0x1964a4a04a4e44831439882c518828c2),(556,p 0x5294)] ?_
  decide +kernel

theorem step94541 : Forces 13 101 10 [3,1,0,0,5,9,7,6,0,0,8,2] [] Required := by
  refine priced 10006 [(370,p 0x1964c4a0624e292612929134618830c2),(186,p 0x1964c4a0524e252612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step94542 : Forces 13 101 10 [3,1,0,0,5,0,7,6,9,0,8,2] [] Required := by
  refine priced 20 [(2,p 0x19314918a40a51c992628f2c518828c2),(1,p 0xe18c4)] ?_
  decide +kernel

theorem step242546 : Forces 13 101 12 [3,1,0,0,5,0,7,6,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step429836 : Forces 13 101 15 [3,1,11,0,5,0,7,6,0,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step429837 : Forces 13 101 15 [3,1,11,14,5,0,7,6,0,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step429838 : Forces 13 101 15 [3,1,11,0,5,14,7,6,0,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step448968 : Forces 13 101 17 [3,1,11,0,5,0,7,6,14,9,8,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step448969 : Forces 13 101 17 [3,1,11,16,5,0,7,6,14,9,8,2] [] Required := by
  refine collision 1 5 8 12 33 ?_
  decide +kernel

theorem step448970 : Forces 13 101 17 [3,1,11,0,5,16,7,6,14,9,8,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step443502 : Forces 13 101 16 [3,1,11,0,5,0,7,6,14,9,8,2] [] Required := by
  refine splitGap ?_ step448968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448969⟩, True.intro⟩, step448970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step429839 : Forces 13 101 15 [3,1,11,0,5,0,7,6,14,9,8,2] [] Required := by
  refine advance 0 3 ?_ step443502
  decide +kernel

theorem step397989 : Forces 13 101 14 [3,1,11,0,5,0,7,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step429836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step429837⟩, True.intro⟩, step429838⟩, True.intro⟩, True.intro⟩, step429839⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338318 : Forces 13 101 13 [3,1,11,0,5,0,7,6,0,9,8,2] [] Required := by
  refine advance 6 8 ?_ step397989
  decide +kernel

theorem step242547 : Forces 13 101 12 [3,1,11,0,5,0,7,6,0,9,8,2] [] Required := by
  refine advance 1 3 ?_ step338318
  decide +kernel

theorem step338319 : Forces 13 101 13 [3,1,0,11,5,0,7,6,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step338320 : Forces 13 101 13 [3,1,12,11,5,0,7,6,0,9,8,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step338321 : Forces 13 101 13 [3,1,0,11,5,12,7,6,0,9,8,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step338322 : Forces 13 101 13 [3,1,0,11,5,0,7,6,12,9,8,2] [] Required := by
  refine priced 9999 [(833,p 0x4c831439882c518828c2),(834,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step242548 : Forces 13 101 12 [3,1,0,11,5,0,7,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step338319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338320⟩, True.intro⟩, True.intro⟩, step338321⟩, True.intro⟩, True.intro⟩, step338322⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338323 : Forces 13 101 13 [3,1,0,0,5,11,7,6,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step338324 : Forces 13 101 13 [3,1,12,0,5,11,7,6,0,9,8,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step338325 : Forces 13 101 13 [3,1,0,12,5,11,7,6,0,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step338326 : Forces 13 101 13 [3,1,0,0,5,11,7,6,12,9,8,2] [] Required := by
  refine collision 4 8 8 11 29 ?_
  decide +kernel

theorem step242549 : Forces 13 101 12 [3,1,0,0,5,11,7,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step338323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338324⟩, step338325⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338326⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242550 : Forces 13 101 12 [3,1,0,0,5,0,7,6,11,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step158798 : Forces 13 101 11 [3,1,0,0,5,0,7,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step242546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242547⟩, step242548⟩, True.intro⟩, step242549⟩, True.intro⟩, True.intro⟩, step242550⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94543 : Forces 13 101 10 [3,1,0,0,5,0,7,6,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step158798
  decide +kernel

theorem step46094 : Forces 13 101 9 [3,1,0,0,5,0,7,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step94538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94539⟩, step94540⟩, True.intro⟩, step94541⟩, True.intro⟩, True.intro⟩, step94542⟩, step94543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20263 : Forces 13 101 8 [3,1,0,0,5,0,7,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step46088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46089⟩, step46090⟩, True.intro⟩, step46091⟩, True.intro⟩, True.intro⟩, step46092⟩, step46093⟩, step46094⟩, True.intro⟩
  decide +kernel

theorem step20264 : Forces 13 101 8 [3,1,0,0,5,0,0,6,7,0,0,2] [] Required := by
  refine priced 10000 [(270,p 0xcb2629231482a992628f34618830c2),(451,p 0xcb2629231482a992628d2c518828c2),(270,p 0xcb2629231482a990628d2c518828c2),(90,p 0x64a52879a318a1c318818c2),(90,p 0xb5ac318c)] ?_
  decide +kernel

theorem step46095 : Forces 13 101 9 [3,1,0,0,5,0,0,6,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step158799 : Forces 13 101 11 [3,1,8,0,5,0,0,6,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step158800 : Forces 13 101 11 [3,1,8,10,5,0,0,6,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step158801 : Forces 13 101 11 [3,1,8,0,5,10,0,6,0,7,0,2] [] Required := by
  refine priced 10000 [(185,p 0x3262d464c4a0a92730839468a41852082902),(926,p 0x3262d464a4a0990730839468a41852082902),(1482,p 0x18b5894a439ce)] ?_
  decide +kernel

theorem step158802 : Forces 13 101 11 [3,1,8,0,5,0,10,6,0,7,0,2] [] Required := by
  refine priced 10003 [(1053,p 0x3262d464a4a0524e44831468a41852082902),(526,p 0x19316a2a4a503c63142108),(526,p 0xc5ac318c),(527,p 0xb5ac318c)] ?_
  decide +kernel

theorem step158803 : Forces 13 101 11 [3,1,8,0,5,0,0,6,10,7,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d4316918b4154c831468a41852082902)] ?_
  decide +kernel

theorem step158804 : Forces 13 101 11 [3,1,8,0,5,0,0,6,0,7,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step94544 : Forces 13 101 10 [3,1,8,0,5,0,0,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step158799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step158800⟩, True.intro⟩, step158801⟩, step158802⟩, True.intro⟩, step158803⟩, True.intro⟩, step158804⟩, True.intro⟩
  decide +kernel

theorem step46096 : Forces 13 101 9 [3,1,8,0,5,0,0,6,0,7,0,2] [] Required := by
  refine advance 1 3 ?_ step94544
  decide +kernel

theorem step46097 : Forces 13 101 9 [3,1,0,8,5,0,0,6,0,7,0,2] [] Required := by
  refine priced 9997 [(476,p 0x64c5a8c9894154c8314418834618830c2),(476,p 0x64c5a8c98941544831439882c518828c2),(477,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step94545 : Forces 13 101 10 [3,1,0,0,5,8,0,6,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step94546 : Forces 13 101 10 [3,1,9,0,5,8,0,6,0,7,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step94547 : Forces 13 101 10 [3,1,0,9,5,8,0,6,0,7,0,2] [] Required := by
  refine priced 9997 [(833,p 0x3262d464c4a0a92730839441c834618830c2),(834,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step94548 : Forces 13 101 10 [3,1,0,0,5,8,9,6,0,7,0,2] [] Required := by
  refine priced 9999 [(588,p 0x19316a326250292712931134618828c2),(1177,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step94549 : Forces 13 101 10 [3,1,0,0,5,8,0,6,9,7,0,2] [] Required := by
  refine priced 9999 [(370,p 0x3262d4316918b41524e610728d34618828c2),(741,p 0x3262d4316918b41524e610728d2c518820c2)] ?_
  decide +kernel

theorem step158805 : Forces 13 101 11 [3,1,0,0,5,8,0,6,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step158806 : Forces 13 101 11 [3,1,10,0,5,8,0,6,0,7,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step158807 : Forces 13 101 11 [3,1,0,10,5,8,0,6,0,7,9,2] [] Required := by
  refine priced 9997 [(417,p 0x64c4a0b92730939441c834618830c2),(416,p 0x64c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step158808 : Forces 13 101 11 [3,1,0,0,5,8,10,6,0,7,9,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step158809 : Forces 13 101 11 [3,1,0,0,5,8,0,6,10,7,9,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step94550 : Forces 13 101 10 [3,1,0,0,5,8,0,6,0,7,9,2] [] Required := by
  refine splitGap ?_ step158805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158806⟩, step158807⟩, True.intro⟩, True.intro⟩, step158808⟩, True.intro⟩, step158809⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46098 : Forces 13 101 9 [3,1,0,0,5,8,0,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step94545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94546⟩, step94547⟩, True.intro⟩, True.intro⟩, step94548⟩, True.intro⟩, step94549⟩, True.intro⟩, step94550⟩, True.intro⟩
  decide +kernel

theorem step94551 : Forces 13 101 10 [3,1,0,0,5,0,8,6,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step242551 : Forces 13 101 12 [3,1,9,0,5,0,8,6,0,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step242552 : Forces 13 101 12 [3,1,9,11,5,0,8,6,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c83143988),(1,p 0x3262d46494a04a4e4473143188),(1,p 0xc98b51325281e318a)] ?_
  decide +kernel

theorem step242553 : Forces 13 101 12 [3,1,9,0,5,11,8,6,0,7,0,2] [] Required := by
  refine priced 10003 [(1053,p 0x64c5a8c94940a49c68a41852082902),(526,p 0xc96b5094a42108),(1053,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step242554 : Forces 13 101 12 [3,1,9,0,5,0,8,6,11,7,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step242555 : Forces 13 101 12 [3,1,9,0,5,0,8,6,0,7,11,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step158810 : Forces 13 101 11 [3,1,9,0,5,0,8,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step242551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step242552⟩, True.intro⟩, step242553⟩, True.intro⟩, True.intro⟩, step242554⟩, True.intro⟩, step242555⟩, True.intro⟩
  decide +kernel

theorem step94552 : Forces 13 101 10 [3,1,9,0,5,0,8,6,0,7,0,2] [] Required := by
  refine advance 1 3 ?_ step158810
  decide +kernel

theorem step94553 : Forces 13 101 10 [3,1,0,9,5,0,8,6,0,7,0,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step94554 : Forces 13 101 10 [3,1,0,0,5,9,8,6,0,7,0,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step94555 : Forces 13 101 10 [3,1,0,0,5,0,8,6,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step158811 : Forces 13 101 11 [3,1,0,0,5,0,8,6,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step158812 : Forces 13 101 11 [3,1,10,0,5,0,8,6,0,7,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step338327 : Forces 13 101 13 [3,1,0,10,5,0,8,6,0,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step338328 : Forces 13 101 13 [3,1,12,10,5,0,8,6,0,7,9,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step397990 : Forces 13 101 14 [3,1,0,10,5,12,8,6,0,7,9,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step397991 : Forces 13 101 14 [3,1,13,10,5,12,8,6,0,7,9,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step397992 : Forces 13 101 14 [3,1,0,10,5,12,8,6,13,7,9,2] [] Required := by
  refine collision 4 8 8 12 31 ?_
  decide +kernel

theorem step338329 : Forces 13 101 13 [3,1,0,10,5,12,8,6,0,7,9,2] [] Required := by
  refine splitGap ?_ step397990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397991⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397992⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338330 : Forces 13 101 13 [3,1,0,10,5,0,8,6,12,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step242556 : Forces 13 101 12 [3,1,0,10,5,0,8,6,0,7,9,2] [] Required := by
  refine splitGap ?_ step338327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338328⟩, True.intro⟩, True.intro⟩, step338329⟩, True.intro⟩, True.intro⟩, step338330⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158813 : Forces 13 101 11 [3,1,0,10,5,0,8,6,0,7,9,2] [] Required := by
  refine advance 10 12 ?_ step242556
  decide +kernel

theorem step158814 : Forces 13 101 11 [3,1,0,0,5,10,8,6,0,7,9,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step158815 : Forces 13 101 11 [3,1,0,0,5,0,8,6,10,7,9,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step94556 : Forces 13 101 10 [3,1,0,0,5,0,8,6,0,7,9,2] [] Required := by
  refine splitGap ?_ step158811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158812⟩, step158813⟩, True.intro⟩, step158814⟩, True.intro⟩, True.intro⟩, step158815⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46099 : Forces 13 101 9 [3,1,0,0,5,0,8,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step94551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94552⟩, step94553⟩, True.intro⟩, step94554⟩, True.intro⟩, True.intro⟩, step94555⟩, True.intro⟩, step94556⟩, True.intro⟩
  decide +kernel

theorem step46100 : Forces 13 101 9 [3,1,0,0,5,0,0,6,8,7,0,2] [] Required := by
  refine priced 10000 [(833,p 0x64c5a862d2316826990628f2c518828c2),(834,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step94557 : Forces 13 101 10 [3,1,0,0,5,0,0,6,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step94558 : Forces 13 101 10 [3,1,9,0,5,0,0,6,0,7,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step242557 : Forces 13 101 12 [3,1,0,9,5,0,0,6,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step242558 : Forces 13 101 12 [3,1,11,9,5,0,0,6,0,7,8,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step338331 : Forces 13 101 13 [3,1,0,9,5,11,0,6,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step338332 : Forces 13 101 13 [3,1,12,9,5,11,0,6,0,7,8,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step397993 : Forces 13 101 14 [3,1,0,9,5,11,12,6,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step397994 : Forces 13 101 14 [3,1,13,9,5,11,12,6,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step397995 : Forces 13 101 14 [3,1,0,9,5,11,12,6,13,7,8,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step338333 : Forces 13 101 13 [3,1,0,9,5,11,12,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step397993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397994⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397995⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338334 : Forces 13 101 13 [3,1,0,9,5,11,0,6,12,7,8,2] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step242559 : Forces 13 101 12 [3,1,0,9,5,11,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step338331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338332⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338333⟩, True.intro⟩, step338334⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242560 : Forces 13 101 12 [3,1,0,9,5,0,11,6,0,7,8,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step242561 : Forces 13 101 12 [3,1,0,9,5,0,0,6,11,7,8,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step158816 : Forces 13 101 11 [3,1,0,9,5,0,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step242557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242558⟩, True.intro⟩, True.intro⟩, step242559⟩, step242560⟩, True.intro⟩, step242561⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94559 : Forces 13 101 10 [3,1,0,9,5,0,0,6,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step158816
  decide +kernel

theorem step242562 : Forces 13 101 12 [3,1,0,0,5,9,0,6,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step242563 : Forces 13 101 12 [3,1,11,0,5,9,0,6,0,7,8,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step338335 : Forces 13 101 13 [3,1,0,11,5,9,0,6,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step338336 : Forces 13 101 13 [3,1,12,11,5,9,0,6,0,7,8,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step397996 : Forces 13 101 14 [3,1,0,11,5,9,12,6,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step397997 : Forces 13 101 14 [3,1,13,11,5,9,12,6,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step397998 : Forces 13 101 14 [3,1,0,11,5,9,12,6,13,7,8,2] [] Required := by
  refine collision 4 7 7 10 26 ?_
  decide +kernel

theorem step338337 : Forces 13 101 13 [3,1,0,11,5,9,12,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step397996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397998⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338338 : Forces 13 101 13 [3,1,0,11,5,9,0,6,12,7,8,2] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step242564 : Forces 13 101 12 [3,1,0,11,5,9,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step338335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338336⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338337⟩, True.intro⟩, step338338⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step242565 : Forces 13 101 12 [3,1,0,0,5,9,11,6,0,7,8,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step242566 : Forces 13 101 12 [3,1,0,0,5,9,0,6,11,7,8,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step158817 : Forces 13 101 11 [3,1,0,0,5,9,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step242562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step242563⟩, step242564⟩, True.intro⟩, True.intro⟩, step242565⟩, True.intro⟩, step242566⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94560 : Forces 13 101 10 [3,1,0,0,5,9,0,6,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step158817
  decide +kernel

theorem step94561 : Forces 13 101 10 [3,1,0,0,5,0,9,6,0,7,8,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step94562 : Forces 13 101 10 [3,1,0,0,5,0,0,6,9,7,8,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step46101 : Forces 13 101 9 [3,1,0,0,5,0,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step94557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94558⟩, step94559⟩, True.intro⟩, step94560⟩, step94561⟩, True.intro⟩, step94562⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20265 : Forces 13 101 8 [3,1,0,0,5,0,0,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step46095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46096⟩, step46097⟩, True.intro⟩, step46098⟩, step46099⟩, True.intro⟩, step46100⟩, True.intro⟩, step46101⟩, True.intro⟩
  decide +kernel

end Pure13L101
