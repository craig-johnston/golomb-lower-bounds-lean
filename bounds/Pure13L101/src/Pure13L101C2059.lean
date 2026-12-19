import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20769 : Forces 13 101 8 [4,1,0,0,6,0,0,3,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19659312826990628f2c518828c2),(1,p 0x1965925282688e628d24418820c2),(1,p 0x1965325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step20770 : Forces 13 101 8 [4,1,7,0,6,0,0,3,0,0,0,2] [] Required := by
  refine priced 9999 [(123,p 0xcb2c9694154c831468a41852082902),(494,p 0xcb2c96941344831468a41852082902),(494,p 0xcb2c94941344831468a41852082902),(617,p 0x195494a489a318a),(124,p 0x195494a479a318a),(617,p 0x65525291e318c)] ?_
  decide +kernel

theorem step20771 : Forces 13 101 8 [4,1,0,7,6,0,0,3,0,0,0,2] [] Required := by
  refine priced 20 [(1,p 0xcb2c9894154c8314418834618828c2),(1,p 0xcb2c98941344831439882c518828c2),(1,p 0x64a52839ce)] ?_
  decide +kernel

theorem step47589 : Forces 13 101 9 [4,1,0,0,6,7,0,3,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e610728f2c518828c2),(1,p 0xcb2c92941320e60e728d24418820c2),(1,p 0x6594c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step47590 : Forces 13 101 9 [4,1,8,0,6,7,0,3,0,0,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step47591 : Forces 13 101 9 [4,1,0,8,6,7,0,3,0,0,0,2] [] Required := by
  refine priced 9997 [(833,p 0x65964c4a0a92730839441c834618830c2),(834,p 0x195494a439ce),(833,p 0x2e5294)] ?_
  decide +kernel

theorem step47592 : Forces 13 101 9 [4,1,0,0,6,7,8,3,0,0,0,2] [] Required := by
  refine priced 10007 [(137,p 0x65964c4a0624e312618929544818840c2),(99,p 0x65964c4a0624e2d2614929344818840c2),(137,p 0x65964c4a0624e2d261492933c718830c2),(1279,p 0xcb2992940b1c318818c2),(25,p 0x195494a42108),(162,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step47593 : Forces 13 101 9 [4,1,0,0,6,7,0,3,8,0,0,2] [] Required := by
  refine priced 25 [(2,p 0x659314918a41528e612728f34618828c2),(1,p 0x65729490e73891c318818c2)] ?_
  decide +kernel

theorem step97528 : Forces 13 101 10 [4,1,0,0,6,7,0,3,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step97529 : Forces 13 101 10 [4,1,9,0,6,7,0,3,0,8,0,2] [] Required := by
  refine priced 9998 [(735,p 0x3262d464c4a0a92730839478c41862083102),(294,p 0xc5ac4a524473982108),(147,p 0x316b12948739c2108),(1471,p 0x18b5894a439ce),(147,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step97530 : Forces 13 101 10 [4,1,0,9,6,7,0,3,0,8,0,2] [] Required := by
  refine priced 23 [(1,p 0x3262d464c4a0a94730839441c834618830c2),(1,p 0x3262d464c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step97531 : Forces 13 101 10 [4,1,0,0,6,7,9,3,0,8,0,2] [] Required := by
  refine priced 10005 [(385,p 0x3262d464c4a0624e29261492913c718830c2),(769,p 0x64c5a8a92940d1c318818c2),(769,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step97532 : Forces 13 101 10 [4,1,0,0,6,7,0,3,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step163457 : Forces 13 101 11 [4,1,0,0,6,7,0,3,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step163458 : Forces 13 101 11 [4,1,10,0,6,7,0,3,0,8,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step163459 : Forces 13 101 11 [4,1,0,10,6,7,0,3,0,8,9,2] [] Required := by
  refine priced 20 [(1,p 0x64c4a0a92730839441c834618828c2),(1,p 0x64c4a0990730839439c82c518828c2)] ?_
  decide +kernel

theorem step163460 : Forces 13 101 11 [4,1,0,0,6,7,10,3,0,8,9,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step163461 : Forces 13 101 11 [4,1,0,0,6,7,0,3,10,8,9,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step97533 : Forces 13 101 10 [4,1,0,0,6,7,0,3,0,8,9,2] [] Required := by
  refine splitGap ?_ step163457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163458⟩, step163459⟩, True.intro⟩, True.intro⟩, step163460⟩, True.intro⟩, step163461⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47594 : Forces 13 101 9 [4,1,0,0,6,7,0,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step97528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97529⟩, step97530⟩, True.intro⟩, True.intro⟩, step97531⟩, True.intro⟩, step97532⟩, True.intro⟩, step97533⟩, True.intro⟩
  decide +kernel

theorem step97534 : Forces 13 101 10 [4,1,0,0,6,7,0,3,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step97535 : Forces 13 101 10 [4,1,9,0,6,7,0,3,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step97536 : Forces 13 101 10 [4,1,0,9,6,7,0,3,0,0,8,2] [] Required := by
  refine priced 20 [(1,p 0x1964c4a0a92730839441c834618828c2),(1,p 0x1964c4a0990730839439c82c518828c2),(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step97537 : Forces 13 101 10 [4,1,0,0,6,7,9,3,0,0,8,2] [] Required := by
  refine priced 10000 [(476,p 0x1964c4a0524e252612928f34618830c2),(953,p 0x32a92940d1c318818c2),(476,p 0x32992940b1c318818c2),(476,p 0x4a52)] ?_
  decide +kernel

theorem step97538 : Forces 13 101 10 [4,1,0,0,6,7,0,3,9,0,8,2] [] Required := by
  refine priced 10003 [(287,p 0x19314918a41524e612728f34618830c2),(681,p 0x19314918a41524e612728d2c518828c2),(36,p 0x1729490e73891c318818c2),(71,p 0xb94a4891c318818c2),(36,p 0x91c318818c2)] ?_
  decide +kernel

theorem step250400 : Forces 13 101 12 [4,1,0,0,6,7,0,3,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step250401 : Forces 13 101 12 [4,1,11,0,6,7,0,3,0,9,8,2] [] Required := by
  refine priced 16 [(1,p 0x64c4a0992730839468c41862082902),(2,p 0x264a504473982908),(1,p 0x992940839c2108)] ?_
  decide +kernel

theorem step250402 : Forces 13 101 12 [4,1,0,11,6,7,0,3,0,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step250403 : Forces 13 101 12 [4,1,0,0,6,7,11,3,0,9,8,2] [] Required := by
  refine priced 10008 [(313,p 0x64c4a0624e312614929134618828c2),(2187,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step250404 : Forces 13 101 12 [4,1,0,0,6,7,0,3,11,9,8,2] [] Required := by
  refine priced 25 [(1,p 0x1524e610728d2c518828c2),(1,p 0x1524e610728d2c518820c2),(1,p 0x1320e610728d2c518820c2)] ?_
  decide +kernel

theorem step163462 : Forces 13 101 11 [4,1,0,0,6,7,0,3,0,9,8,2] [] Required := by
  refine splitGap ?_ step250400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250401⟩, step250402⟩, True.intro⟩, True.intro⟩, step250403⟩, True.intro⟩, step250404⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97539 : Forces 13 101 10 [4,1,0,0,6,7,0,3,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step163462
  decide +kernel

theorem step47595 : Forces 13 101 9 [4,1,0,0,6,7,0,3,0,0,8,2] [] Required := by
  refine splitGap ?_ step97534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97535⟩, step97536⟩, True.intro⟩, True.intro⟩, step97537⟩, True.intro⟩, step97538⟩, step97539⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20772 : Forces 13 101 8 [4,1,0,0,6,7,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step47589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47590⟩, step47591⟩, True.intro⟩, True.intro⟩, step47592⟩, True.intro⟩, step47593⟩, step47594⟩, step47595⟩, True.intro⟩
  decide +kernel

theorem step47596 : Forces 13 101 9 [4,1,0,0,6,0,7,3,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step47597 : Forces 13 101 9 [4,1,8,0,6,0,7,3,0,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x65964a4a0524e44831468a41852082902),(1,p 0x65954a4a04a4e44831458a41852082102),(3,p 0x195494a4318c)] ?_
  decide +kernel

theorem step47598 : Forces 13 101 9 [4,1,0,8,6,0,7,3,0,0,0,2] [] Required := by
  refine priced 9999 [(222,p 0x65964c4a05a4e4c831441882c518828c2),(222,p 0x65964b4a0524e44831441882c518828c2),(445,p 0x65964a4a0524e44831441882c518828c2),(222,p 0x65964a4a0524e44831439882c518828c2),(222,p 0x2e5294)] ?_
  decide +kernel

theorem step47599 : Forces 13 101 9 [4,1,0,0,6,8,7,3,0,0,0,2] [] Required := by
  refine priced 10007 [(137,p 0x65964c4a0624e312618929544818840c2),(99,p 0x65964c4a0624e2d2614929344818840c2),(137,p 0x65964c4a0624e2d261492933c718830c2),(1279,p 0xcb2992940b1c318818c2),(25,p 0x195494a42108),(162,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step47600 : Forces 13 101 9 [4,1,0,0,6,0,7,3,8,0,0,2] [] Required := by
  refine priced 10003 [(171,p 0x659314918a40c51c992628f2c518828c2),(684,p 0x659314916a40a51c992628f2c518828c2),(171,p 0x659314916a40a51c990628b2c518828c2),(85,p 0x64a52878c62891c318818c2),(171,p 0x3252941c318818c2)] ?_
  decide +kernel

theorem step97540 : Forces 13 101 10 [4,1,0,0,6,0,7,3,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step97541 : Forces 13 101 10 [4,1,9,0,6,0,7,3,0,8,0,2] [] Required := by
  refine collision 1 3 6 8 10 ?_
  decide +kernel

theorem step97542 : Forces 13 101 10 [4,1,0,9,6,0,7,3,0,8,0,2] [] Required := by
  refine priced 10001 [(556,p 0x3262d464c4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a04a4e44831439882c518828c2),(2222,p 0x5ad6)] ?_
  decide +kernel

theorem step97543 : Forces 13 101 10 [4,1,0,0,6,9,7,3,0,8,0,2] [] Required := by
  refine priced 10005 [(385,p 0x3262d464c4a0624e29261492913c718830c2),(769,p 0x64c5a8a92940d1c318818c2),(769,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step97544 : Forces 13 101 10 [4,1,0,0,6,0,7,3,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step347326 : Forces 13 101 13 [4,1,0,0,6,0,7,3,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step347327 : Forces 13 101 13 [4,1,12,0,6,0,7,3,0,8,9,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step347328 : Forces 13 101 13 [4,1,0,12,6,0,7,3,0,8,9,2] [] Required := by
  refine priced 20 [(1,p 0x64c4a05a4e4c8314418834618828c2),(1,p 0x64a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step347329 : Forces 13 101 13 [4,1,0,0,6,12,7,3,0,8,9,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step347330 : Forces 13 101 13 [4,1,0,0,6,0,7,3,12,8,9,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step250405 : Forces 13 101 12 [4,1,0,0,6,0,7,3,0,8,9,2] [] Required := by
  refine splitGap ?_ step347326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347327⟩, step347328⟩, True.intro⟩, step347329⟩, True.intro⟩, True.intro⟩, step347330⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163463 : Forces 13 101 11 [4,1,0,0,6,0,7,3,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step250405
  decide +kernel

theorem step97545 : Forces 13 101 10 [4,1,0,0,6,0,7,3,0,8,9,2] [] Required := by
  refine advance 6 8 ?_ step163463
  decide +kernel

theorem step47601 : Forces 13 101 9 [4,1,0,0,6,0,7,3,0,8,0,2] [] Required := by
  refine splitGap ?_ step97540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97541⟩, step97542⟩, True.intro⟩, step97543⟩, True.intro⟩, True.intro⟩, step97544⟩, True.intro⟩, step97545⟩, True.intro⟩
  decide +kernel

theorem step47602 : Forces 13 101 9 [4,1,0,0,6,0,7,3,0,0,8,2] [] Required := by
  refine collision 6 8 10 12 10 ?_
  decide +kernel

theorem step20773 : Forces 13 101 8 [4,1,0,0,6,0,7,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step47596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47597⟩, step47598⟩, True.intro⟩, step47599⟩, True.intro⟩, True.intro⟩, step47600⟩, step47601⟩, step47602⟩, True.intro⟩
  decide +kernel

theorem step20774 : Forces 13 101 8 [4,1,0,0,6,0,0,3,7,0,0,2] [] Required := by
  refine priced 10000 [(270,p 0xcb2629231482a992628f34618830c2),(451,p 0xcb2629231482a992628d2c518828c2),(270,p 0xcb2629231482a990628d2c518828c2),(90,p 0x64a52879a318a1c318818c2),(90,p 0xb5ac318c)] ?_
  decide +kernel

theorem step47603 : Forces 13 101 9 [4,1,0,0,6,0,0,3,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step47604 : Forces 13 101 9 [4,1,8,0,6,0,0,3,0,7,0,2] [] Required := by
  refine priced 10000 [(222,p 0x64c5a8c9894154c831468a41852082902),(445,p 0x64c5a8c98941544831468a41852082902),(444,p 0x64c5a8c94941344831468a41852082902),(333,p 0xc5ac89a318a),(667,p 0xc5ac79a318a)] ?_
  decide +kernel

theorem step47605 : Forces 13 101 9 [4,1,0,8,6,0,0,3,0,7,0,2] [] Required := by
  refine priced 20 [(1,p 0x64c5a8c989415448314418834618828c2),(1,p 0x64c5a8c98941544831439882c518828c2),(1,p 0x316b1e318c)] ?_
  decide +kernel

theorem step97546 : Forces 13 101 10 [4,1,0,0,6,8,0,3,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step97547 : Forces 13 101 10 [4,1,9,0,6,8,0,3,0,7,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step97548 : Forces 13 101 10 [4,1,0,9,6,8,0,3,0,7,0,2] [] Required := by
  refine priced 23 [(1,p 0x3262d464c4a0a94730839441c834618830c2),(1,p 0x3262d464c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step97549 : Forces 13 101 10 [4,1,0,0,6,8,9,3,0,7,0,2] [] Required := by
  refine priced 10005 [(385,p 0x3262d464c4a0624e29261492913c718830c2),(769,p 0x64c5a8a92940d1c318818c2),(769,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step97550 : Forces 13 101 10 [4,1,0,0,6,8,0,3,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step163464 : Forces 13 101 11 [4,1,0,0,6,8,0,3,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step163465 : Forces 13 101 11 [4,1,10,0,6,8,0,3,0,7,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step163466 : Forces 13 101 11 [4,1,0,10,6,8,0,3,0,7,9,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step163467 : Forces 13 101 11 [4,1,0,0,6,8,10,3,0,7,9,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step163468 : Forces 13 101 11 [4,1,0,0,6,8,0,3,10,7,9,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step97551 : Forces 13 101 10 [4,1,0,0,6,8,0,3,0,7,9,2] [] Required := by
  refine splitGap ?_ step163464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163465⟩, step163466⟩, True.intro⟩, True.intro⟩, step163467⟩, True.intro⟩, step163468⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47606 : Forces 13 101 9 [4,1,0,0,6,8,0,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step97546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97547⟩, step97548⟩, True.intro⟩, True.intro⟩, step97549⟩, True.intro⟩, step97550⟩, True.intro⟩, step97551⟩, True.intro⟩
  decide +kernel

theorem step97552 : Forces 13 101 10 [4,1,0,0,6,0,8,3,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step97553 : Forces 13 101 10 [4,1,9,0,6,0,8,3,0,7,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d464a4a0524e44831468a41852082902),(1,p 0x3262d454a4a04a4e44831458a41852082102),(3,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step97554 : Forces 13 101 10 [4,1,0,9,6,0,8,3,0,7,0,2] [] Required := by
  refine priced 10001 [(556,p 0x3262d464c4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a04a4e44831439882c518828c2),(2222,p 0x5ad6)] ?_
  decide +kernel

theorem step97555 : Forces 13 101 10 [4,1,0,0,6,9,8,3,0,7,0,2] [] Required := by
  refine priced 10005 [(385,p 0x3262d464c4a0624e29261492913c718830c2),(769,p 0x64c5a8a92940d1c318818c2),(769,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step97556 : Forces 13 101 10 [4,1,0,0,6,0,8,3,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step97557 : Forces 13 101 10 [4,1,0,0,6,0,8,3,0,7,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step47607 : Forces 13 101 9 [4,1,0,0,6,0,8,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step97552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97553⟩, step97554⟩, True.intro⟩, step97555⟩, True.intro⟩, True.intro⟩, step97556⟩, True.intro⟩, step97557⟩, True.intro⟩
  decide +kernel

theorem step47608 : Forces 13 101 9 [4,1,0,0,6,0,0,3,8,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d2316826990628f2c518828c2),(1,p 0x3262d431692688e628d24418820c2),(1,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step97558 : Forces 13 101 10 [4,1,0,0,6,0,0,3,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step97559 : Forces 13 101 10 [4,1,9,0,6,0,0,3,0,7,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step97560 : Forces 13 101 10 [4,1,0,9,6,0,0,3,0,7,8,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step97561 : Forces 13 101 10 [4,1,0,0,6,9,0,3,0,7,8,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step250406 : Forces 13 101 12 [4,1,0,0,6,0,9,3,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step250407 : Forces 13 101 12 [4,1,11,0,6,0,9,3,0,7,8,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step250408 : Forces 13 101 12 [4,1,0,11,6,0,9,3,0,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step250409 : Forces 13 101 12 [4,1,0,0,6,11,9,3,0,7,8,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step250410 : Forces 13 101 12 [4,1,0,0,6,0,9,3,11,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step163469 : Forces 13 101 11 [4,1,0,0,6,0,9,3,0,7,8,2] [] Required := by
  refine splitGap ?_ step250406 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250407⟩, step250408⟩, True.intro⟩, step250409⟩, True.intro⟩, True.intro⟩, step250410⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97562 : Forces 13 101 10 [4,1,0,0,6,0,9,3,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step163469
  decide +kernel

theorem step97563 : Forces 13 101 10 [4,1,0,0,6,0,0,3,9,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step47609 : Forces 13 101 9 [4,1,0,0,6,0,0,3,0,7,8,2] [] Required := by
  refine splitGap ?_ step97558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97559⟩, step97560⟩, True.intro⟩, step97561⟩, step97562⟩, True.intro⟩, step97563⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20775 : Forces 13 101 8 [4,1,0,0,6,0,0,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step47603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47604⟩, step47605⟩, True.intro⟩, step47606⟩, step47607⟩, True.intro⟩, step47608⟩, True.intro⟩, step47609⟩, True.intro⟩
  decide +kernel

theorem step47610 : Forces 13 101 9 [4,1,0,0,6,0,0,3,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step47611 : Forces 13 101 9 [4,1,8,0,6,0,0,3,0,0,7,2] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step47612 : Forces 13 101 9 [4,1,0,8,6,0,0,3,0,0,7,2] [] Required := by
  refine priced 73 [(5,p 0x32c9894154c8314418834618828c2),(1,p 0x32c98941544831431882c518828c2),(1,p 0x32c96941344731431882c518828c2),(4,p 0xa52839ce)] ?_
  decide +kernel

theorem step163470 : Forces 13 101 11 [4,1,0,0,6,8,0,3,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step163471 : Forces 13 101 11 [4,1,10,0,6,8,0,3,0,0,7,2] [] Required := by
  refine priced 10000 [(208,p 0x1964c4a0a92730939488c41862083102),(417,p 0x1964c4a0992730839468c41862082902),(833,p 0xca64a504473982908),(834,p 0x2e992940839c2108)] ?_
  decide +kernel

theorem step163472 : Forces 13 101 11 [4,1,0,10,6,8,0,3,0,0,7,2] [] Required := by
  refine priced 33 [(2,p 0x1964c4a0a92730839441c834618830c2),(1,p 0x1964c4a0a92730839441c82c518828c2)] ?_
  decide +kernel

theorem step163473 : Forces 13 101 11 [4,1,0,0,6,8,10,3,0,0,7,2] [] Required := by
  refine priced 9999 [(196,p 0x1964c4a0624e292612929134618828c2),(392,p 0x1964c4a0524e252612929134618828c2),(1177,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step163474 : Forces 13 101 11 [4,1,0,0,6,8,0,3,10,0,7,2] [] Required := by
  refine priced 10003 [(526,p 0x19314918a41524e612728f2c518828c2),(527,p 0x19314918a41324e610728d2c518828c2)] ?_
  decide +kernel

theorem step250411 : Forces 13 101 12 [4,1,0,0,6,8,0,3,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step250412 : Forces 13 101 12 [4,1,11,0,6,8,0,3,0,10,7,2] [] Required := by
  refine priced 16 [(1,p 0x64c4a0992730839468c41862082902),(2,p 0x264a504473982908),(1,p 0x992940839c2108)] ?_
  decide +kernel

theorem step250413 : Forces 13 101 12 [4,1,0,11,6,8,0,3,0,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step250414 : Forces 13 101 12 [4,1,0,0,6,8,11,3,0,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step250415 : Forces 13 101 12 [4,1,0,0,6,8,0,3,11,10,7,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step163475 : Forces 13 101 11 [4,1,0,0,6,8,0,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step250411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250412⟩, step250413⟩, True.intro⟩, True.intro⟩, step250414⟩, True.intro⟩, step250415⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97564 : Forces 13 101 10 [4,1,0,0,6,8,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step163470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163471⟩, step163472⟩, True.intro⟩, True.intro⟩, step163473⟩, True.intro⟩, step163474⟩, step163475⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47613 : Forces 13 101 9 [4,1,0,0,6,8,0,3,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step97564
  decide +kernel

theorem step163476 : Forces 13 101 11 [4,1,0,0,6,0,8,3,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step163477 : Forces 13 101 11 [4,1,10,0,6,0,8,3,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step163478 : Forces 13 101 11 [4,1,0,10,6,0,8,3,0,0,7,2] [] Required := by
  refine priced 10001 [(556,p 0x1964c4a0524e4c831441882c518828c2),(555,p 0x1964a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step163479 : Forces 13 101 11 [4,1,0,0,6,10,8,3,0,0,7,2] [] Required := by
  refine priced 9999 [(196,p 0x1964c4a0624e292612929134618828c2),(392,p 0x1964c4a0524e252612929134618828c2),(1177,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step163480 : Forces 13 101 11 [4,1,0,0,6,0,8,3,10,0,7,2] [] Required := by
  refine priced 10000 [(333,p 0x19314918a40c51c992628f2c518828c2),(667,p 0x19314916a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step347331 : Forces 13 101 13 [4,1,0,0,6,0,8,3,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step347332 : Forces 13 101 13 [4,1,12,0,6,0,8,3,0,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step402990 : Forces 13 101 14 [4,1,0,12,6,0,8,3,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step402991 : Forces 13 101 14 [4,1,13,12,6,0,8,3,0,10,7,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step402992 : Forces 13 101 14 [4,1,0,12,6,13,8,3,0,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step402993 : Forces 13 101 14 [4,1,0,12,6,0,8,3,13,10,7,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step347333 : Forces 13 101 13 [4,1,0,12,6,0,8,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step402990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402991⟩, True.intro⟩, True.intro⟩, step402992⟩, True.intro⟩, True.intro⟩, step402993⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347334 : Forces 13 101 13 [4,1,0,0,6,12,8,3,0,10,7,2] [] Required := by
  refine priced 10003 [(667,p 0x32625029271293112c518828c2),(1333,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step347335 : Forces 13 101 13 [4,1,0,0,6,0,8,3,12,10,7,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step250416 : Forces 13 101 12 [4,1,0,0,6,0,8,3,0,10,7,2] [] Required := by
  refine splitGap ?_ step347331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347332⟩, step347333⟩, True.intro⟩, step347334⟩, True.intro⟩, True.intro⟩, step347335⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163481 : Forces 13 101 11 [4,1,0,0,6,0,8,3,0,10,7,2] [] Required := by
  refine advance 6 8 ?_ step250416
  decide +kernel

theorem step97565 : Forces 13 101 10 [4,1,0,0,6,0,8,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step163476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163477⟩, step163478⟩, True.intro⟩, step163479⟩, True.intro⟩, True.intro⟩, step163480⟩, step163481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47614 : Forces 13 101 9 [4,1,0,0,6,0,8,3,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step97565
  decide +kernel

theorem step47615 : Forces 13 101 9 [4,1,0,0,6,0,0,3,8,0,7,2] [] Required := by
  refine priced 10002 [(253,p 0x32629231482a992628f34618828c2),(506,p 0x32629231482a992628d2c518828c2),(254,p 0x326292314826990628d2c518828c2),(126,p 0x294a1e68c62891c318818c2),(127,p 0x318c)] ?_
  decide +kernel

theorem step163482 : Forces 13 101 11 [4,1,0,0,6,0,0,3,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step163483 : Forces 13 101 11 [4,1,10,0,6,0,0,3,0,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step163484 : Forces 13 101 11 [4,1,0,10,6,0,0,3,0,8,7,2] [] Required := by
  refine priced 20 [(1,p 0xc9894154c8314418834618828c2),(1,p 0xc98941344831439882c518828c2)] ?_
  decide +kernel

theorem step250417 : Forces 13 101 12 [4,1,0,0,6,10,0,3,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step250418 : Forces 13 101 12 [4,1,11,0,6,10,0,3,0,8,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step250419 : Forces 13 101 12 [4,1,0,11,6,10,0,3,0,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step347336 : Forces 13 101 13 [4,1,0,0,6,10,11,3,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step347337 : Forces 13 101 13 [4,1,12,0,6,10,11,3,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step402994 : Forces 13 101 14 [4,1,0,12,6,10,11,3,0,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step402995 : Forces 13 101 14 [4,1,13,12,6,10,11,3,0,8,7,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step402996 : Forces 13 101 14 [4,1,0,12,6,10,11,3,13,8,7,2] [] Required := by
  refine collision 4 8 8 12 30 ?_
  decide +kernel

theorem step347338 : Forces 13 101 13 [4,1,0,12,6,10,11,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step402994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402995⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402996⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347339 : Forces 13 101 13 [4,1,0,0,6,10,11,3,12,8,7,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step250420 : Forces 13 101 12 [4,1,0,0,6,10,11,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step347336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347337⟩, step347338⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347339⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250421 : Forces 13 101 12 [4,1,0,0,6,10,0,3,11,8,7,2] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step163485 : Forces 13 101 11 [4,1,0,0,6,10,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step250417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250418⟩, step250419⟩, True.intro⟩, True.intro⟩, step250420⟩, True.intro⟩, step250421⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250422 : Forces 13 101 12 [4,1,0,0,6,0,10,3,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step250423 : Forces 13 101 12 [4,1,11,0,6,0,10,3,0,8,7,2] [] Required := by
  refine priced 10000 [(769,p 0x64b4a0524e44831468a41852082902),(1539,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step250424 : Forces 13 101 12 [4,1,0,11,6,0,10,3,0,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step250425 : Forces 13 101 12 [4,1,0,0,6,11,10,3,0,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step250426 : Forces 13 101 12 [4,1,0,0,6,0,10,3,11,8,7,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step163486 : Forces 13 101 11 [4,1,0,0,6,0,10,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step250422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250423⟩, step250424⟩, True.intro⟩, step250425⟩, True.intro⟩, True.intro⟩, step250426⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163487 : Forces 13 101 11 [4,1,0,0,6,0,0,3,10,8,7,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step97566 : Forces 13 101 10 [4,1,0,0,6,0,0,3,0,8,7,2] [] Required := by
  refine splitGap ?_ step163482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163483⟩, step163484⟩, True.intro⟩, step163485⟩, step163486⟩, True.intro⟩, step163487⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47616 : Forces 13 101 9 [4,1,0,0,6,0,0,3,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step97566
  decide +kernel

theorem step20776 : Forces 13 101 8 [4,1,0,0,6,0,0,3,0,0,7,2] [] Required := by
  refine splitGap ?_ step47610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47611⟩, step47612⟩, True.intro⟩, step47613⟩, step47614⟩, True.intro⟩, step47615⟩, step47616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9260 : Forces 13 101 7 [4,1,0,0,6,0,0,3,0,0,0,2] [] Required := by
  refine splitGap ?_ step20769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20770⟩, step20771⟩, True.intro⟩, step20772⟩, step20773⟩, True.intro⟩, step20774⟩, step20775⟩, step20776⟩, True.intro⟩
  decide +kernel

end Pure13L101
