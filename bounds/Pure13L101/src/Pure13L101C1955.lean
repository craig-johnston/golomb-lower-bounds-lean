import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46709 : Forces 13 101 9 [3,1,0,0,6,0,7,5,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c990628f2c518828c2),(1,p 0xcb2c92940949c88e628d24418820c2),(1,p 0x6594c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step46710 : Forces 13 101 9 [3,1,8,0,6,0,7,5,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step46711 : Forces 13 101 9 [3,1,0,8,6,0,7,5,0,0,0,2] [] Required := by
  refine priced 9999 [(222,p 0x65964c4a05a4e4c831441882c518828c2),(222,p 0x65964b4a0524e44831441882c518828c2),(445,p 0x65964a4a0524e44831441882c518828c2),(222,p 0x65964a4a0524e44831439882c518828c2),(222,p 0x2e5294)] ?_
  decide +kernel

theorem step46712 : Forces 13 101 9 [3,1,0,0,6,8,7,5,0,0,0,2] [] Required := by
  refine priced 10007 [(137,p 0x65964c4a0624e312618929544818840c2),(99,p 0x65964c4a0624e2d2614929344818840c2),(137,p 0x65964c4a0624e2d261492933c718830c2),(1279,p 0xcb2992940b1c318818c2),(25,p 0x195494a42108),(162,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step46713 : Forces 13 101 9 [3,1,0,0,6,0,7,5,8,0,0,2] [] Required := by
  refine priced 10003 [(171,p 0x659314918a40c51c992628f2c518828c2),(684,p 0x659314916a40a51c992628f2c518828c2),(171,p 0x659314916a40a51c990628b2c518828c2),(85,p 0x64a52878c62891c318818c2),(171,p 0x3252941c318818c2)] ?_
  decide +kernel

theorem step95840 : Forces 13 101 10 [3,1,0,0,6,0,7,5,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step95841 : Forces 13 101 10 [3,1,9,0,6,0,7,5,0,8,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d464a4a0524e44831468a41852082902),(1,p 0x3262d454a4a04a4e44831458a41852082102),(3,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step95842 : Forces 13 101 10 [3,1,0,9,6,0,7,5,0,8,0,2] [] Required := by
  refine priced 9999 [(185,p 0x3262d464c4a05a4e4c831441882c518828c2),(185,p 0x3262d464c4a0524e44831441882c518828c2),(556,p 0x3262d464a4a0524e44831441882c518828c2),(185,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step95843 : Forces 13 101 10 [3,1,0,0,6,9,7,5,0,8,0,2] [] Required := by
  refine priced 10000 [(179,p 0x3262d464c4a0524e29261292913c718830c2),(178,p 0x3262d464c4a0524e292612929134618830c2),(1072,p 0x64c5a8a92940d1c318818c2),(714,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step95844 : Forces 13 101 10 [3,1,0,0,6,0,7,5,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step160503 : Forces 13 101 11 [3,1,0,0,6,0,7,5,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step160504 : Forces 13 101 11 [3,1,10,0,6,0,7,5,0,8,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step399804 : Forces 13 101 14 [3,1,0,10,6,0,7,5,0,8,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step399805 : Forces 13 101 14 [3,1,13,10,6,0,7,5,0,8,9,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step399806 : Forces 13 101 14 [3,1,0,10,6,13,7,5,0,8,9,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step399807 : Forces 13 101 14 [3,1,0,10,6,0,7,5,13,8,9,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step341112 : Forces 13 101 13 [3,1,0,10,6,0,7,5,0,8,9,2] [] Required := by
  refine splitGap ?_ step399804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399805⟩, True.intro⟩, True.intro⟩, step399806⟩, True.intro⟩, True.intro⟩, step399807⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245093 : Forces 13 101 12 [3,1,0,10,6,0,7,5,0,8,9,2] [] Required := by
  refine advance 6 8 ?_ step341112
  decide +kernel

theorem step160505 : Forces 13 101 11 [3,1,0,10,6,0,7,5,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step245093
  decide +kernel

theorem step160506 : Forces 13 101 11 [3,1,0,0,6,10,7,5,0,8,9,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step160507 : Forces 13 101 11 [3,1,0,0,6,0,7,5,10,8,9,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step95845 : Forces 13 101 10 [3,1,0,0,6,0,7,5,0,8,9,2] [] Required := by
  refine splitGap ?_ step160503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160504⟩, step160505⟩, True.intro⟩, step160506⟩, True.intro⟩, True.intro⟩, step160507⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46714 : Forces 13 101 9 [3,1,0,0,6,0,7,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step95840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95841⟩, step95842⟩, True.intro⟩, step95843⟩, True.intro⟩, True.intro⟩, step95844⟩, True.intro⟩, step95845⟩, True.intro⟩
  decide +kernel

theorem step95846 : Forces 13 101 10 [3,1,0,0,6,0,7,5,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step95847 : Forces 13 101 10 [3,1,9,0,6,0,7,5,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step245094 : Forces 13 101 12 [3,1,0,9,6,0,7,5,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step245095 : Forces 13 101 12 [3,1,11,9,6,0,7,5,0,0,8,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step245096 : Forces 13 101 12 [3,1,0,9,6,11,7,5,0,0,8,2] [] Required := by
  refine priced 9999 [(833,p 0x32c96940a49c4a4c2c518828c2),(278,p 0x195ca4a04a4e2c518828c2),(833,p 0x5294)] ?_
  decide +kernel

theorem step245097 : Forces 13 101 12 [3,1,0,9,6,0,7,5,11,0,8,2] [] Required := by
  refine priced 10000 [(135,p 0xc98a48c520528e4c9314418834618828c2),(676,p 0xc98a48c520528e4c831439882c518828c2),(270,p 0x64c524529044831439882c518828c2)] ?_
  decide +kernel

theorem step399808 : Forces 13 101 14 [3,1,0,9,6,0,7,5,0,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step399809 : Forces 13 101 14 [3,1,13,9,6,0,7,5,0,11,8,2] [] Required := by
  refine priced 10003 [(571,p 0x64c4a0524e4483143188),(858,p 0x54a4a04a4e4483143188)] ?_
  decide +kernel

theorem step399810 : Forces 13 101 14 [3,1,0,9,6,13,7,5,0,11,8,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step399811 : Forces 13 101 14 [3,1,0,9,6,0,7,5,13,11,8,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step341113 : Forces 13 101 13 [3,1,0,9,6,0,7,5,0,11,8,2] [] Required := by
  refine splitGap ?_ step399808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399809⟩, True.intro⟩, True.intro⟩, step399810⟩, True.intro⟩, True.intro⟩, step399811⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step245098 : Forces 13 101 12 [3,1,0,9,6,0,7,5,0,11,8,2] [] Required := by
  refine advance 6 8 ?_ step341113
  decide +kernel

theorem step160508 : Forces 13 101 11 [3,1,0,9,6,0,7,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step245094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245095⟩, True.intro⟩, True.intro⟩, step245096⟩, True.intro⟩, True.intro⟩, step245097⟩, step245098⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95848 : Forces 13 101 10 [3,1,0,9,6,0,7,5,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step160508
  decide +kernel

theorem step95849 : Forces 13 101 10 [3,1,0,0,6,9,7,5,0,0,8,2] [] Required := by
  refine priced 10002 [(244,p 0x1964c4a0624e312614929344818838c2),(244,p 0x1964c4a0524e25261292912c518828c2),(1219,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step95850 : Forces 13 101 10 [3,1,0,0,6,0,7,5,9,0,8,2] [] Required := by
  refine priced 20 [(2,p 0x19314918a40a51c992628f2c518828c2),(1,p 0xe18c4)] ?_
  decide +kernel

theorem step245099 : Forces 13 101 12 [3,1,0,0,6,0,7,5,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step245100 : Forces 13 101 12 [3,1,11,0,6,0,7,5,0,9,8,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step245101 : Forces 13 101 12 [3,1,0,11,6,0,7,5,0,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step245102 : Forces 13 101 12 [3,1,0,0,6,11,7,5,0,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step245103 : Forces 13 101 12 [3,1,0,0,6,0,7,5,11,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step160509 : Forces 13 101 11 [3,1,0,0,6,0,7,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step245099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245100⟩, step245101⟩, True.intro⟩, step245102⟩, True.intro⟩, True.intro⟩, step245103⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95851 : Forces 13 101 10 [3,1,0,0,6,0,7,5,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step160509
  decide +kernel

theorem step46715 : Forces 13 101 9 [3,1,0,0,6,0,7,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step95846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95847⟩, step95848⟩, True.intro⟩, step95849⟩, True.intro⟩, True.intro⟩, step95850⟩, step95851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20415 : Forces 13 101 8 [3,1,0,0,6,0,7,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step46709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46710⟩, step46711⟩, True.intro⟩, step46712⟩, True.intro⟩, True.intro⟩, step46713⟩, step46714⟩, step46715⟩, True.intro⟩
  decide +kernel

theorem step20416 : Forces 13 101 8 [3,1,0,0,6,0,0,5,7,0,0,2] [] Required := by
  refine priced 10000 [(270,p 0xcb2629231482a992628f34618830c2),(451,p 0xcb2629231482a992628d2c518828c2),(270,p 0xcb2629231482a990628d2c518828c2),(90,p 0x64a52879a318a1c318818c2),(90,p 0xb5ac318c)] ?_
  decide +kernel

theorem step46716 : Forces 13 101 9 [3,1,0,0,6,0,0,5,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312826990628f2c518828c2),(1,p 0xc98b51925282688e628d24418820c2),(1,p 0xc98b51325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step160510 : Forces 13 101 11 [3,1,8,0,6,0,0,5,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step160511 : Forces 13 101 11 [3,1,8,10,6,0,0,5,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step245104 : Forces 13 101 12 [3,1,8,0,6,10,0,5,0,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step245105 : Forces 13 101 12 [3,1,8,11,6,10,0,5,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step245106 : Forces 13 101 12 [3,1,8,0,6,10,11,5,0,7,0,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step245107 : Forces 13 101 12 [3,1,8,0,6,10,0,5,11,7,0,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step430503 : Forces 13 101 15 [3,1,8,0,6,10,0,5,0,7,11,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step430504 : Forces 13 101 15 [3,1,8,14,6,10,0,5,0,7,11,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step443747 : Forces 13 101 16 [3,1,8,0,6,10,14,5,0,7,11,2] [15] Required := by
  refine priced 18 [(1,p 0x19312812938949878a41852082902),(1,p 0xc92940949c68841842082102),(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step443748 : Forces 13 101 16 [3,1,8,15,6,10,14,5,0,7,11,2] [] Required := by
  refine collision 2 5 5 8 29 ?_
  decide +kernel

theorem step443749 : Forces 13 101 16 [3,1,8,0,6,10,14,5,15,7,11,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step430505 : Forces 13 101 15 [3,1,8,0,6,10,14,5,0,7,11,2] [] Required := by
  refine splitGap ?_ step443747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443748⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443749⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step430506 : Forces 13 101 15 [3,1,8,0,6,10,0,5,14,7,11,2] [] Required := by
  refine priced 11 [(1,p 0xa90730839468c41862082902)] ?_
  decide +kernel

theorem step399812 : Forces 13 101 14 [3,1,8,0,6,10,0,5,0,7,11,2] [] Required := by
  refine splitGap ?_ step430503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step430504⟩, True.intro⟩, True.intro⟩, step430505⟩, True.intro⟩, step430506⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step341114 : Forces 13 101 13 [3,1,8,0,6,10,0,5,0,7,11,2] [] Required := by
  refine advance 10 12 ?_ step399812
  decide +kernel

theorem step245108 : Forces 13 101 12 [3,1,8,0,6,10,0,5,0,7,11,2] [] Required := by
  refine advance 0 3 ?_ step341114
  decide +kernel

theorem step160512 : Forces 13 101 11 [3,1,8,0,6,10,0,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step245104 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step245105⟩, True.intro⟩, True.intro⟩, step245106⟩, True.intro⟩, step245107⟩, True.intro⟩, step245108⟩, True.intro⟩
  decide +kernel

theorem step160513 : Forces 13 101 11 [3,1,8,0,6,0,10,5,0,7,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d464b4a0524e44831468a41852082902),(2,p 0xb5ac318c)] ?_
  decide +kernel

theorem step160514 : Forces 13 101 11 [3,1,8,0,6,0,0,5,10,7,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d4316918b4154c831468a41852082902)] ?_
  decide +kernel

theorem step160515 : Forces 13 101 11 [3,1,8,0,6,0,0,5,0,7,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step95852 : Forces 13 101 10 [3,1,8,0,6,0,0,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step160510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step160511⟩, True.intro⟩, step160512⟩, step160513⟩, True.intro⟩, step160514⟩, True.intro⟩, step160515⟩, True.intro⟩
  decide +kernel

theorem step46717 : Forces 13 101 9 [3,1,8,0,6,0,0,5,0,7,0,2] [] Required := by
  refine advance 1 3 ?_ step95852
  decide +kernel

theorem step46718 : Forces 13 101 9 [3,1,0,8,6,0,0,5,0,7,0,2] [] Required := by
  refine priced 9997 [(476,p 0x64c5a8c9894154c8314418834618830c2),(476,p 0x64c5a8c98941544831439882c518828c2),(477,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step95853 : Forces 13 101 10 [3,1,0,0,6,8,0,5,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step245109 : Forces 13 101 12 [3,1,9,0,6,8,0,5,0,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step245110 : Forces 13 101 12 [3,1,9,11,6,8,0,5,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step341115 : Forces 13 101 13 [3,1,9,0,6,8,11,5,0,7,0,2] [12] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step341116 : Forces 13 101 13 [3,1,9,12,6,8,11,5,0,7,0,2] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step341117 : Forces 13 101 13 [3,1,9,0,6,8,11,5,12,7,0,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step341118 : Forces 13 101 13 [3,1,9,0,6,8,11,5,0,7,12,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step245111 : Forces 13 101 12 [3,1,9,0,6,8,11,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step341115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step341116⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step341117⟩, True.intro⟩, step341118⟩, True.intro⟩
  decide +kernel

theorem step245112 : Forces 13 101 12 [3,1,9,0,6,8,0,5,11,7,0,2] [] Required := by
  refine priced 10003 [(741,p 0x19316a18b48c5a0a92730839468c41862083102),(1111,p 0x325ad44473982108)] ?_
  decide +kernel

theorem step245113 : Forces 13 101 12 [3,1,9,0,6,8,0,5,0,7,11,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step160516 : Forces 13 101 11 [3,1,9,0,6,8,0,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step245109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step245110⟩, True.intro⟩, True.intro⟩, step245111⟩, True.intro⟩, step245112⟩, True.intro⟩, step245113⟩, True.intro⟩
  decide +kernel

theorem step95854 : Forces 13 101 10 [3,1,9,0,6,8,0,5,0,7,0,2] [] Required := by
  refine advance 1 3 ?_ step160516
  decide +kernel

theorem step95855 : Forces 13 101 10 [3,1,0,9,6,8,0,5,0,7,0,2] [] Required := by
  refine priced 9997 [(476,p 0x3262d464c4a0a92730839441c834618830c2),(476,p 0x3262d464c4a0992730839439c82c518828c2),(477,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step95856 : Forces 13 101 10 [3,1,0,0,6,8,9,5,0,7,0,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step95857 : Forces 13 101 10 [3,1,0,0,6,8,0,5,9,7,0,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step160517 : Forces 13 101 11 [3,1,0,0,6,8,0,5,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step160518 : Forces 13 101 11 [3,1,10,0,6,8,0,5,0,7,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step160519 : Forces 13 101 11 [3,1,0,10,6,8,0,5,0,7,9,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step160520 : Forces 13 101 11 [3,1,0,0,6,8,10,5,0,7,9,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step160521 : Forces 13 101 11 [3,1,0,0,6,8,0,5,10,7,9,2] [] Required := by
  refine priced 8 [(1,p 0x1324e610728d2c518820c2)] ?_
  decide +kernel

theorem step95858 : Forces 13 101 10 [3,1,0,0,6,8,0,5,0,7,9,2] [] Required := by
  refine splitGap ?_ step160517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160518⟩, step160519⟩, True.intro⟩, True.intro⟩, step160520⟩, True.intro⟩, step160521⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46719 : Forces 13 101 9 [3,1,0,0,6,8,0,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step95853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95854⟩, step95855⟩, True.intro⟩, True.intro⟩, step95856⟩, True.intro⟩, step95857⟩, True.intro⟩, step95858⟩, True.intro⟩
  decide +kernel

theorem step95859 : Forces 13 101 10 [3,1,0,0,6,0,8,5,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step95860 : Forces 13 101 10 [3,1,9,0,6,0,8,5,0,7,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step95861 : Forces 13 101 10 [3,1,0,9,6,0,8,5,0,7,0,2] [] Required := by
  refine priced 9999 [(185,p 0x3262d464c4a05a4e4c831441882c518828c2),(185,p 0x3262d464c4a0524e44831441882c518828c2),(556,p 0x3262d464a4a0524e44831441882c518828c2),(185,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step95862 : Forces 13 101 10 [3,1,0,0,6,9,8,5,0,7,0,2] [] Required := by
  refine priced 10006 [(417,p 0x3262d464c4a0624e292612929134618830c2),(139,p 0x19316a326250292712931134618830c2),(1111,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step95863 : Forces 13 101 10 [3,1,0,0,6,0,8,5,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step160522 : Forces 13 101 11 [3,1,0,0,6,0,8,5,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step160523 : Forces 13 101 11 [3,1,10,0,6,0,8,5,0,7,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step160524 : Forces 13 101 11 [3,1,0,10,6,0,8,5,0,7,9,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step160525 : Forces 13 101 11 [3,1,0,0,6,10,8,5,0,7,9,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step160526 : Forces 13 101 11 [3,1,0,0,6,0,8,5,10,7,9,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step95864 : Forces 13 101 10 [3,1,0,0,6,0,8,5,0,7,9,2] [] Required := by
  refine splitGap ?_ step160522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step160523⟩, step160524⟩, True.intro⟩, step160525⟩, True.intro⟩, True.intro⟩, step160526⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46720 : Forces 13 101 9 [3,1,0,0,6,0,8,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step95859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95860⟩, step95861⟩, True.intro⟩, step95862⟩, True.intro⟩, True.intro⟩, step95863⟩, True.intro⟩, step95864⟩, True.intro⟩
  decide +kernel

theorem step46721 : Forces 13 101 9 [3,1,0,0,6,0,0,5,8,7,0,2] [] Required := by
  refine priced 10000 [(833,p 0x64c5a862d2316826990628f2c518828c2),(834,p 0x19316a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step95865 : Forces 13 101 10 [3,1,0,0,6,0,0,5,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step95866 : Forces 13 101 10 [3,1,9,0,6,0,0,5,0,7,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step95867 : Forces 13 101 10 [3,1,0,9,6,0,0,5,0,7,8,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step95868 : Forces 13 101 10 [3,1,0,0,6,9,0,5,0,7,8,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step245114 : Forces 13 101 12 [3,1,0,0,6,0,9,5,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step245115 : Forces 13 101 12 [3,1,11,0,6,0,9,5,0,7,8,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step245116 : Forces 13 101 12 [3,1,0,11,6,0,9,5,0,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step245117 : Forces 13 101 12 [3,1,0,0,6,11,9,5,0,7,8,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step245118 : Forces 13 101 12 [3,1,0,0,6,0,9,5,11,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step160527 : Forces 13 101 11 [3,1,0,0,6,0,9,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step245114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step245115⟩, step245116⟩, True.intro⟩, step245117⟩, True.intro⟩, True.intro⟩, step245118⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95869 : Forces 13 101 10 [3,1,0,0,6,0,9,5,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step160527
  decide +kernel

theorem step95870 : Forces 13 101 10 [3,1,0,0,6,0,0,5,9,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step46722 : Forces 13 101 9 [3,1,0,0,6,0,0,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step95865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95866⟩, step95867⟩, True.intro⟩, step95868⟩, step95869⟩, True.intro⟩, step95870⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20417 : Forces 13 101 8 [3,1,0,0,6,0,0,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step46716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46717⟩, step46718⟩, True.intro⟩, step46719⟩, step46720⟩, True.intro⟩, step46721⟩, True.intro⟩, step46722⟩, True.intro⟩
  decide +kernel

end Pure13L101
