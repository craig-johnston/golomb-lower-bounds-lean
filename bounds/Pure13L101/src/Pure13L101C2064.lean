import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step97659 : Forces 13 101 10 [4,1,0,0,7,0,0,3,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step97660 : Forces 13 101 10 [4,1,9,0,7,0,0,3,0,0,6,2] [] Required := by
  refine priced 25 [(1,p 0x32c98941344831468a41852082902),(2,p 0x194c94a089e318a2c420c2104),(2,p 0x3299294113463142908),(4,p 0x2a99294113463142108)] ?_
  decide +kernel

theorem step163572 : Forces 13 101 11 [4,1,0,9,7,0,0,3,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step163573 : Forces 13 101 11 [4,1,10,9,7,0,0,3,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step163574 : Forces 13 101 11 [4,1,0,9,7,10,0,3,0,0,6,2] [] Required := by
  refine priced 33 [(2,p 0x1964c4a0a92730839441c834618830c2),(1,p 0x1964c4a0a92730839441c82c518828c2)] ?_
  decide +kernel

theorem step250570 : Forces 13 101 12 [4,1,0,9,7,0,10,3,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step250571 : Forces 13 101 12 [4,1,11,9,7,0,10,3,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step250572 : Forces 13 101 12 [4,1,0,9,7,11,10,3,0,0,6,2] [] Required := by
  refine priced 11 [(1,p 0x32c98940a49c4a4c34618828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step250573 : Forces 13 101 12 [4,1,0,9,7,0,10,3,11,0,6,2] [] Required := by
  refine priced 20 [(2,p 0xc98a48c520528e4c831439882c518828c2),(1,p 0x18c60e18c4),(1,p 0x318c)] ?_
  decide +kernel

theorem step347443 : Forces 13 101 13 [4,1,0,9,7,0,10,3,0,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step347444 : Forces 13 101 13 [4,1,12,9,7,0,10,3,0,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step347445 : Forces 13 101 13 [4,1,0,9,7,12,10,3,0,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step347446 : Forces 13 101 13 [4,1,0,9,7,0,10,3,12,11,6,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step250574 : Forces 13 101 12 [4,1,0,9,7,0,10,3,0,11,6,2] [] Required := by
  refine splitGap ?_ step347443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347444⟩, True.intro⟩, True.intro⟩, step347445⟩, True.intro⟩, True.intro⟩, step347446⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163575 : Forces 13 101 11 [4,1,0,9,7,0,10,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step250570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250571⟩, True.intro⟩, True.intro⟩, step250572⟩, True.intro⟩, True.intro⟩, step250573⟩, step250574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163576 : Forces 13 101 11 [4,1,0,9,7,0,0,3,10,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step163577 : Forces 13 101 11 [4,1,0,9,7,0,0,3,0,10,6,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step97661 : Forces 13 101 10 [4,1,0,9,7,0,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step163572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163573⟩, True.intro⟩, True.intro⟩, step163574⟩, step163575⟩, True.intro⟩, step163576⟩, step163577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163578 : Forces 13 101 11 [4,1,0,0,7,9,0,3,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step347447 : Forces 13 101 13 [4,1,10,0,7,9,0,3,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step347448 : Forces 13 101 13 [4,1,10,12,7,9,0,3,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step347449 : Forces 13 101 13 [4,1,10,0,7,9,12,3,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step347450 : Forces 13 101 13 [4,1,10,0,7,9,0,3,12,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step347451 : Forces 13 101 13 [4,1,10,0,7,9,0,3,0,12,6,2] [] Required := by
  refine priced 2 [(1,p 0x992940839c2908)] ?_
  decide +kernel

theorem step250575 : Forces 13 101 12 [4,1,10,0,7,9,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step347447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step347448⟩, True.intro⟩, True.intro⟩, step347449⟩, True.intro⟩, step347450⟩, step347451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163579 : Forces 13 101 11 [4,1,10,0,7,9,0,3,0,0,6,2] [] Required := by
  refine advance 1 3 ?_ step250575
  decide +kernel

theorem step163580 : Forces 13 101 11 [4,1,0,10,7,9,0,3,0,0,6,2] [] Required := by
  refine priced 11 [(1,p 0x1964c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step250576 : Forces 13 101 12 [4,1,0,0,7,9,10,3,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step250577 : Forces 13 101 12 [4,1,11,0,7,9,10,3,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step250578 : Forces 13 101 12 [4,1,0,11,7,9,10,3,0,0,6,2] [] Required := by
  refine priced 11 [(1,p 0x32c98940a49c4a4c34618828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step250579 : Forces 13 101 12 [4,1,0,0,7,9,10,3,11,0,6,2] [] Required := by
  refine priced 9997 [(120,p 0x64c5246290314714a31134618828c2),(362,p 0x326292314814a39134618828c2),(120,p 0x326292314814a3912c518828c2),(1205,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step250580 : Forces 13 101 12 [4,1,0,0,7,9,10,3,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step163581 : Forces 13 101 11 [4,1,0,0,7,9,10,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step250576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250577⟩, step250578⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250579⟩, step250580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163582 : Forces 13 101 11 [4,1,0,0,7,9,0,3,10,0,6,2] [] Required := by
  refine priced 10002 [(227,p 0x19314918a41524e612728f34618828c2),(455,p 0x19314918a41524e612728d2c518828c2),(341,p 0x19314918a41324e610728d2c518828c2),(113,p 0x294a1073891c318818c2)] ?_
  decide +kernel

theorem step163583 : Forces 13 101 11 [4,1,0,0,7,9,0,3,0,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step97662 : Forces 13 101 10 [4,1,0,0,7,9,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step163578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163579⟩, step163580⟩, True.intro⟩, True.intro⟩, step163581⟩, True.intro⟩, step163582⟩, step163583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163584 : Forces 13 101 11 [4,1,0,0,7,0,9,3,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step163585 : Forces 13 101 11 [4,1,10,0,7,0,9,3,0,0,6,2] [] Required := by
  refine priced 2 [(1,p 0x2a99294063182108),(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step250581 : Forces 13 101 12 [4,1,0,10,7,0,9,3,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step250582 : Forces 13 101 12 [4,1,11,10,7,0,9,3,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step250583 : Forces 13 101 12 [4,1,0,10,7,11,9,3,0,0,6,2] [] Required := by
  refine priced 11 [(1,p 0x32c98940a49c4a4c34618828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step250584 : Forces 13 101 12 [4,1,0,10,7,0,9,3,11,0,6,2] [] Required := by
  refine priced 20 [(2,p 0xc98a48c520528e4c831439882c518828c2),(1,p 0x18c60e18c4),(1,p 0x318c)] ?_
  decide +kernel

theorem step250585 : Forces 13 101 12 [4,1,0,10,7,0,9,3,0,11,6,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step163586 : Forces 13 101 11 [4,1,0,10,7,0,9,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step250581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250582⟩, True.intro⟩, True.intro⟩, step250583⟩, True.intro⟩, True.intro⟩, step250584⟩, step250585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250586 : Forces 13 101 12 [4,1,0,0,7,10,9,3,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step250587 : Forces 13 101 12 [4,1,11,0,7,10,9,3,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step250588 : Forces 13 101 12 [4,1,0,11,7,10,9,3,0,0,6,2] [] Required := by
  refine priced 11 [(1,p 0x32c98940a49c4a4c34618828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step250589 : Forces 13 101 12 [4,1,0,0,7,10,9,3,11,0,6,2] [] Required := by
  refine priced 9997 [(120,p 0x64c5246290314714a31134618828c2),(362,p 0x326292314814a39134618828c2),(120,p 0x326292314814a3912c518828c2),(1205,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step250590 : Forces 13 101 12 [4,1,0,0,7,10,9,3,0,11,6,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step163587 : Forces 13 101 11 [4,1,0,0,7,10,9,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step250586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250587⟩, step250588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250589⟩, step250590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163588 : Forces 13 101 11 [4,1,0,0,7,0,9,3,10,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x19314918a40a51c992628f2c518828c2),(1,p 0x19314918a40a51c992628d2c518828c2),(1,p 0x631848e18c4)] ?_
  decide +kernel

theorem step250591 : Forces 13 101 12 [4,1,0,0,7,0,9,3,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step250592 : Forces 13 101 12 [4,1,11,0,7,0,9,3,0,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step250593 : Forces 13 101 12 [4,1,0,11,7,0,9,3,0,10,6,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step250594 : Forces 13 101 12 [4,1,0,0,7,11,9,3,0,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step250595 : Forces 13 101 12 [4,1,0,0,7,0,9,3,11,10,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step163589 : Forces 13 101 11 [4,1,0,0,7,0,9,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step250591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250592⟩, step250593⟩, True.intro⟩, step250594⟩, True.intro⟩, True.intro⟩, step250595⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97663 : Forces 13 101 10 [4,1,0,0,7,0,9,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step163584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163585⟩, step163586⟩, True.intro⟩, step163587⟩, True.intro⟩, True.intro⟩, step163588⟩, step163589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97664 : Forces 13 101 10 [4,1,0,0,7,0,0,3,9,0,6,2] [] Required := by
  refine priced 40 [(1,p 0x32629231482a992628f34618828c2),(1,p 0x32629231482a992628f2c518828c2),(1,p 0x32629231482a992628d2c518828c2),(1,p 0x326292314826990628d2c518828c2),(1,p 0x529418c60e18c4)] ?_
  decide +kernel

theorem step163590 : Forces 13 101 11 [4,1,0,0,7,0,0,3,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step163591 : Forces 13 101 11 [4,1,10,0,7,0,0,3,0,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step163592 : Forces 13 101 11 [4,1,0,10,7,0,0,3,0,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step163593 : Forces 13 101 11 [4,1,0,0,7,10,0,3,0,9,6,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step250596 : Forces 13 101 12 [4,1,0,0,7,0,10,3,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step250597 : Forces 13 101 12 [4,1,11,0,7,0,10,3,0,9,6,2] [] Required := by
  refine priced 10000 [(769,p 0x64b4a0524e44831468a41852082902),(1539,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step347452 : Forces 13 101 13 [4,1,0,11,7,0,10,3,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step347453 : Forces 13 101 13 [4,1,12,11,7,0,10,3,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step431674 : Forces 13 101 15 [4,1,0,11,7,12,10,3,0,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431675 : Forces 13 101 15 [4,1,14,11,7,12,10,3,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step431676 : Forces 13 101 15 [4,1,0,11,7,12,10,3,14,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step403026 : Forces 13 101 14 [4,1,0,11,7,12,10,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step431674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431675⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431676⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347454 : Forces 13 101 13 [4,1,0,11,7,12,10,3,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step403026
  decide +kernel

theorem step347455 : Forces 13 101 13 [4,1,0,11,7,0,10,3,12,9,6,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step250598 : Forces 13 101 12 [4,1,0,11,7,0,10,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step347452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347453⟩, True.intro⟩, True.intro⟩, step347454⟩, True.intro⟩, True.intro⟩, step347455⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347456 : Forces 13 101 13 [4,1,0,0,7,11,10,3,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step347457 : Forces 13 101 13 [4,1,12,0,7,11,10,3,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step431677 : Forces 13 101 15 [4,1,0,12,7,11,10,3,0,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step431678 : Forces 13 101 15 [4,1,14,12,7,11,10,3,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step431679 : Forces 13 101 15 [4,1,0,12,7,11,10,3,14,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step403027 : Forces 13 101 14 [4,1,0,12,7,11,10,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step431677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431678⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431679⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347458 : Forces 13 101 13 [4,1,0,12,7,11,10,3,0,9,6,2] [] Required := by
  refine advance 6 8 ?_ step403027
  decide +kernel

theorem step347459 : Forces 13 101 13 [4,1,0,0,7,11,10,3,12,9,6,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step250599 : Forces 13 101 12 [4,1,0,0,7,11,10,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step347456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347457⟩, step347458⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347459⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250600 : Forces 13 101 12 [4,1,0,0,7,0,10,3,11,9,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step163594 : Forces 13 101 11 [4,1,0,0,7,0,10,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step250596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250597⟩, step250598⟩, True.intro⟩, step250599⟩, True.intro⟩, True.intro⟩, step250600⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163595 : Forces 13 101 11 [4,1,0,0,7,0,0,3,10,9,6,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step97665 : Forces 13 101 10 [4,1,0,0,7,0,0,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step163590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163591⟩, step163592⟩, True.intro⟩, step163593⟩, step163594⟩, True.intro⟩, step163595⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47695 : Forces 13 101 9 [4,1,0,0,7,0,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step97659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97660⟩, step97661⟩, True.intro⟩, step97662⟩, step97663⟩, True.intro⟩, step97664⟩, step97665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20804 : Forces 13 101 8 [4,1,0,0,7,0,0,3,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step47695
  decide +kernel

theorem step97666 : Forces 13 101 10 [4,1,0,0,0,7,0,3,0,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step250601 : Forces 13 101 12 [4,1,9,0,0,7,0,3,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step250602 : Forces 13 101 12 [4,1,9,11,0,7,0,3,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step347460 : Forces 13 101 13 [4,1,9,0,11,7,0,3,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step347461 : Forces 13 101 13 [4,1,9,12,11,7,0,3,0,0,6,2] [] Required := by
  refine priced 10000 [(411,p 0xcb2625054939841ca),(222,p 0xcb262504c939841ca),(126,p 0xcb25a504c839841ca),(159,p 0xcae52504c839841ca),(601,p 0x65325282241cc),(32,p 0x194c94a041ce),(31,p 0x5494a441ce)] ?_
  decide +kernel

theorem step347462 : Forces 13 101 13 [4,1,9,0,11,7,12,3,0,0,6,2] [] Required := by
  refine priced 8 [(1,p 0xca64a502c420c2104),(1,p 0x194c94a02908),(2,p 0x154c94a02108)] ?_
  decide +kernel

theorem step347463 : Forces 13 101 13 [4,1,9,0,11,7,0,3,12,0,6,2] [] Required := by
  refine priced 9998 [(714,p 0xc98a48c520992730839468c41862082902),(1429,p 0x16a50839c2108),(714,p 0x14a50839c2108)] ?_
  decide +kernel

theorem step347464 : Forces 13 101 13 [4,1,9,0,11,7,0,3,0,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step250603 : Forces 13 101 12 [4,1,9,0,11,7,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step347460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step347461⟩, True.intro⟩, True.intro⟩, step347462⟩, True.intro⟩, step347463⟩, step347464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250604 : Forces 13 101 12 [4,1,9,0,0,7,11,3,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step250605 : Forces 13 101 12 [4,1,9,0,0,7,0,3,11,0,6,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step250606 : Forces 13 101 12 [4,1,9,0,0,7,0,3,0,11,6,2] [] Required := by
  refine priced 10002 [(327,p 0xc98941324e62268c41862082902),(65,p 0xc96941320e61a58841842082102),(850,p 0xa92941120e61a58841842082102),(1830,p 0x264a5020e71a2108)] ?_
  decide +kernel

theorem step163596 : Forces 13 101 11 [4,1,9,0,0,7,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step250601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step250602⟩, step250603⟩, True.intro⟩, step250604⟩, True.intro⟩, step250605⟩, step250606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97667 : Forces 13 101 10 [4,1,9,0,0,7,0,3,0,0,6,2] [] Required := by
  refine advance 1 3 ?_ step163596
  decide +kernel

theorem step163597 : Forces 13 101 11 [4,1,0,9,0,7,0,3,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step163598 : Forces 13 101 11 [4,1,10,9,0,7,0,3,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step250607 : Forces 13 101 12 [4,1,0,9,10,7,0,3,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step250608 : Forces 13 101 12 [4,1,11,9,10,7,0,3,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step250609 : Forces 13 101 12 [4,1,0,9,10,7,11,3,0,0,6,2] [] Required := by
  refine priced 11 [(1,p 0x32c98940a49c4a4c34618828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step250610 : Forces 13 101 12 [4,1,0,9,10,7,0,3,11,0,6,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520a92730839439c834618828c2),(1,p 0xc98a48c520a92730839439c82c518828c2)] ?_
  decide +kernel

theorem step250611 : Forces 13 101 12 [4,1,0,9,10,7,0,3,0,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step163599 : Forces 13 101 11 [4,1,0,9,10,7,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step250607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250608⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250609⟩, True.intro⟩, step250610⟩, step250611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250612 : Forces 13 101 12 [4,1,0,9,0,7,10,3,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step250613 : Forces 13 101 12 [4,1,11,9,0,7,10,3,0,0,6,2] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step250614 : Forces 13 101 12 [4,1,0,9,11,7,10,3,0,0,6,2] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step347465 : Forces 13 101 13 [4,1,0,9,0,7,10,3,11,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step347466 : Forces 13 101 13 [4,1,12,9,0,7,10,3,11,0,6,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step347467 : Forces 13 101 13 [4,1,0,9,12,7,10,3,11,0,6,2] [] Required := by
  refine priced 10001 [(755,p 0x19314918a40a51c528c34618828c2),(188,p 0x64c524529024418818c2),(378,p 0x294a0e18c4)] ?_
  decide +kernel

theorem step347468 : Forces 13 101 13 [4,1,0,9,0,7,10,3,11,12,6,2] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step250615 : Forces 13 101 12 [4,1,0,9,0,7,10,3,11,0,6,2] [] Required := by
  refine splitGap ?_ step347465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347466⟩, True.intro⟩, step347467⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250616 : Forces 13 101 12 [4,1,0,9,0,7,10,3,0,11,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step163600 : Forces 13 101 11 [4,1,0,9,0,7,10,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step250612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250613⟩, True.intro⟩, step250614⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250615⟩, step250616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250617 : Forces 13 101 12 [4,1,0,9,0,7,0,3,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step250618 : Forces 13 101 12 [4,1,11,9,0,7,0,3,10,0,6,2] [] Required := by
  refine priced 10004 [(556,p 0xc98a48c520992731118a40c51862882942),(555,p 0x19294914a41320e61a3148),(556,p 0xc94a49320e61a2948)] ?_
  decide +kernel

theorem step250619 : Forces 13 101 12 [4,1,0,9,11,7,0,3,10,0,6,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520a92730839439c834618828c2),(1,p 0xc98a48c520a92730839439c82c518828c2)] ?_
  decide +kernel

theorem step347469 : Forces 13 101 13 [4,1,0,9,0,7,11,3,10,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step347470 : Forces 13 101 13 [4,1,12,9,0,7,11,3,10,0,6,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step347471 : Forces 13 101 13 [4,1,0,9,12,7,11,3,10,0,6,2] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step347472 : Forces 13 101 13 [4,1,0,9,0,7,11,3,10,12,6,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step250620 : Forces 13 101 12 [4,1,0,9,0,7,11,3,10,0,6,2] [] Required := by
  refine splitGap ?_ step347469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347470⟩, True.intro⟩, step347471⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250621 : Forces 13 101 12 [4,1,0,9,0,7,0,3,10,11,6,2] [] Required := by
  refine priced 10000 [(435,p 0x1524e622414834618828c2),(869,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step163601 : Forces 13 101 11 [4,1,0,9,0,7,0,3,10,0,6,2] [] Required := by
  refine splitGap ?_ step250617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250618⟩, True.intro⟩, step250619⟩, True.intro⟩, step250620⟩, True.intro⟩, True.intro⟩, step250621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250622 : Forces 13 101 12 [4,1,0,9,0,7,0,3,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step250623 : Forces 13 101 12 [4,1,11,9,0,7,0,3,0,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step250624 : Forces 13 101 12 [4,1,0,9,11,7,0,3,0,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step250625 : Forces 13 101 12 [4,1,0,9,0,7,11,3,0,10,6,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step250626 : Forces 13 101 12 [4,1,0,9,0,7,0,3,11,10,6,2] [] Required := by
  refine priced 10000 [(435,p 0x1524e622414834618828c2),(869,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step163602 : Forces 13 101 11 [4,1,0,9,0,7,0,3,0,10,6,2] [] Required := by
  refine splitGap ?_ step250622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250623⟩, True.intro⟩, step250624⟩, True.intro⟩, step250625⟩, True.intro⟩, step250626⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97668 : Forces 13 101 10 [4,1,0,9,0,7,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step163597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163598⟩, True.intro⟩, step163599⟩, True.intro⟩, step163600⟩, True.intro⟩, step163601⟩, step163602⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163603 : Forces 13 101 11 [4,1,0,0,9,7,0,3,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step347473 : Forces 13 101 13 [4,1,10,0,9,7,0,3,0,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step347474 : Forces 13 101 13 [4,1,10,12,9,7,0,3,0,0,6,2] [] Required := by
  refine priced 10000 [(411,p 0xcb2625054939841ca),(222,p 0xcb262504c939841ca),(126,p 0xcb25a504c839841ca),(159,p 0xcae52504c839841ca),(601,p 0x65325282241cc),(32,p 0x194c94a041ce),(31,p 0x5494a441ce)] ?_
  decide +kernel

theorem step347475 : Forces 13 101 13 [4,1,10,0,9,7,12,3,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step347476 : Forces 13 101 13 [4,1,10,0,9,7,0,3,12,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step403028 : Forces 13 101 14 [4,1,10,0,9,7,0,3,0,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step403029 : Forces 13 101 14 [4,1,10,13,9,7,0,3,0,12,6,2] [] Required := by
  refine priced 10000 [(769,p 0x3262504c839841ca),(1539,p 0x1325282239cc)] ?_
  decide +kernel

theorem step403030 : Forces 13 101 14 [4,1,10,0,9,7,13,3,0,12,6,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step403031 : Forces 13 101 14 [4,1,10,0,9,7,0,3,13,12,6,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step347477 : Forces 13 101 13 [4,1,10,0,9,7,0,3,0,12,6,2] [] Required := by
  refine splitGap ?_ step403028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step403029⟩, True.intro⟩, True.intro⟩, step403030⟩, True.intro⟩, step403031⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250627 : Forces 13 101 12 [4,1,10,0,9,7,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step347473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step347474⟩, True.intro⟩, True.intro⟩, step347475⟩, True.intro⟩, step347476⟩, step347477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163604 : Forces 13 101 11 [4,1,10,0,9,7,0,3,0,0,6,2] [] Required := by
  refine advance 1 3 ?_ step250627
  decide +kernel

theorem step250628 : Forces 13 101 12 [4,1,0,10,9,7,0,3,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step250629 : Forces 13 101 12 [4,1,11,10,9,7,0,3,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step250630 : Forces 13 101 12 [4,1,0,10,9,7,11,3,0,0,6,2] [] Required := by
  refine priced 11 [(1,p 0x32c98940a49c4a4c34618828c2),(1,p 0x5294)] ?_
  decide +kernel

theorem step250631 : Forces 13 101 12 [4,1,0,10,9,7,0,3,11,0,6,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520a92730839439c834618828c2),(1,p 0xc98a48c520a92730839439c82c518828c2)] ?_
  decide +kernel

theorem step250632 : Forces 13 101 12 [4,1,0,10,9,7,0,3,0,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step163605 : Forces 13 101 11 [4,1,0,10,9,7,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step250628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250629⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250630⟩, True.intro⟩, step250631⟩, step250632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163606 : Forces 13 101 11 [4,1,0,0,9,7,10,3,0,0,6,2] [] Required := by
  refine priced 9999 [(196,p 0x1964c4a0624e292612929134618828c2),(392,p 0x1964c4a0524e252612929134618828c2),(1177,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step163607 : Forces 13 101 11 [4,1,0,0,9,7,0,3,10,0,6,2] [] Required := by
  refine priced 10003 [(351,p 0x19314918a41524e612728f34618828c2),(702,p 0x19314918a41324e610728d2c518820c2),(175,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step163608 : Forces 13 101 11 [4,1,0,0,9,7,0,3,0,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step97669 : Forces 13 101 10 [4,1,0,0,9,7,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step163603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163604⟩, step163605⟩, True.intro⟩, True.intro⟩, step163606⟩, True.intro⟩, step163607⟩, step163608⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163609 : Forces 13 101 11 [4,1,0,0,0,7,9,3,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step163610 : Forces 13 101 11 [4,1,10,0,0,7,9,3,0,0,6,2] [] Required := by
  refine priced 4 [(1,p 0x32992940d24420c2104),(1,p 0x55325281a2108)] ?_
  decide +kernel

theorem step250633 : Forces 13 101 12 [4,1,0,10,0,7,9,3,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step250634 : Forces 13 101 12 [4,1,11,10,0,7,9,3,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step250635 : Forces 13 101 12 [4,1,0,10,11,7,9,3,0,0,6,2] [] Required := by
  refine priced 9997 [(286,p 0x659312818938a4984a4a34618830c2),(285,p 0x65931281493894984a4a34618828c2),(1143,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step250636 : Forces 13 101 12 [4,1,0,10,0,7,9,3,11,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x325a92294822314824418820c2)] ?_
  decide +kernel

theorem step250637 : Forces 13 101 12 [4,1,0,10,0,7,9,3,0,11,6,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step163611 : Forces 13 101 11 [4,1,0,10,0,7,9,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step250633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250634⟩, True.intro⟩, step250635⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250636⟩, step250637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163612 : Forces 13 101 11 [4,1,0,0,10,7,9,3,0,0,6,2] [] Required := by
  refine priced 9999 [(196,p 0x1964c4a0624e292612929134618828c2),(392,p 0x1964c4a0524e252612929134618828c2),(1177,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step163613 : Forces 13 101 11 [4,1,0,0,0,7,9,3,10,0,6,2] [] Required := by
  refine priced 10000 [(133,p 0xc98a48c520528e4d134618830c2),(1067,p 0x64c524529044d24418820c2),(267,p 0x3252923cd24418820c2),(133,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step163614 : Forces 13 101 11 [4,1,0,0,0,7,9,3,0,10,6,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step97670 : Forces 13 101 10 [4,1,0,0,0,7,9,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step163609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163610⟩, step163611⟩, step163612⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163613⟩, step163614⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97671 : Forces 13 101 10 [4,1,0,0,0,7,0,3,9,0,6,2] [] Required := by
  refine priced 5001 [(78,p 0x32629231482a49cc4d134618828c2),(469,p 0x32629231482649cc44d2c518820c2),(78,p 0x41ce2c91c318818c2),(78,p 0x20e71648e18c4)] ?_
  decide +kernel

theorem step163615 : Forces 13 101 11 [4,1,0,0,0,7,0,3,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step163616 : Forces 13 101 11 [4,1,10,0,0,7,0,3,0,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step250638 : Forces 13 101 12 [4,1,0,10,0,7,0,3,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step250639 : Forces 13 101 12 [4,1,11,10,0,7,0,3,0,9,6,2] [] Required := by
  refine priced 10002 [(327,p 0x64c4a0992731118a40c51862882942),(65,p 0xc96941320e61a2948),(850,p 0xa92941120e61a2948),(1830,p 0x992940839c314a)] ?_
  decide +kernel

theorem step347478 : Forces 13 101 13 [4,1,0,10,11,7,0,3,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step347479 : Forces 13 101 13 [4,1,12,10,11,7,0,3,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step347480 : Forces 13 101 13 [4,1,0,10,11,7,12,3,0,9,6,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step347481 : Forces 13 101 13 [4,1,0,10,11,7,0,3,12,9,6,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step250640 : Forces 13 101 12 [4,1,0,10,11,7,0,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step347478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347479⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347480⟩, True.intro⟩, step347481⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347482 : Forces 13 101 13 [4,1,0,10,0,7,11,3,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step347483 : Forces 13 101 13 [4,1,12,10,0,7,11,3,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step403032 : Forces 13 101 14 [4,1,0,10,12,7,11,3,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step403033 : Forces 13 101 14 [4,1,13,10,12,7,11,3,0,9,6,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step403034 : Forces 13 101 14 [4,1,0,10,12,7,11,3,13,9,6,2] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step347484 : Forces 13 101 13 [4,1,0,10,12,7,11,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step403032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403033⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403034⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347485 : Forces 13 101 13 [4,1,0,10,0,7,11,3,12,9,6,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step250641 : Forces 13 101 12 [4,1,0,10,0,7,11,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step347482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347483⟩, True.intro⟩, step347484⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347485⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250642 : Forces 13 101 12 [4,1,0,10,0,7,0,3,11,9,6,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step163617 : Forces 13 101 11 [4,1,0,10,0,7,0,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step250638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250639⟩, True.intro⟩, step250640⟩, True.intro⟩, step250641⟩, True.intro⟩, step250642⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163618 : Forces 13 101 11 [4,1,0,0,10,7,0,3,0,9,6,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step163619 : Forces 13 101 11 [4,1,0,0,0,7,10,3,0,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step163620 : Forces 13 101 11 [4,1,0,0,0,7,0,3,10,9,6,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step97672 : Forces 13 101 10 [4,1,0,0,0,7,0,3,0,9,6,2] [] Required := by
  refine splitGap ?_ step163615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163616⟩, step163617⟩, step163618⟩, True.intro⟩, step163619⟩, True.intro⟩, step163620⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47696 : Forces 13 101 9 [4,1,0,0,0,7,0,3,0,0,6,2] [] Required := by
  refine splitGap ?_ step97666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97667⟩, step97668⟩, step97669⟩, True.intro⟩, step97670⟩, True.intro⟩, step97671⟩, step97672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20805 : Forces 13 101 8 [4,1,0,0,0,7,0,3,0,0,6,2] [] Required := by
  refine advance 10 12 ?_ step47696
  decide +kernel

end Pure13L101
