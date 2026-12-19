import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step36683 : Forces 13 101 9 [1,4,0,0,6,3,0,0,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step36684 : Forces 13 101 9 [1,4,8,0,6,3,0,0,0,7,0,2] [] Required := by
  refine priced 80 [(4,p 0x64c5a8cb2a92730939478c41862083102),(2,p 0x64c5a8caa990730839478c41862083102),(1,p 0x64c5a8aa288e73073942908),(16,p 0xc5ac9a239ce)] ?_
  decide +kernel

theorem step36685 : Forces 13 101 9 [1,4,0,8,6,3,0,0,0,7,0,2] [] Required := by
  refine priced 10002 [(25,p 0x64c5a8cb2b94730a39449c83c718838c2),(761,p 0x64c5a8cb2992730839441c834618830c2),(492,p 0x64c5a8aa278e730739418c6),(147,p 0x62d64d13c739839ca),(565,p 0x316b264210),(148,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step36686 : Forces 13 101 9 [1,4,0,0,6,3,8,0,0,7,0,2] [] Required := by
  refine priced 100 [(3,p 0x64c5a8cb2620e29061482913c718838c2),(1,p 0x64c5a8cb2620e29061482913c618830c2),(4,p 0x19316a2e990838d1c318818c2),(2,p 0x19316a2a890838d1c318818c2),(8,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step137715 : Forces 13 101 11 [1,4,0,0,6,3,0,8,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step214526 : Forces 13 101 12 [1,4,10,0,6,3,0,8,0,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step214527 : Forces 13 101 12 [1,4,10,11,6,3,0,8,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step214528 : Forces 13 101 12 [1,4,10,0,6,3,11,8,0,7,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step214529 : Forces 13 101 12 [1,4,10,0,6,3,0,8,11,7,0,2] [] Required := by
  refine priced 28 [(2,p 0x19316a18b48c5a0a94730939478c41862083102),(1,p 0x64c5a888e73073942908)] ?_
  decide +kernel

theorem step307140 : Forces 13 101 13 [1,4,10,0,6,3,0,8,0,7,11,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step307141 : Forces 13 101 13 [1,4,10,12,6,3,0,8,0,7,11,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step307142 : Forces 13 101 13 [1,4,10,0,6,3,12,8,0,7,11,2] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step307143 : Forces 13 101 13 [1,4,10,0,6,3,0,8,12,7,11,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step214530 : Forces 13 101 12 [1,4,10,0,6,3,0,8,0,7,11,2] [] Required := by
  refine splitGap ?_ step307140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step307141⟩, True.intro⟩, True.intro⟩, step307142⟩, True.intro⟩, step307143⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137716 : Forces 13 101 11 [1,4,10,0,6,3,0,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step214526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step214527⟩, True.intro⟩, True.intro⟩, step214528⟩, True.intro⟩, step214529⟩, True.intro⟩, step214530⟩, True.intro⟩
  decide +kernel

theorem step137717 : Forces 13 101 11 [1,4,0,10,6,3,0,8,0,7,0,2] [] Required := by
  refine priced 10005 [(680,p 0x3262d464c4a0a94730939441c83c618830c2),(97,p 0x19316a32625044839839ca34618830c2)] ?_
  decide +kernel

theorem step137718 : Forces 13 101 11 [1,4,0,0,6,3,10,8,0,7,0,2] [] Required := by
  refine priced 10008 [(75,p 0x3262d464c4a0624e29261492913c718838c2),(149,p 0x3262d464c4a0624e29261492913c618830c2),(75,p 0x3262d464c4a0524e29261492913c618830c2),(1791,p 0x64c5a8a92940d1c318818c2)] ?_
  decide +kernel

theorem step214531 : Forces 13 101 12 [1,4,0,0,6,3,0,8,10,7,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step214532 : Forces 13 101 12 [1,4,11,0,6,3,0,8,10,7,0,2] [] Required := by
  refine priced 28 [(2,p 0x19316a18b48c5a0a94730939478c41862083102),(1,p 0x64c5a888e73073942908)] ?_
  decide +kernel

theorem step214533 : Forces 13 101 12 [1,4,0,11,6,3,0,8,10,7,0,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step214534 : Forces 13 101 12 [1,4,0,0,6,3,11,8,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step214535 : Forces 13 101 12 [1,4,0,0,6,3,0,8,10,7,11,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step137719 : Forces 13 101 11 [1,4,0,0,6,3,0,8,10,7,0,2] [] Required := by
  refine splitGap ?_ step214531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214532⟩, step214533⟩, True.intro⟩, True.intro⟩, step214534⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214535⟩, True.intro⟩
  decide +kernel

theorem step214536 : Forces 13 101 12 [1,4,0,0,6,3,0,8,0,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step379639 : Forces 13 101 14 [1,4,11,0,6,3,0,8,0,7,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step379640 : Forces 13 101 14 [1,4,11,13,6,3,0,8,0,7,10,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step379641 : Forces 13 101 14 [1,4,11,0,6,3,13,8,0,7,10,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step419743 : Forces 13 101 15 [1,4,11,0,6,3,0,8,13,7,10,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step419744 : Forces 13 101 15 [1,4,11,14,6,3,0,8,13,7,10,2] [] Required := by
  refine collision 0 4 8 11 30 ?_
  decide +kernel

theorem step419745 : Forces 13 101 15 [1,4,11,0,6,3,14,8,13,7,10,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step379642 : Forces 13 101 14 [1,4,11,0,6,3,0,8,13,7,10,2] [] Required := by
  refine splitGap ?_ step419743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step419744⟩, True.intro⟩, True.intro⟩, step419745⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307144 : Forces 13 101 13 [1,4,11,0,6,3,0,8,0,7,10,2] [] Required := by
  refine splitGap ?_ step379639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step379640⟩, True.intro⟩, True.intro⟩, step379641⟩, True.intro⟩, step379642⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214537 : Forces 13 101 12 [1,4,11,0,6,3,0,8,0,7,10,2] [] Required := by
  refine advance 10 12 ?_ step307144
  decide +kernel

theorem step214538 : Forces 13 101 12 [1,4,0,11,6,3,0,8,0,7,10,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step214539 : Forces 13 101 12 [1,4,0,0,6,3,11,8,0,7,10,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step214540 : Forces 13 101 12 [1,4,0,0,6,3,0,8,11,7,10,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step137720 : Forces 13 101 11 [1,4,0,0,6,3,0,8,0,7,10,2] [] Required := by
  refine splitGap ?_ step214536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214537⟩, step214538⟩, True.intro⟩, True.intro⟩, step214539⟩, True.intro⟩, step214540⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77473 : Forces 13 101 10 [1,4,0,0,6,3,0,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step137715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137716⟩, step137717⟩, True.intro⟩, True.intro⟩, step137718⟩, True.intro⟩, step137719⟩, True.intro⟩, step137720⟩, True.intro⟩
  decide +kernel

theorem step36687 : Forces 13 101 9 [1,4,0,0,6,3,0,8,0,7,0,2] [] Required := by
  refine advance 4 6 ?_ step77473
  decide +kernel

theorem step137721 : Forces 13 101 11 [1,4,0,0,6,3,0,0,8,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e610728f2c518828c2),(1,p 0x64c5a862d24d320e60e728d24418820c2),(1,p 0x19316a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step137722 : Forces 13 101 11 [1,4,10,0,6,3,0,0,8,7,0,2] [] Required := by
  refine collision 0 3 8 10 15 ?_
  decide +kernel

theorem step137723 : Forces 13 101 11 [1,4,0,10,6,3,0,0,8,7,0,2] [] Required := by
  refine priced 10004 [(556,p 0x3262d4316932a94730939441c83c618830c2),(185,p 0x3262d4316932992730839439c834618830c2),(185,p 0x19316a16b4933c739839ca1c318818c2)] ?_
  decide +kernel

theorem step137724 : Forces 13 101 11 [1,4,0,0,6,3,10,0,8,7,0,2] [] Required := by
  refine priced 10002 [(513,p 0x3262d4316932520e290612828f34618830c2),(769,p 0xc98b50b5a4990838d1c318818c2),(513,p 0x19316a12840b1c318818c2)] ?_
  decide +kernel

theorem step137725 : Forces 13 101 11 [1,4,0,0,6,3,0,10,8,7,0,2] [] Required := by
  refine priced 9999 [(645,p 0x3262d4316918b41528e612728f34618830c2),(323,p 0x19316a18b49120e60e728d24318818c2),(322,p 0x64c5a878e73091c318818c2)] ?_
  decide +kernel

theorem step214541 : Forces 13 101 12 [1,4,0,0,6,3,0,0,8,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step214542 : Forces 13 101 12 [1,4,11,0,6,3,0,0,8,7,10,2] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step214543 : Forces 13 101 12 [1,4,0,11,6,3,0,0,8,7,10,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step214544 : Forces 13 101 12 [1,4,0,0,6,3,11,0,8,7,10,2] [] Required := by
  refine priced 9 [(2,p 0x13210710830d1c318818c2),(1,p 0x10840d1c318818c2)] ?_
  decide +kernel

theorem step214545 : Forces 13 101 12 [1,4,0,0,6,3,0,11,8,7,10,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step137726 : Forces 13 101 11 [1,4,0,0,6,3,0,0,8,7,10,2] [] Required := by
  refine splitGap ?_ step214541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214542⟩, step214543⟩, True.intro⟩, True.intro⟩, step214544⟩, step214545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77474 : Forces 13 101 10 [1,4,0,0,6,3,0,0,8,7,0,2] [] Required := by
  refine splitGap ?_ step137721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137722⟩, step137723⟩, True.intro⟩, True.intro⟩, step137724⟩, step137725⟩, True.intro⟩, True.intro⟩, step137726⟩, True.intro⟩
  decide +kernel

theorem step36688 : Forces 13 101 9 [1,4,0,0,6,3,0,0,8,7,0,2] [] Required := by
  refine advance 4 6 ?_ step77474
  decide +kernel

theorem step214546 : Forces 13 101 12 [1,4,0,0,6,3,0,0,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1965324e610728f2c518828c2),(1,p 0x194d320e60e728d24418820c2),(1,p 0x9a688e730b1c318818c2)] ?_
  decide +kernel

theorem step214547 : Forces 13 101 12 [1,4,11,0,6,3,0,0,0,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step214548 : Forces 13 101 12 [1,4,0,11,6,3,0,0,0,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step214549 : Forces 13 101 12 [1,4,0,0,6,3,11,0,0,7,8,2] [] Required := by
  refine priced 9 [(2,p 0x553210710830d1c318818c2),(1,p 0xa90840d1c318818c2)] ?_
  decide +kernel

theorem step307145 : Forces 13 101 13 [1,4,0,0,6,3,0,11,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step307146 : Forces 13 101 13 [1,4,12,0,6,3,0,11,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step379643 : Forces 13 101 14 [1,4,0,12,6,3,0,11,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step379644 : Forces 13 101 14 [1,4,13,12,6,3,0,11,0,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step379645 : Forces 13 101 14 [1,4,0,12,6,3,13,11,0,7,8,2] [] Required := by
  refine priced 3 [(1,p 0x2a4a501c318818c2)] ?_
  decide +kernel

theorem step419746 : Forces 13 101 15 [1,4,0,12,6,3,0,11,13,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step419747 : Forces 13 101 15 [1,4,14,12,6,3,0,11,13,7,8,2] [] Required := by
  refine collision 1 4 8 12 30 ?_
  decide +kernel

theorem step419748 : Forces 13 101 15 [1,4,0,12,6,3,14,11,13,7,8,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step379646 : Forces 13 101 14 [1,4,0,12,6,3,0,11,13,7,8,2] [] Required := by
  refine splitGap ?_ step419746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419747⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419748⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307147 : Forces 13 101 13 [1,4,0,12,6,3,0,11,0,7,8,2] [] Required := by
  refine splitGap ?_ step379643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379644⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379645⟩, True.intro⟩, step379646⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307148 : Forces 13 101 13 [1,4,0,0,6,3,12,11,0,7,8,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step379647 : Forces 13 101 14 [1,4,0,0,6,3,0,11,12,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step379648 : Forces 13 101 14 [1,4,13,0,6,3,0,11,12,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step379649 : Forces 13 101 14 [1,4,0,13,6,3,0,11,12,7,8,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step379650 : Forces 13 101 14 [1,4,0,0,6,3,13,11,12,7,8,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step307149 : Forces 13 101 13 [1,4,0,0,6,3,0,11,12,7,8,2] [] Required := by
  refine splitGap ?_ step379647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379648⟩, step379649⟩, True.intro⟩, True.intro⟩, step379650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214550 : Forces 13 101 12 [1,4,0,0,6,3,0,11,0,7,8,2] [] Required := by
  refine splitGap ?_ step307145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307146⟩, step307147⟩, True.intro⟩, True.intro⟩, step307148⟩, True.intro⟩, step307149⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307150 : Forces 13 101 13 [1,4,0,0,6,3,0,0,11,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x65324e610728f2c518828c2),(1,p 0x4d320e60e728d24418820c2),(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step307151 : Forces 13 101 13 [1,4,12,0,6,3,0,0,11,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step307152 : Forces 13 101 13 [1,4,0,12,6,3,0,0,11,7,8,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step307153 : Forces 13 101 13 [1,4,0,0,6,3,12,0,11,7,8,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step379651 : Forces 13 101 14 [1,4,0,0,6,3,0,12,11,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step379652 : Forces 13 101 14 [1,4,13,0,6,3,0,12,11,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step419749 : Forces 13 101 15 [1,4,0,13,6,3,0,12,11,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step419750 : Forces 13 101 15 [1,4,14,13,6,3,0,12,11,7,8,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step419751 : Forces 13 101 15 [1,4,0,13,6,3,14,12,11,7,8,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step379653 : Forces 13 101 14 [1,4,0,13,6,3,0,12,11,7,8,2] [] Required := by
  refine splitGap ?_ step419749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419750⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419751⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379654 : Forces 13 101 14 [1,4,0,0,6,3,13,12,11,7,8,2] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step307154 : Forces 13 101 13 [1,4,0,0,6,3,0,12,11,7,8,2] [] Required := by
  refine splitGap ?_ step379651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379652⟩, step379653⟩, True.intro⟩, True.intro⟩, step379654⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214551 : Forces 13 101 12 [1,4,0,0,6,3,0,0,11,7,8,2] [] Required := by
  refine splitGap ?_ step307150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307151⟩, step307152⟩, True.intro⟩, True.intro⟩, step307153⟩, step307154⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137727 : Forces 13 101 11 [1,4,0,0,6,3,0,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step214546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214547⟩, step214548⟩, True.intro⟩, True.intro⟩, step214549⟩, step214550⟩, step214551⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77475 : Forces 13 101 10 [1,4,0,0,6,3,0,0,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step137727
  decide +kernel

theorem step36689 : Forces 13 101 9 [1,4,0,0,6,3,0,0,0,7,8,2] [] Required := by
  refine advance 4 6 ?_ step77475
  decide +kernel

theorem step16434 : Forces 13 101 8 [1,4,0,0,6,3,0,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step36683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36684⟩, step36685⟩, True.intro⟩, True.intro⟩, step36686⟩, step36687⟩, step36688⟩, True.intro⟩, step36689⟩, True.intro⟩
  decide +kernel

theorem step16435 : Forces 13 101 8 [1,4,0,0,6,3,0,0,0,0,7,2] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step16436 : Forces 13 101 8 [1,4,0,0,0,3,6,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c4a0c44f2c518828c2),(1,p 0x196594c941c420c3cd24418820c2),(1,p 0xcb29a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step16437 : Forces 13 101 8 [1,4,7,0,0,3,6,0,0,0,0,2] [] Required := by
  refine priced 10001 [(1667,p 0xcb2aa64a0e21061e58841842082102),(1666,p 0x1955521081a2108)] ?_
  decide +kernel

theorem step36690 : Forces 13 101 9 [1,4,0,7,0,3,6,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e25062239482c518828c2),(1,p 0xcb2ca64a0e21061e314824418820c2),(1,p 0x6594d321071a29481c318818c2)] ?_
  decide +kernel

theorem step36691 : Forces 13 101 9 [1,4,8,7,0,3,6,0,0,0,0,2] [] Required := by
  refine priced 10004 [(76,p 0x659655290712831120a40e51872883942),(530,p 0xcb2ca64a0e25061e3148),(455,p 0xcb2ca64a0e21061e3148),(530,p 0xcb2aa64a0e21061e3148),(379,p 0x6594d321071a2948)] ?_
  decide +kernel

theorem step36692 : Forces 13 101 9 [1,4,0,7,8,3,6,0,0,0,0,2] [] Required := by
  refine priced 9999 [(476,p 0x659659290714830a41442083c718838c2),(476,p 0xcb2aa6420e1c318818c2),(477,p 0x32ca642101c318818c2),(952,p 0x32aa64210)] ?_
  decide +kernel

theorem step36693 : Forces 13 101 9 [1,4,0,7,0,3,6,8,0,0,0,2] [] Required := by
  refine priced 10002 [(833,p 0x6595ca4a04a4e252622394824418820c2),(834,p 0x6595494a04a4e25261e314824418820c2),(1250,p 0x325294)] ?_
  decide +kernel

theorem step36694 : Forces 13 101 9 [1,4,0,7,0,3,6,0,8,0,0,2] [] Required := by
  refine priced 13 [(1,p 0x65931492a4a0e25061e39482c418820c2),(1,p 0x6593149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step137728 : Forces 13 101 11 [1,4,0,7,0,3,6,0,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step137729 : Forces 13 101 11 [1,4,10,7,0,3,6,0,0,8,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a8ca64a0e21061e3148),(1,p 0x64c5a8aa6420e21061e3148)] ?_
  decide +kernel

theorem step137730 : Forces 13 101 11 [1,4,0,7,10,3,6,0,0,8,0,2] [] Required := by
  refine priced 4998 [(86,p 0x3262d4659310718830a4144a0844718838c2),(431,p 0xc98b5194c941c420c24418820c2),(259,p 0xc98b5154c841c420c24318818c2)] ?_
  decide +kernel

theorem step214552 : Forces 13 101 12 [1,4,0,7,0,3,6,10,0,8,0,2] [11] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step214553 : Forces 13 101 12 [1,4,11,7,0,3,6,10,0,8,0,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step214554 : Forces 13 101 12 [1,4,0,7,11,3,6,10,0,8,0,2] [] Required := by
  refine priced 9999 [(86,p 0x19316a326250312718930c4944a4844818840c2),(29,p 0x19316a32625031271893094944a4844818840c2),(86,p 0xc98b519312818938c4984a4a3c718838c2),(891,p 0x3262d46494a04a4e24418820c2),(431,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step214555 : Forces 13 101 12 [1,4,0,7,0,3,6,10,11,8,0,2] [] Required := by
  refine collision 5 8 8 10 19 ?_
  decide +kernel

theorem step214556 : Forces 13 101 12 [1,4,0,7,0,3,6,10,0,8,11,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step137731 : Forces 13 101 11 [1,4,0,7,0,3,6,10,0,8,0,2] [] Required := by
  refine splitGap ?_ step214552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214553⟩, True.intro⟩, step214554⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214555⟩, True.intro⟩, step214556⟩, True.intro⟩
  decide +kernel

theorem step137732 : Forces 13 101 11 [1,4,0,7,0,3,6,0,10,8,0,2] [] Required := by
  refine priced 10002 [(1111,p 0x3262d431692a4a0e25061e394824418820c2),(556,p 0x3262d4316926420e21061e394824418820c2)] ?_
  decide +kernel

theorem step214557 : Forces 13 101 12 [1,4,0,7,0,3,6,0,0,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step214558 : Forces 13 101 12 [1,4,11,7,0,3,6,0,0,8,10,2] [] Required := by
  refine collision 2 4 9 11 18 ?_
  decide +kernel

theorem step214559 : Forces 13 101 12 [1,4,0,7,11,3,6,0,0,8,10,2] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step214560 : Forces 13 101 12 [1,4,0,7,0,3,6,11,0,8,10,2] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step214561 : Forces 13 101 12 [1,4,0,7,0,3,6,0,11,8,10,2] [] Required := by
  refine priced 10002 [(1111,p 0x2a4a0e25061e394824418820c2),(556,p 0x26420e21061e394824418820c2)] ?_
  decide +kernel

theorem step137733 : Forces 13 101 11 [1,4,0,7,0,3,6,0,0,8,10,2] [] Required := by
  refine splitGap ?_ step214557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214558⟩, True.intro⟩, step214559⟩, True.intro⟩, True.intro⟩, step214560⟩, step214561⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77476 : Forces 13 101 10 [1,4,0,7,0,3,6,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step137728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137729⟩, True.intro⟩, step137730⟩, True.intro⟩, True.intro⟩, step137731⟩, step137732⟩, True.intro⟩, step137733⟩, True.intro⟩
  decide +kernel

theorem step36695 : Forces 13 101 9 [1,4,0,7,0,3,6,0,0,8,0,2] [] Required := by
  refine advance 5 7 ?_ step77476
  decide +kernel

theorem step214562 : Forces 13 101 12 [1,4,0,7,0,3,6,0,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step214563 : Forces 13 101 12 [1,4,11,7,0,3,6,0,0,0,8,2] [] Required := by
  refine priced 10 [(1,p 0x32ca64a0e21061e3148),(1,p 0x32aa6420e21061e3148)] ?_
  decide +kernel

theorem step214564 : Forces 13 101 12 [1,4,0,7,11,3,6,0,0,0,8,2] [] Required := by
  refine priced 10002 [(1667,p 0x6554c841c420c24418820c2),(3333,p 0xaa64210)] ?_
  decide +kernel

theorem step307155 : Forces 13 101 13 [1,4,0,7,0,3,6,11,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step307156 : Forces 13 101 13 [1,4,12,7,0,3,6,11,0,0,8,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step307157 : Forces 13 101 13 [1,4,0,7,12,3,6,11,0,0,8,2] [] Required := by
  refine priced 6 [(1,p 0x32b92940949c4a4c24418820c2)] ?_
  decide +kernel

theorem step379655 : Forces 13 101 14 [1,4,0,7,0,3,6,11,12,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step379656 : Forces 13 101 14 [1,4,13,7,0,3,6,11,12,0,8,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step379657 : Forces 13 101 14 [1,4,0,7,13,3,6,11,12,0,8,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step379658 : Forces 13 101 14 [1,4,0,7,0,3,6,11,12,13,8,2] [] Required := by
  refine collision 7 9 9 12 23 ?_
  decide +kernel

theorem step307158 : Forces 13 101 13 [1,4,0,7,0,3,6,11,12,0,8,2] [] Required := by
  refine splitGap ?_ step379655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379656⟩, True.intro⟩, step379657⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379658⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307159 : Forces 13 101 13 [1,4,0,7,0,3,6,11,0,12,8,2] [] Required := by
  refine collision 5 8 9 11 20 ?_
  decide +kernel

theorem step214565 : Forces 13 101 12 [1,4,0,7,0,3,6,11,0,0,8,2] [] Required := by
  refine splitGap ?_ step307155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307156⟩, True.intro⟩, step307157⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307158⟩, step307159⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307160 : Forces 13 101 13 [1,4,0,7,0,3,6,0,11,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step307161 : Forces 13 101 13 [1,4,12,7,0,3,6,0,11,0,8,2] [] Required := by
  refine priced 5 [(1,p 0x192949264a0e21061e3148)] ?_
  decide +kernel

theorem step379659 : Forces 13 101 14 [1,4,0,7,12,3,6,0,11,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step379660 : Forces 13 101 14 [1,4,13,7,12,3,6,0,11,0,8,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step379661 : Forces 13 101 14 [1,4,0,7,12,3,6,13,11,0,8,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step379662 : Forces 13 101 14 [1,4,0,7,12,3,6,0,11,13,8,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step307162 : Forces 13 101 13 [1,4,0,7,12,3,6,0,11,0,8,2] [] Required := by
  refine splitGap ?_ step379659 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379660⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379661⟩, True.intro⟩, step379662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379663 : Forces 13 101 14 [1,4,0,7,0,3,6,12,11,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step379664 : Forces 13 101 14 [1,4,13,7,0,3,6,12,11,0,8,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step379665 : Forces 13 101 14 [1,4,0,7,13,3,6,12,11,0,8,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step379666 : Forces 13 101 14 [1,4,0,7,0,3,6,12,11,13,8,2] [] Required := by
  refine collision 7 9 9 12 23 ?_
  decide +kernel

theorem step307163 : Forces 13 101 13 [1,4,0,7,0,3,6,12,11,0,8,2] [] Required := by
  refine splitGap ?_ step379663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379664⟩, True.intro⟩, step379665⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step379666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379667 : Forces 13 101 14 [1,4,0,7,0,3,6,0,11,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step379668 : Forces 13 101 14 [1,4,13,7,0,3,6,0,11,12,8,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step379669 : Forces 13 101 14 [1,4,0,7,13,3,6,0,11,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step379670 : Forces 13 101 14 [1,4,0,7,0,3,6,13,11,12,8,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step307164 : Forces 13 101 13 [1,4,0,7,0,3,6,0,11,12,8,2] [] Required := by
  refine splitGap ?_ step379667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379668⟩, True.intro⟩, step379669⟩, True.intro⟩, True.intro⟩, step379670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214566 : Forces 13 101 12 [1,4,0,7,0,3,6,0,11,0,8,2] [] Required := by
  refine splitGap ?_ step307160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307161⟩, True.intro⟩, step307162⟩, True.intro⟩, True.intro⟩, step307163⟩, True.intro⟩, step307164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307165 : Forces 13 101 13 [1,4,0,7,0,3,6,0,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step307166 : Forces 13 101 13 [1,4,12,7,0,3,6,0,0,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step307167 : Forces 13 101 13 [1,4,0,7,12,3,6,0,0,11,8,2] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step307168 : Forces 13 101 13 [1,4,0,7,0,3,6,12,0,11,8,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step379671 : Forces 13 101 14 [1,4,0,7,0,3,6,0,12,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step419752 : Forces 13 101 15 [1,4,13,7,0,3,6,0,12,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0x1925071283111ca40a51852882942),(1,p 0x264a0e21061e3148),(1,p 0x1321071a2948)] ?_
  decide +kernel

theorem step419753 : Forces 13 101 15 [1,4,13,7,14,3,6,0,12,11,8,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step419754 : Forces 13 101 15 [1,4,13,7,0,3,6,14,12,11,8,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step379672 : Forces 13 101 14 [1,4,13,7,0,3,6,0,12,11,8,2] [] Required := by
  refine splitGap ?_ step419752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419753⟩, True.intro⟩, True.intro⟩, step419754⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step379673 : Forces 13 101 14 [1,4,0,7,13,3,6,0,12,11,8,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step379674 : Forces 13 101 14 [1,4,0,7,0,3,6,13,12,11,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step307169 : Forces 13 101 13 [1,4,0,7,0,3,6,0,12,11,8,2] [] Required := by
  refine splitGap ?_ step379671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step379672⟩, True.intro⟩, step379673⟩, True.intro⟩, True.intro⟩, step379674⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214567 : Forces 13 101 12 [1,4,0,7,0,3,6,0,0,11,8,2] [] Required := by
  refine splitGap ?_ step307165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307166⟩, True.intro⟩, step307167⟩, True.intro⟩, True.intro⟩, step307168⟩, step307169⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137734 : Forces 13 101 11 [1,4,0,7,0,3,6,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step214562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214563⟩, True.intro⟩, step214564⟩, True.intro⟩, True.intro⟩, step214565⟩, step214566⟩, step214567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77477 : Forces 13 101 10 [1,4,0,7,0,3,6,0,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step137734
  decide +kernel

theorem step36696 : Forces 13 101 9 [1,4,0,7,0,3,6,0,0,0,8,2] [] Required := by
  refine advance 5 7 ?_ step77477
  decide +kernel

theorem step16438 : Forces 13 101 8 [1,4,0,7,0,3,6,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step36690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36691⟩, True.intro⟩, step36692⟩, True.intro⟩, True.intro⟩, step36693⟩, step36694⟩, step36695⟩, step36696⟩, True.intro⟩
  decide +kernel

theorem step16439 : Forces 13 101 8 [1,4,0,0,7,3,6,0,0,0,0,2] [] Required := by
  refine priced 10005 [(128,p 0xcb2cb2620e31061482913c718838c2),(257,p 0xcb2cb25a0e29061482913c718838c2),(769,p 0x659553210710830d24318818c2),(384,p 0xcaa99084091c318818c2),(1154,p 0xcaa4a52)] ?_
  decide +kernel

theorem step36697 : Forces 13 101 9 [1,4,0,0,0,3,6,7,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c4a4c44f2c518828c2),(1,p 0x6596494a04a4e3cd24418820c2),(1,p 0x32ca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step36698 : Forces 13 101 9 [1,4,8,0,0,3,6,7,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step36699 : Forces 13 101 9 [1,4,0,8,0,3,6,7,0,0,0,2] [] Required := by
  refine priced 10002 [(833,p 0x6595ca4a04a4e252622394824418820c2),(834,p 0x6595494a04a4e25261e314824418820c2),(1250,p 0x325294)] ?_
  decide +kernel

theorem step36700 : Forces 13 101 9 [1,4,0,0,8,3,6,7,0,0,0,2] [] Required := by
  refine priced 9999 [(476,p 0x65964c4a0524e29261492913c718838c2),(476,p 0xcb2a92940b1c318818c2),(477,p 0x32c92948b1c318818c2),(952,p 0xcaa4a52)] ?_
  decide +kernel

theorem step36701 : Forces 13 101 9 [1,4,0,0,0,3,6,7,8,0,0,2] [] Required := by
  refine priced 10002 [(182,p 0x659314918a40c51c628c55344718838c2),(909,p 0xcb262923cd24418820c2),(545,p 0x32629434b1c318818c2)] ?_
  decide +kernel

theorem step36702 : Forces 13 101 9 [1,4,0,0,0,3,6,7,0,8,0,2] [] Required := by
  refine priced 10000 [(370,p 0x64c5a8c94940a49c4a4c44f24418820c2),(371,p 0x64c5a8b94940949c4a4c44f24418820c2),(555,p 0x64c5a8a94940949c4a4c44d24418820c2),(741,p 0x64c5a84a523491c318818c2),(741,p 0xb5ac2108)] ?_
  decide +kernel

theorem step214568 : Forces 13 101 12 [1,4,0,0,0,3,6,7,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step214569 : Forces 13 101 12 [1,4,11,0,0,3,6,7,0,0,8,2] [] Required := by
  refine collision 0 3 5 8 16 ?_
  decide +kernel

theorem step307170 : Forces 13 101 13 [1,4,0,11,0,3,6,7,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step307171 : Forces 13 101 13 [1,4,12,11,0,3,6,7,0,0,8,2] [] Required := by
  refine collision 1 3 5 8 16 ?_
  decide +kernel

theorem step307172 : Forces 13 101 13 [1,4,0,11,12,3,6,7,0,0,8,2] [] Required := by
  refine priced 6 [(1,p 0x32b92940949c4a4c24418820c2)] ?_
  decide +kernel

theorem step307173 : Forces 13 101 13 [1,4,0,11,0,3,6,7,12,0,8,2] [] Required := by
  refine priced 10002 [(833,p 0x326292294822394824418820c2),(834,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step419755 : Forces 13 101 15 [1,4,0,11,0,3,6,7,0,12,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step419756 : Forces 13 101 15 [1,4,14,11,0,3,6,7,0,12,8,2] [] Required := by
  refine priced 2 [(1,p 0x4c94a0314a)] ?_
  decide +kernel

theorem step419757 : Forces 13 101 15 [1,4,0,11,14,3,6,7,0,12,8,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step419758 : Forces 13 101 15 [1,4,0,11,0,3,6,7,14,12,8,2] [] Required := by
  refine priced 9 [(1,p 0x22394824418820c2),(1,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step379675 : Forces 13 101 14 [1,4,0,11,0,3,6,7,0,12,8,2] [] Required := by
  refine splitGap ?_ step419755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419756⟩, True.intro⟩, step419757⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419758⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step307174 : Forces 13 101 13 [1,4,0,11,0,3,6,7,0,12,8,2] [] Required := by
  refine advance 6 8 ?_ step379675
  decide +kernel

theorem step214570 : Forces 13 101 12 [1,4,0,11,0,3,6,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step307170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step307171⟩, True.intro⟩, step307172⟩, True.intro⟩, True.intro⟩, True.intro⟩, step307173⟩, step307174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step214571 : Forces 13 101 12 [1,4,0,0,11,3,6,7,0,0,8,2] [] Required := by
  refine priced 10006 [(127,p 0x1964c4a0624e31261892954c818840c2),(126,p 0x1964c4a0624e312616929344718838c2),(127,p 0x1964c4a0624e292612929344618830c2),(1266,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step214572 : Forces 13 101 12 [1,4,0,0,0,3,6,7,11,0,8,2] [] Required := by
  refine priced 9999 [(204,p 0x19314918a40c51c628c5533c618830c2),(714,p 0xc98a48a520528e44d24418820c2),(1021,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step214573 : Forces 13 101 12 [1,4,0,0,0,3,6,7,0,11,8,2] [] Required := by
  refine priced 10002 [(667,p 0xc94940949c4a4c44f24418820c2),(666,p 0x2a4a503c91c318818c2),(667,p 0x264a503c91c318818c2),(667,p 0x264a503491c318818c2)] ?_
  decide +kernel

theorem step137735 : Forces 13 101 11 [1,4,0,0,0,3,6,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step214568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step214569⟩, step214570⟩, step214571⟩, True.intro⟩, True.intro⟩, True.intro⟩, step214572⟩, step214573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step77478 : Forces 13 101 10 [1,4,0,0,0,3,6,7,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step137735
  decide +kernel

theorem step36703 : Forces 13 101 9 [1,4,0,0,0,3,6,7,0,0,8,2] [] Required := by
  refine advance 5 7 ?_ step77478
  decide +kernel

theorem step16440 : Forces 13 101 8 [1,4,0,0,0,3,6,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step36697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step36698⟩, step36699⟩, step36700⟩, True.intro⟩, True.intro⟩, True.intro⟩, step36701⟩, step36702⟩, step36703⟩, True.intro⟩
  decide +kernel

end Pure13L101
