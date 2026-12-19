import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32881 : Forces 13 101 9 [1,3,0,0,6,0,0,5,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step128174 : Forces 13 101 11 [1,3,8,0,6,0,0,5,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step128175 : Forces 13 101 11 [1,3,8,10,6,0,0,5,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step128176 : Forces 13 101 11 [1,3,8,0,6,10,0,5,0,0,7,2] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step128177 : Forces 13 101 11 [1,3,8,0,6,0,10,5,0,0,7,2] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step128178 : Forces 13 101 11 [1,3,8,0,6,0,0,5,10,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x52943c63182108)] ?_
  decide +kernel

theorem step128179 : Forces 13 101 11 [1,3,8,0,6,0,0,5,0,10,7,2] [] Required := by
  refine priced 4 [(1,p 0x264a5044d18c5162106),(1,p 0x99294113463142108)] ?_
  decide +kernel

theorem step70500 : Forces 13 101 10 [1,3,8,0,6,0,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step128174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step128175⟩, True.intro⟩, step128176⟩, step128177⟩, True.intro⟩, step128178⟩, step128179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32882 : Forces 13 101 9 [1,3,8,0,6,0,0,5,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step70500
  decide +kernel

theorem step128180 : Forces 13 101 11 [1,3,0,8,6,0,0,5,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step128181 : Forces 13 101 11 [1,3,10,8,6,0,0,5,0,0,7,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step202658 : Forces 13 101 12 [1,3,0,8,6,10,0,5,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step202659 : Forces 13 101 12 [1,3,11,8,6,10,0,5,0,0,7,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step202660 : Forces 13 101 12 [1,3,0,8,6,10,11,5,0,0,7,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step202661 : Forces 13 101 12 [1,3,0,8,6,10,0,5,11,0,7,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step293194 : Forces 13 101 13 [1,3,0,8,6,10,0,5,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step293195 : Forces 13 101 13 [1,3,12,8,6,10,0,5,0,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step371642 : Forces 13 101 14 [1,3,0,8,6,10,12,5,0,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step371643 : Forces 13 101 14 [1,3,13,8,6,10,12,5,0,11,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step371644 : Forces 13 101 14 [1,3,0,8,6,10,12,5,13,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step293196 : Forces 13 101 13 [1,3,0,8,6,10,12,5,0,11,7,2] [] Required := by
  refine splitGap ?_ step371642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371643⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371644⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step371645 : Forces 13 101 14 [1,3,0,8,6,10,0,5,12,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step371646 : Forces 13 101 14 [1,3,13,8,6,10,0,5,12,11,7,2] [] Required := by
  refine collision 1 5 8 11 30 ?_
  decide +kernel

theorem step371647 : Forces 13 101 14 [1,3,0,8,6,10,13,5,12,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step293197 : Forces 13 101 13 [1,3,0,8,6,10,0,5,12,11,7,2] [] Required := by
  refine splitGap ?_ step371645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371646⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371647⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202662 : Forces 13 101 12 [1,3,0,8,6,10,0,5,0,11,7,2] [] Required := by
  refine splitGap ?_ step293194 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293195⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293196⟩, True.intro⟩, step293197⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128182 : Forces 13 101 11 [1,3,0,8,6,10,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step202658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202659⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202660⟩, True.intro⟩, step202661⟩, step202662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202663 : Forces 13 101 12 [1,3,0,8,6,0,10,5,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step202664 : Forces 13 101 12 [1,3,11,8,6,0,10,5,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step293198 : Forces 13 101 13 [1,3,0,8,6,11,10,5,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step293199 : Forces 13 101 13 [1,3,12,8,6,11,10,5,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step293200 : Forces 13 101 13 [1,3,0,8,6,11,10,5,12,0,7,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step293201 : Forces 13 101 13 [1,3,0,8,6,11,10,5,0,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step202665 : Forces 13 101 12 [1,3,0,8,6,11,10,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step293198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293199⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293200⟩, step293201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293202 : Forces 13 101 13 [1,3,0,8,6,0,10,5,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step293203 : Forces 13 101 13 [1,3,12,8,6,0,10,5,11,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step293204 : Forces 13 101 13 [1,3,0,8,6,12,10,5,11,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step371648 : Forces 13 101 14 [1,3,0,8,6,0,10,5,11,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step371649 : Forces 13 101 14 [1,3,13,8,6,0,10,5,11,12,7,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step371650 : Forces 13 101 14 [1,3,0,8,6,13,10,5,11,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step293205 : Forces 13 101 13 [1,3,0,8,6,0,10,5,11,12,7,2] [] Required := by
  refine splitGap ?_ step371648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371649⟩, True.intro⟩, True.intro⟩, step371650⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202666 : Forces 13 101 12 [1,3,0,8,6,0,10,5,11,0,7,2] [] Required := by
  refine splitGap ?_ step293202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293203⟩, True.intro⟩, True.intro⟩, step293204⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293205⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293206 : Forces 13 101 13 [1,3,0,8,6,0,10,5,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step293207 : Forces 13 101 13 [1,3,12,8,6,0,10,5,0,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step293208 : Forces 13 101 13 [1,3,0,8,6,12,10,5,0,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step371651 : Forces 13 101 14 [1,3,0,8,6,0,10,5,12,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step371652 : Forces 13 101 14 [1,3,13,8,6,0,10,5,12,11,7,2] [] Required := by
  refine collision 1 5 8 11 30 ?_
  decide +kernel

theorem step371653 : Forces 13 101 14 [1,3,0,8,6,13,10,5,12,11,7,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step293209 : Forces 13 101 13 [1,3,0,8,6,0,10,5,12,11,7,2] [] Required := by
  refine splitGap ?_ step371651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371652⟩, True.intro⟩, True.intro⟩, step371653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202667 : Forces 13 101 12 [1,3,0,8,6,0,10,5,0,11,7,2] [] Required := by
  refine splitGap ?_ step293206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293207⟩, True.intro⟩, True.intro⟩, step293208⟩, True.intro⟩, True.intro⟩, step293209⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128183 : Forces 13 101 11 [1,3,0,8,6,0,10,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step202663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202664⟩, True.intro⟩, True.intro⟩, step202665⟩, True.intro⟩, True.intro⟩, step202666⟩, step202667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202668 : Forces 13 101 12 [1,3,0,8,6,0,0,5,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step202669 : Forces 13 101 12 [1,3,11,8,6,0,0,5,10,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step293210 : Forces 13 101 13 [1,3,0,8,6,11,0,5,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step293211 : Forces 13 101 13 [1,3,12,8,6,11,0,5,10,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step293212 : Forces 13 101 13 [1,3,0,8,6,11,12,5,10,0,7,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step371654 : Forces 13 101 14 [1,3,0,8,6,11,0,5,10,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step371655 : Forces 13 101 14 [1,3,13,8,6,11,0,5,10,12,7,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step371656 : Forces 13 101 14 [1,3,0,8,6,11,13,5,10,12,7,2] [] Required := by
  refine collision 5 8 8 11 29 ?_
  decide +kernel

theorem step293213 : Forces 13 101 13 [1,3,0,8,6,11,0,5,10,12,7,2] [] Required := by
  refine splitGap ?_ step371654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371655⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371656⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202670 : Forces 13 101 12 [1,3,0,8,6,11,0,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step293210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293211⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293212⟩, True.intro⟩, True.intro⟩, step293213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293214 : Forces 13 101 13 [1,3,0,8,6,0,11,5,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step293215 : Forces 13 101 13 [1,3,12,8,6,0,11,5,10,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step293216 : Forces 13 101 13 [1,3,0,8,6,12,11,5,10,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step293217 : Forces 13 101 13 [1,3,0,8,6,0,11,5,10,12,7,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step202671 : Forces 13 101 12 [1,3,0,8,6,0,11,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step293214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293215⟩, True.intro⟩, True.intro⟩, step293216⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293218 : Forces 13 101 13 [1,3,0,8,6,0,0,5,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step293219 : Forces 13 101 13 [1,3,12,8,6,0,0,5,10,11,7,2] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step293220 : Forces 13 101 13 [1,3,0,8,6,12,0,5,10,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step293221 : Forces 13 101 13 [1,3,0,8,6,0,12,5,10,11,7,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step202672 : Forces 13 101 12 [1,3,0,8,6,0,0,5,10,11,7,2] [] Required := by
  refine splitGap ?_ step293218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293219⟩, True.intro⟩, True.intro⟩, step293220⟩, step293221⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128184 : Forces 13 101 11 [1,3,0,8,6,0,0,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step202668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202669⟩, True.intro⟩, True.intro⟩, step202670⟩, step202671⟩, True.intro⟩, True.intro⟩, step202672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202673 : Forces 13 101 12 [1,3,0,8,6,0,0,5,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step202674 : Forces 13 101 12 [1,3,11,8,6,0,0,5,0,10,7,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step202675 : Forces 13 101 12 [1,3,0,8,6,11,0,5,0,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step293222 : Forces 13 101 13 [1,3,0,8,6,0,11,5,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step293223 : Forces 13 101 13 [1,3,12,8,6,0,11,5,0,10,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step371657 : Forces 13 101 14 [1,3,0,8,6,12,11,5,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step371658 : Forces 13 101 14 [1,3,13,8,6,12,11,5,0,10,7,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step371659 : Forces 13 101 14 [1,3,0,8,6,12,11,5,13,10,7,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step293224 : Forces 13 101 13 [1,3,0,8,6,12,11,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step371657 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371658⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371659⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293225 : Forces 13 101 13 [1,3,0,8,6,0,11,5,12,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step202676 : Forces 13 101 12 [1,3,0,8,6,0,11,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step293222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293223⟩, True.intro⟩, True.intro⟩, step293224⟩, True.intro⟩, True.intro⟩, step293225⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293226 : Forces 13 101 13 [1,3,0,8,6,0,0,5,11,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step293227 : Forces 13 101 13 [1,3,12,8,6,0,0,5,11,10,7,2] [] Required := by
  refine collision 0 5 8 12 30 ?_
  decide +kernel

theorem step293228 : Forces 13 101 13 [1,3,0,8,6,12,0,5,11,10,7,2] [] Required := by
  refine collision 3 6 7 10 26 ?_
  decide +kernel

theorem step293229 : Forces 13 101 13 [1,3,0,8,6,0,12,5,11,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step202677 : Forces 13 101 12 [1,3,0,8,6,0,0,5,11,10,7,2] [] Required := by
  refine splitGap ?_ step293226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293227⟩, True.intro⟩, True.intro⟩, step293228⟩, step293229⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128185 : Forces 13 101 11 [1,3,0,8,6,0,0,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step202673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202674⟩, True.intro⟩, True.intro⟩, step202675⟩, step202676⟩, True.intro⟩, step202677⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70501 : Forces 13 101 10 [1,3,0,8,6,0,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step128180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128181⟩, True.intro⟩, True.intro⟩, step128182⟩, step128183⟩, True.intro⟩, step128184⟩, step128185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32883 : Forces 13 101 9 [1,3,0,8,6,0,0,5,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step70501
  decide +kernel

theorem step128186 : Forces 13 101 11 [1,3,0,0,6,8,0,5,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step128187 : Forces 13 101 11 [1,3,10,0,6,8,0,5,0,0,7,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step202678 : Forces 13 101 12 [1,3,0,10,6,8,0,5,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step202679 : Forces 13 101 12 [1,3,11,10,6,8,0,5,0,0,7,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step202680 : Forces 13 101 12 [1,3,0,10,6,8,11,5,0,0,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step202681 : Forces 13 101 12 [1,3,0,10,6,8,0,5,11,0,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step293230 : Forces 13 101 13 [1,3,0,10,6,8,0,5,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step293231 : Forces 13 101 13 [1,3,12,10,6,8,0,5,0,11,7,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step293232 : Forces 13 101 13 [1,3,0,10,6,8,12,5,0,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step371660 : Forces 13 101 14 [1,3,0,10,6,8,0,5,12,11,7,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step371661 : Forces 13 101 14 [1,3,13,10,6,8,0,5,12,11,7,2] [] Required := by
  refine collision 1 5 8 12 32 ?_
  decide +kernel

theorem step371662 : Forces 13 101 14 [1,3,0,10,6,8,13,5,12,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step293233 : Forces 13 101 13 [1,3,0,10,6,8,0,5,12,11,7,2] [] Required := by
  refine splitGap ?_ step371660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371661⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371662⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202682 : Forces 13 101 12 [1,3,0,10,6,8,0,5,0,11,7,2] [] Required := by
  refine splitGap ?_ step293230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293231⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293232⟩, True.intro⟩, step293233⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128188 : Forces 13 101 11 [1,3,0,10,6,8,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step202678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202679⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202680⟩, True.intro⟩, step202681⟩, step202682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202683 : Forces 13 101 12 [1,3,0,0,6,8,10,5,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step202684 : Forces 13 101 12 [1,3,11,0,6,8,10,5,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step293234 : Forces 13 101 13 [1,3,0,11,6,8,10,5,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step293235 : Forces 13 101 13 [1,3,12,11,6,8,10,5,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step293236 : Forces 13 101 13 [1,3,0,11,6,8,10,5,12,0,7,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step371663 : Forces 13 101 14 [1,3,0,11,6,8,10,5,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step371664 : Forces 13 101 14 [1,3,13,11,6,8,10,5,0,12,7,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step371665 : Forces 13 101 14 [1,3,0,11,6,8,10,5,13,12,7,2] [] Required := by
  refine collision 3 6 8 10 25 ?_
  decide +kernel

theorem step293237 : Forces 13 101 13 [1,3,0,11,6,8,10,5,0,12,7,2] [] Required := by
  refine splitGap ?_ step371663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371664⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371665⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202685 : Forces 13 101 12 [1,3,0,11,6,8,10,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step293234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293235⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293236⟩, step293237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293238 : Forces 13 101 13 [1,3,0,0,6,8,10,5,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step293239 : Forces 13 101 13 [1,3,12,0,6,8,10,5,11,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step293240 : Forces 13 101 13 [1,3,0,12,6,8,10,5,11,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step293241 : Forces 13 101 13 [1,3,0,0,6,8,10,5,11,12,7,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step202686 : Forces 13 101 12 [1,3,0,0,6,8,10,5,11,0,7,2] [] Required := by
  refine splitGap ?_ step293238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293239⟩, step293240⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202687 : Forces 13 101 12 [1,3,0,0,6,8,10,5,0,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step128189 : Forces 13 101 11 [1,3,0,0,6,8,10,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step202683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202684⟩, step202685⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202686⟩, step202687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202688 : Forces 13 101 12 [1,3,0,0,6,8,0,5,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step202689 : Forces 13 101 12 [1,3,11,0,6,8,0,5,10,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step293242 : Forces 13 101 13 [1,3,0,11,6,8,0,5,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step293243 : Forces 13 101 13 [1,3,12,11,6,8,0,5,10,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step293244 : Forces 13 101 13 [1,3,0,11,6,8,12,5,10,0,7,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step371666 : Forces 13 101 14 [1,3,0,11,6,8,0,5,10,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step371667 : Forces 13 101 14 [1,3,13,11,6,8,0,5,10,12,7,2] [] Required := by
  refine collision 0 5 7 11 34 ?_
  decide +kernel

theorem step371668 : Forces 13 101 14 [1,3,0,11,6,8,13,5,10,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step293245 : Forces 13 101 13 [1,3,0,11,6,8,0,5,10,12,7,2] [] Required := by
  refine splitGap ?_ step371666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step371667⟩, True.intro⟩, True.intro⟩, True.intro⟩, step371668⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202690 : Forces 13 101 12 [1,3,0,11,6,8,0,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step293242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293243⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293244⟩, True.intro⟩, True.intro⟩, step293245⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293246 : Forces 13 101 13 [1,3,0,0,6,8,11,5,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step293247 : Forces 13 101 13 [1,3,12,0,6,8,11,5,10,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step293248 : Forces 13 101 13 [1,3,0,12,6,8,11,5,10,0,7,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step293249 : Forces 13 101 13 [1,3,0,0,6,8,11,5,10,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step202691 : Forces 13 101 12 [1,3,0,0,6,8,11,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step293246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293247⟩, step293248⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293249⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293250 : Forces 13 101 13 [1,3,0,0,6,8,0,5,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step293251 : Forces 13 101 13 [1,3,12,0,6,8,0,5,10,11,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step293252 : Forces 13 101 13 [1,3,0,12,6,8,0,5,10,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step293253 : Forces 13 101 13 [1,3,0,0,6,8,12,5,10,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step202692 : Forces 13 101 12 [1,3,0,0,6,8,0,5,10,11,7,2] [] Required := by
  refine splitGap ?_ step293250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293251⟩, step293252⟩, True.intro⟩, True.intro⟩, step293253⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128190 : Forces 13 101 11 [1,3,0,0,6,8,0,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step202688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202689⟩, step202690⟩, True.intro⟩, True.intro⟩, step202691⟩, True.intro⟩, True.intro⟩, step202692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202693 : Forces 13 101 12 [1,3,0,0,6,8,0,5,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step202694 : Forces 13 101 12 [1,3,11,0,6,8,0,5,0,10,7,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step202695 : Forces 13 101 12 [1,3,0,11,6,8,0,5,0,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step202696 : Forces 13 101 12 [1,3,0,0,6,8,11,5,0,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step293254 : Forces 13 101 13 [1,3,0,0,6,8,0,5,11,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step293255 : Forces 13 101 13 [1,3,12,0,6,8,0,5,11,10,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step293256 : Forces 13 101 13 [1,3,0,12,6,8,0,5,11,10,7,2] [] Required := by
  refine collision 3 6 7 10 26 ?_
  decide +kernel

theorem step293257 : Forces 13 101 13 [1,3,0,0,6,8,12,5,11,10,7,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step202697 : Forces 13 101 12 [1,3,0,0,6,8,0,5,11,10,7,2] [] Required := by
  refine splitGap ?_ step293254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293255⟩, step293256⟩, True.intro⟩, True.intro⟩, step293257⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128191 : Forces 13 101 11 [1,3,0,0,6,8,0,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step202693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202694⟩, step202695⟩, True.intro⟩, True.intro⟩, step202696⟩, True.intro⟩, step202697⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70502 : Forces 13 101 10 [1,3,0,0,6,8,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step128186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128187⟩, step128188⟩, True.intro⟩, True.intro⟩, step128189⟩, True.intro⟩, step128190⟩, step128191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32884 : Forces 13 101 9 [1,3,0,0,6,8,0,5,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step70502
  decide +kernel

theorem step128192 : Forces 13 101 11 [1,3,0,0,6,0,8,5,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step128193 : Forces 13 101 11 [1,3,10,0,6,0,8,5,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step202698 : Forces 13 101 12 [1,3,0,10,6,0,8,5,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step293258 : Forces 13 101 13 [1,3,11,10,6,0,8,5,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step293259 : Forces 13 101 13 [1,3,11,10,6,12,8,5,0,0,7,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step293260 : Forces 13 101 13 [1,3,11,10,6,0,8,5,12,0,7,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step293261 : Forces 13 101 13 [1,3,11,10,6,0,8,5,0,12,7,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step202699 : Forces 13 101 12 [1,3,11,10,6,0,8,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step293258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293259⟩, True.intro⟩, True.intro⟩, step293260⟩, step293261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293262 : Forces 13 101 13 [1,3,0,10,6,11,8,5,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step293263 : Forces 13 101 13 [1,3,12,10,6,11,8,5,0,0,7,2] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step293264 : Forces 13 101 13 [1,3,0,10,6,11,8,5,12,0,7,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step293265 : Forces 13 101 13 [1,3,0,10,6,11,8,5,0,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step202700 : Forces 13 101 12 [1,3,0,10,6,11,8,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step293262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293263⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293264⟩, step293265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202701 : Forces 13 101 12 [1,3,0,10,6,0,8,5,11,0,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step293266 : Forces 13 101 13 [1,3,0,10,6,0,8,5,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step293267 : Forces 13 101 13 [1,3,12,10,6,0,8,5,0,11,7,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step293268 : Forces 13 101 13 [1,3,0,10,6,12,8,5,0,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step415384 : Forces 13 101 15 [1,3,0,10,6,0,8,5,12,11,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step415385 : Forces 13 101 15 [1,3,14,10,6,0,8,5,12,11,7,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step415386 : Forces 13 101 15 [1,3,0,10,6,14,8,5,12,11,7,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step371669 : Forces 13 101 14 [1,3,0,10,6,0,8,5,12,11,7,2] [] Required := by
  refine splitGap ?_ step415384 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415385⟩, True.intro⟩, True.intro⟩, step415386⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293269 : Forces 13 101 13 [1,3,0,10,6,0,8,5,12,11,7,2] [] Required := by
  refine advance 6 8 ?_ step371669
  decide +kernel

theorem step202702 : Forces 13 101 12 [1,3,0,10,6,0,8,5,0,11,7,2] [] Required := by
  refine splitGap ?_ step293266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293267⟩, True.intro⟩, True.intro⟩, step293268⟩, True.intro⟩, True.intro⟩, step293269⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128194 : Forces 13 101 11 [1,3,0,10,6,0,8,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step202698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202699⟩, True.intro⟩, True.intro⟩, step202700⟩, True.intro⟩, True.intro⟩, step202701⟩, step202702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202703 : Forces 13 101 12 [1,3,0,0,6,10,8,5,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step202704 : Forces 13 101 12 [1,3,11,0,6,10,8,5,0,0,7,2] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step293270 : Forces 13 101 13 [1,3,0,11,6,10,8,5,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step293271 : Forces 13 101 13 [1,3,12,11,6,10,8,5,0,0,7,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step293272 : Forces 13 101 13 [1,3,0,11,6,10,8,5,12,0,7,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step415387 : Forces 13 101 15 [1,3,0,11,6,10,8,5,0,12,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415388 : Forces 13 101 15 [1,3,14,11,6,10,8,5,0,12,7,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step415389 : Forces 13 101 15 [1,3,0,11,6,10,8,5,14,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step371670 : Forces 13 101 14 [1,3,0,11,6,10,8,5,0,12,7,2] [] Required := by
  refine splitGap ?_ step415387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415388⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415389⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293273 : Forces 13 101 13 [1,3,0,11,6,10,8,5,0,12,7,2] [] Required := by
  refine advance 6 8 ?_ step371670
  decide +kernel

theorem step202705 : Forces 13 101 12 [1,3,0,11,6,10,8,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step293270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293271⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293272⟩, step293273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202706 : Forces 13 101 12 [1,3,0,0,6,10,8,5,11,0,7,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step202707 : Forces 13 101 12 [1,3,0,0,6,10,8,5,0,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step128195 : Forces 13 101 11 [1,3,0,0,6,10,8,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step202703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202704⟩, step202705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202706⟩, step202707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202708 : Forces 13 101 12 [1,3,0,0,6,0,8,5,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step202709 : Forces 13 101 12 [1,3,11,0,6,0,8,5,10,0,7,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step293274 : Forces 13 101 13 [1,3,0,11,6,0,8,5,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step293275 : Forces 13 101 13 [1,3,12,11,6,0,8,5,10,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step293276 : Forces 13 101 13 [1,3,0,11,6,12,8,5,10,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step293277 : Forces 13 101 13 [1,3,0,11,6,0,8,5,10,12,7,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step202710 : Forces 13 101 12 [1,3,0,11,6,0,8,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step293274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293275⟩, True.intro⟩, True.intro⟩, step293276⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293278 : Forces 13 101 13 [1,3,0,0,6,11,8,5,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step293279 : Forces 13 101 13 [1,3,12,0,6,11,8,5,10,0,7,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step293280 : Forces 13 101 13 [1,3,0,12,6,11,8,5,10,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step293281 : Forces 13 101 13 [1,3,0,0,6,11,8,5,10,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step202711 : Forces 13 101 12 [1,3,0,0,6,11,8,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step293278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293279⟩, step293280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202712 : Forces 13 101 12 [1,3,0,0,6,0,8,5,10,11,7,2] [] Required := by
  refine priced 9999 [(476,p 0x992628f2c518828c2),(476,p 0x990628d2c518828c2),(477,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step128196 : Forces 13 101 11 [1,3,0,0,6,0,8,5,10,0,7,2] [] Required := by
  refine splitGap ?_ step202708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202709⟩, step202710⟩, True.intro⟩, step202711⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202713 : Forces 13 101 12 [1,3,0,0,6,0,8,5,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step293282 : Forces 13 101 13 [1,3,11,0,6,0,8,5,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step293283 : Forces 13 101 13 [1,3,11,12,6,0,8,5,0,10,7,2] [] Required := by
  refine priced 1 [(1,p 0x94a4318c)] ?_
  decide +kernel

theorem step293284 : Forces 13 101 13 [1,3,11,0,6,12,8,5,0,10,7,2] [] Required := by
  refine priced 2 [(1,p 0x4c94a02908)] ?_
  decide +kernel

theorem step293285 : Forces 13 101 13 [1,3,11,0,6,0,8,5,12,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step202714 : Forces 13 101 12 [1,3,11,0,6,0,8,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step293282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step293283⟩, True.intro⟩, step293284⟩, True.intro⟩, True.intro⟩, step293285⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202715 : Forces 13 101 12 [1,3,0,11,6,0,8,5,0,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step202716 : Forces 13 101 12 [1,3,0,0,6,11,8,5,0,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step202717 : Forces 13 101 12 [1,3,0,0,6,0,8,5,11,10,7,2] [] Required := by
  refine priced 9 [(1,p 0x992628d2c518828c2)] ?_
  decide +kernel

theorem step128197 : Forces 13 101 11 [1,3,0,0,6,0,8,5,0,10,7,2] [] Required := by
  refine splitGap ?_ step202713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202714⟩, step202715⟩, True.intro⟩, step202716⟩, True.intro⟩, True.intro⟩, step202717⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70503 : Forces 13 101 10 [1,3,0,0,6,0,8,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step128192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128193⟩, step128194⟩, True.intro⟩, step128195⟩, True.intro⟩, True.intro⟩, step128196⟩, step128197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32885 : Forces 13 101 9 [1,3,0,0,6,0,8,5,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step70503
  decide +kernel

theorem step128198 : Forces 13 101 11 [1,3,0,0,6,0,0,5,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step128199 : Forces 13 101 11 [1,3,10,0,6,0,0,5,8,0,7,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step202718 : Forces 13 101 12 [1,3,0,10,6,0,0,5,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step202719 : Forces 13 101 12 [1,3,11,10,6,0,0,5,8,0,7,2] [] Required := by
  refine priced 10003 [(1429,p 0x19314914a4134473143188),(1428,p 0x1e318c)] ?_
  decide +kernel

theorem step293286 : Forces 13 101 13 [1,3,0,10,6,11,0,5,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step293287 : Forces 13 101 13 [1,3,12,10,6,11,0,5,8,0,7,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step293288 : Forces 13 101 13 [1,3,0,10,6,11,12,5,8,0,7,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step293289 : Forces 13 101 13 [1,3,0,10,6,11,0,5,8,12,7,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step202720 : Forces 13 101 12 [1,3,0,10,6,11,0,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step293286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293287⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293288⟩, True.intro⟩, True.intro⟩, step293289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202721 : Forces 13 101 12 [1,3,0,10,6,0,11,5,8,0,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step293290 : Forces 13 101 13 [1,3,0,10,6,0,0,5,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step293291 : Forces 13 101 13 [1,3,12,10,6,0,0,5,8,11,7,2] [] Required := by
  refine collision 2 5 8 12 28 ?_
  decide +kernel

theorem step293292 : Forces 13 101 13 [1,3,0,10,6,12,0,5,8,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step293293 : Forces 13 101 13 [1,3,0,10,6,0,12,5,8,11,7,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step202722 : Forces 13 101 12 [1,3,0,10,6,0,0,5,8,11,7,2] [] Required := by
  refine splitGap ?_ step293290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293291⟩, True.intro⟩, True.intro⟩, step293292⟩, step293293⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128200 : Forces 13 101 11 [1,3,0,10,6,0,0,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step202718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202719⟩, True.intro⟩, True.intro⟩, step202720⟩, step202721⟩, True.intro⟩, True.intro⟩, step202722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202723 : Forces 13 101 12 [1,3,0,0,6,10,0,5,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step293294 : Forces 13 101 13 [1,3,11,0,6,10,0,5,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step293295 : Forces 13 101 13 [1,3,11,12,6,10,0,5,8,0,7,2] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c939841ca),(1,p 0x39ce)] ?_
  decide +kernel

theorem step293296 : Forces 13 101 13 [1,3,11,0,6,10,12,5,8,0,7,2] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step449674 : Forces 13 101 18 [1,3,11,0,6,10,0,5,8,12,7,2] [17] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step449675 : Forces 13 101 18 [1,3,11,17,6,10,0,5,8,12,7,2] [] Required := by
  refine collision 2 5 7 12 34 ?_
  decide +kernel

theorem step449676 : Forces 13 101 18 [1,3,11,0,6,10,17,5,8,12,7,2] [] Required := by
  refine collision 5 7 8 11 27 ?_
  decide +kernel

theorem step446074 : Forces 13 101 17 [1,3,11,0,6,10,0,5,8,12,7,2] [] Required := by
  refine splitGap ?_ step449674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449675⟩, True.intro⟩, True.intro⟩, step449676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step436914 : Forces 13 101 16 [1,3,11,0,6,10,0,5,8,12,7,2] [] Required := by
  refine advance 4 6 ?_ step446074
  decide +kernel

theorem step415390 : Forces 13 101 15 [1,3,11,0,6,10,0,5,8,12,7,2] [] Required := by
  refine advance 0 3 ?_ step436914
  decide +kernel

theorem step371671 : Forces 13 101 14 [1,3,11,0,6,10,0,5,8,12,7,2] [] Required := by
  refine advance 1 3 ?_ step415390
  decide +kernel

theorem step293297 : Forces 13 101 13 [1,3,11,0,6,10,0,5,8,12,7,2] [] Required := by
  refine advance 7 9 ?_ step371671
  decide +kernel

theorem step202724 : Forces 13 101 12 [1,3,11,0,6,10,0,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step293294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step293295⟩, True.intro⟩, True.intro⟩, step293296⟩, True.intro⟩, True.intro⟩, step293297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293298 : Forces 13 101 13 [1,3,0,11,6,10,0,5,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step293299 : Forces 13 101 13 [1,3,12,11,6,10,0,5,8,0,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step293300 : Forces 13 101 13 [1,3,0,11,6,10,12,5,8,0,7,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step293301 : Forces 13 101 13 [1,3,0,11,6,10,0,5,8,12,7,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step202725 : Forces 13 101 12 [1,3,0,11,6,10,0,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step293298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293299⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293300⟩, True.intro⟩, True.intro⟩, step293301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202726 : Forces 13 101 12 [1,3,0,0,6,10,11,5,8,0,7,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step293302 : Forces 13 101 13 [1,3,0,0,6,10,0,5,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step293303 : Forces 13 101 13 [1,3,12,0,6,10,0,5,8,11,7,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step293304 : Forces 13 101 13 [1,3,0,12,6,10,0,5,8,11,7,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step293305 : Forces 13 101 13 [1,3,0,0,6,10,12,5,8,11,7,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step202727 : Forces 13 101 12 [1,3,0,0,6,10,0,5,8,11,7,2] [] Required := by
  refine splitGap ?_ step293302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293303⟩, step293304⟩, True.intro⟩, True.intro⟩, step293305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128201 : Forces 13 101 11 [1,3,0,0,6,10,0,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step202723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202724⟩, step202725⟩, True.intro⟩, True.intro⟩, step202726⟩, True.intro⟩, True.intro⟩, step202727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202728 : Forces 13 101 12 [1,3,0,0,6,0,10,5,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step202729 : Forces 13 101 12 [1,3,11,0,6,0,10,5,8,0,7,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step293306 : Forces 13 101 13 [1,3,0,11,6,0,10,5,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step293307 : Forces 13 101 13 [1,3,12,11,6,0,10,5,8,0,7,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step293308 : Forces 13 101 13 [1,3,0,11,6,12,10,5,8,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step293309 : Forces 13 101 13 [1,3,0,11,6,0,10,5,8,12,7,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step202730 : Forces 13 101 12 [1,3,0,11,6,0,10,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step293306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293307⟩, True.intro⟩, True.intro⟩, step293308⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293310 : Forces 13 101 13 [1,3,0,0,6,11,10,5,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step293311 : Forces 13 101 13 [1,3,12,0,6,11,10,5,8,0,7,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step293312 : Forces 13 101 13 [1,3,0,12,6,11,10,5,8,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step293313 : Forces 13 101 13 [1,3,0,0,6,11,10,5,8,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step202731 : Forces 13 101 12 [1,3,0,0,6,11,10,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step293310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293311⟩, step293312⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202732 : Forces 13 101 12 [1,3,0,0,6,0,10,5,8,11,7,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step128202 : Forces 13 101 11 [1,3,0,0,6,0,10,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step202728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202729⟩, step202730⟩, True.intro⟩, step202731⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202733 : Forces 13 101 12 [1,3,0,0,6,0,0,5,8,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step202734 : Forces 13 101 12 [1,3,11,0,6,0,0,5,8,10,7,2] [] Required := by
  refine priced 9998 [(833,p 0x1344731468a41852082902),(2500,p 0x113463142108)] ?_
  decide +kernel

theorem step202735 : Forces 13 101 12 [1,3,0,11,6,0,0,5,8,10,7,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step202736 : Forces 13 101 12 [1,3,0,0,6,11,0,5,8,10,7,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step202737 : Forces 13 101 12 [1,3,0,0,6,0,11,5,8,10,7,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step128203 : Forces 13 101 11 [1,3,0,0,6,0,0,5,8,10,7,2] [] Required := by
  refine splitGap ?_ step202733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202734⟩, step202735⟩, True.intro⟩, step202736⟩, step202737⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70504 : Forces 13 101 10 [1,3,0,0,6,0,0,5,8,0,7,2] [] Required := by
  refine splitGap ?_ step128198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128199⟩, step128200⟩, True.intro⟩, step128201⟩, step128202⟩, True.intro⟩, True.intro⟩, step128203⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32886 : Forces 13 101 9 [1,3,0,0,6,0,0,5,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step70504
  decide +kernel

theorem step128204 : Forces 13 101 11 [1,3,0,0,6,0,0,5,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step128205 : Forces 13 101 11 [1,3,10,0,6,0,0,5,0,8,7,2] [] Required := by
  refine priced 2 [(1,p 0x99294113463142908)] ?_
  decide +kernel

theorem step202738 : Forces 13 101 12 [1,3,0,10,6,0,0,5,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step202739 : Forces 13 101 12 [1,3,11,10,6,0,0,5,0,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step202740 : Forces 13 101 12 [1,3,0,10,6,11,0,5,0,8,7,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step202741 : Forces 13 101 12 [1,3,0,10,6,0,11,5,0,8,7,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step202742 : Forces 13 101 12 [1,3,0,10,6,0,0,5,11,8,7,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step128206 : Forces 13 101 11 [1,3,0,10,6,0,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step202738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202739⟩, True.intro⟩, True.intro⟩, step202740⟩, step202741⟩, True.intro⟩, step202742⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202743 : Forces 13 101 12 [1,3,0,0,6,10,0,5,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step202744 : Forces 13 101 12 [1,3,11,0,6,10,0,5,0,8,7,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step202745 : Forces 13 101 12 [1,3,0,11,6,10,0,5,0,8,7,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step202746 : Forces 13 101 12 [1,3,0,0,6,10,11,5,0,8,7,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step202747 : Forces 13 101 12 [1,3,0,0,6,10,0,5,11,8,7,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step128207 : Forces 13 101 11 [1,3,0,0,6,10,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step202743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202744⟩, step202745⟩, True.intro⟩, True.intro⟩, step202746⟩, True.intro⟩, step202747⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128208 : Forces 13 101 11 [1,3,0,0,6,0,10,5,0,8,7,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step128209 : Forces 13 101 11 [1,3,0,0,6,0,0,5,10,8,7,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step70505 : Forces 13 101 10 [1,3,0,0,6,0,0,5,0,8,7,2] [] Required := by
  refine splitGap ?_ step128204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128205⟩, step128206⟩, True.intro⟩, step128207⟩, step128208⟩, True.intro⟩, step128209⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32887 : Forces 13 101 9 [1,3,0,0,6,0,0,5,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step70505
  decide +kernel

theorem step14594 : Forces 13 101 8 [1,3,0,0,6,0,0,5,0,0,7,2] [] Required := by
  refine splitGap ?_ step32881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32882⟩, step32883⟩, True.intro⟩, step32884⟩, step32885⟩, True.intro⟩, step32886⟩, step32887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14595 : Forces 13 101 8 [1,3,0,0,0,6,0,5,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965931282649cc44f2c518828c2),(1,p 0x1965925282641cc3cd24418820c2),(1,p 0x1965325282239cc34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
