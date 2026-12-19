import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7602 : Forces 14 118 9 [1,3,0,0,0,0,6,5,0,0,7,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166db2d2814939344f34518828c2),(2,p 0x366b166d529281293913cd24418820c2),(2,p 0x1b358b2a992940f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step7603 : Forces 14 118 9 [1,3,8,0,0,0,6,5,0,0,7,0,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step15678 : Forces 14 118 10 [1,3,0,8,0,0,6,5,0,0,7,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b36d96940a49c9a2394834518828c2),(2,p 0x1b358b36a94940949c89e314824418820c2),(2,p 0x366b1655325281e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step15679 : Forces 14 118 10 [1,3,9,8,0,0,6,5,0,0,7,0,2] [] Required := by
  refine priced 10002 [(517,p 0xd9ac59b6cb4a0524e4d11ca40c51852882942),(62,p 0xd9ac59b5ca4a04a4e4511ca40a51852882942),(27,p 0xd9ac59b5ca4a04a4e44f18a40a51852882942),(418,p 0x1b358b36b94940949c89e3148),(27,p 0x1b358b36b92940949c79e3148),(10,p 0xd9ac5994c94a079a3148),(99,p 0xd9ac5974c94a079a2948),(275,p 0x366b1655325281e314a),(89,p 0x366b1655325281a314a),(10,p 0xd9ac59525291a294a),(179,p 0x366b1625291a294a)] ?_
  decide +kernel

theorem step15680 : Forces 14 118 10 [1,3,0,8,9,0,6,5,0,0,7,0,2] [] Required := by
  refine priced 9 [(1,p 0xd9ac59b5cb4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step15681 : Forces 14 118 10 [1,3,0,8,0,9,6,5,0,0,7,0,2] [] Required := by
  refine priced 10000 [(886,p 0xd9ac59b5ca4a04a4e25262239482c418820c2),(380,p 0xd9ac59b5ca4a04a4e25261e314824418820c2),(126,p 0x6cd62cdaa525025271e314824418820c2),(127,p 0x6cd62cbaa4a5025271a294824418820c2)] ?_
  decide +kernel

theorem step15682 : Forces 14 118 10 [1,3,0,8,0,0,6,5,9,0,7,0,2] [] Required := by
  refine priced 10002 [(667,p 0xd9ac59b354916a40b51c9a641482c518828c2),(666,p 0x366b165ca52489a294824418820c2)] ?_
  decide +kernel

theorem step15683 : Forces 14 118 10 [1,3,0,8,0,0,6,5,0,9,7,0,2] [] Required := by
  refine priced 10002 [(175,p 0xd9ac58d628d9a940c49caa241482c518828c2),(351,p 0xd9ac58d628b96940a49c8a239482c518828c2),(878,p 0xd9ac58d628a94940949c89e314824418820c2),(175,p 0xd630294a)] ?_
  decide +kernel

theorem step15684 : Forces 14 118 10 [1,3,0,8,0,0,6,5,0,0,7,9,2] [] Required := by
  refine collision 6 8 11 13 11 ?_
  decide +kernel

theorem step7604 : Forces 14 118 9 [1,3,0,8,0,0,6,5,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step15678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15679⟩, True.intro⟩, step15680⟩, step15681⟩, True.intro⟩, True.intro⟩, step15682⟩, step15683⟩, True.intro⟩, step15684⟩, True.intro⟩
  decide +kernel

theorem step15685 : Forces 14 118 10 [1,3,0,0,8,0,6,5,0,0,7,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b36d96940a49c990628f34518828c2),(2,p 0x1b358b36a94940949c88e628d24418820c2),(2,p 0xd9ac5954c94a078c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step15686 : Forces 14 118 10 [1,3,9,0,8,0,6,5,0,0,7,0,2] [] Required := by
  refine priced 10003 [(606,p 0xd9ac59b5cb4a0524e4c831468a41852082902),(455,p 0xd9ac59b5ca4a04a4e44831468a41852082902),(454,p 0x6cd62cba64a503c63142108),(76,p 0x366b1655325281e318a),(379,p 0xd9ac5954c94a0318c)] ?_
  decide +kernel

theorem step15687 : Forces 14 118 10 [1,3,0,9,8,0,6,5,0,0,7,0,2] [] Required := by
  refine priced 9 [(1,p 0xd9ac59b5cb4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step15688 : Forces 14 118 10 [1,3,0,0,8,9,6,5,0,0,7,0,2] [] Required := by
  refine priced 10004 [(365,p 0xd9ac59b6cd4a05a4e292612929134618830c2),(156,p 0xd9ac59b5ca4a04a4e252612929134618830c2),(208,p 0x366b166d5252812938d1c318818c2),(1042,p 0x1b358b2e992940b1c318818c2)] ?_
  decide +kernel

theorem step15689 : Forces 14 118 10 [1,3,0,0,8,0,6,5,9,0,7,0,2] [] Required := by
  refine priced 10000 [(845,p 0xd9ac59b354916a40a51c992628f2c518828c2),(282,p 0xd9ac58a52878c628b24318818c2),(141,p 0xd9ac58a52878c628b1c318818c2),(140,p 0x366b16294a0c630b1c318818c2),(141,p 0x366b16294a0c63091c318818c2)] ?_
  decide +kernel

theorem step15690 : Forces 14 118 10 [1,3,0,0,8,0,6,5,0,9,7,0,2] [] Required := by
  refine priced 10000 [(185,p 0xd9ac58d628d96940a49c990628f2c518828c2),(371,p 0xd9ac58d628c96940a49c890628f2c518828c2),(370,p 0xd9ac58d628b96940a49c890628d2c518828c2),(555,p 0x6cd62c6b145494a088e628b1c318818c2)] ?_
  decide +kernel

theorem step15691 : Forces 14 118 10 [1,3,0,0,8,0,6,5,0,0,7,9,2] [] Required := by
  refine collision 6 8 11 13 11 ?_
  decide +kernel

theorem step7605 : Forces 14 118 9 [1,3,0,0,8,0,6,5,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step15685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15686⟩, step15687⟩, True.intro⟩, step15688⟩, True.intro⟩, True.intro⟩, step15689⟩, step15690⟩, True.intro⟩, step15691⟩, True.intro⟩
  decide +kernel

theorem step7606 : Forces 14 118 9 [1,3,0,0,0,8,6,5,0,0,7,0,2] [] Required := by
  refine priced 9999 [(76,p 0x1b358b36d9a940d49c5a4c55344818840c2),(229,p 0x1b358b36c96940a49c4a4c4512c418820c2),(39,p 0x1b358b36b94940949c4a4c4512c418820c2),(229,p 0x1b358b36b94940949c4a4c44f24418820c2),(648,p 0xd9ac59b54a4a04a4e3cd24418820c2),(497,p 0x6cd62caa64a503491c318818c2)] ?_
  decide +kernel

theorem step7607 : Forces 14 118 9 [1,3,0,0,0,0,6,5,8,0,7,0,2] [] Required := by
  refine priced 16 [(1,p 0x1b358b366a922d4816a3934d12c518828c2),(1,p 0x6cd62cb94a4912cb24318818c2),(1,p 0x1b358b14a50f2cb1c318818c2)] ?_
  decide +kernel

theorem step7608 : Forces 14 118 9 [1,3,0,0,0,0,6,5,0,8,7,0,2] [] Required := by
  refine priced 10000 [(324,p 0x1b358b1ac5172d2814939144f2c518828c2),(96,p 0x1b358b1ac5172d2814939144d2c418820c2),(420,p 0x1b358b1ac5172d2814939144d24418820c2),(95,p 0x1b358b1ac51729281293913cd24418820c2),(401,p 0x1b358b1ac51529281293913cd24418820c2),(95,p 0x1b358b1ac51529281293913cb24418820c2),(115,p 0x6cd62c992940f3491c318818c2),(477,p 0xd630294a)] ?_
  decide +kernel

theorem step15692 : Forces 14 118 10 [1,3,0,0,0,0,6,5,0,0,7,8,2] [9] Required := by
  refine priced 58 [(4,p 0x6db2d2814939344f34518828c2),(2,p 0x6d529281293913cd24418820c2),(2,p 0x2a992940f3491c318818c2)] ?_
  decide +kernel

theorem step15693 : Forces 14 118 10 [1,3,9,0,0,0,6,5,0,0,7,8,2] [] Required := by
  refine priced 11 [(1,p 0x36a94940949c89e68841842082102),(1,p 0x174c94a079a2108),(1,p 0x174c94a06962108),(1,p 0x154c94a06962108)] ?_
  decide +kernel

theorem step93664 : Forces 14 118 13 [1,3,0,9,0,0,6,5,0,0,7,8,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step93665 : Forces 14 118 13 [1,3,12,9,0,0,6,5,0,0,7,8,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step136363 : Forces 14 118 14 [1,3,0,9,12,0,6,5,0,0,7,8,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step136364 : Forces 14 118 14 [1,3,13,9,12,0,6,5,0,0,7,8,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step162789 : Forces 14 118 15 [1,3,0,9,12,13,6,5,0,0,7,8,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step162790 : Forces 14 118 15 [1,3,14,9,12,13,6,5,0,0,7,8,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step162791 : Forces 14 118 15 [1,3,0,9,12,13,6,5,14,0,7,8,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step162792 : Forces 14 118 15 [1,3,0,9,12,13,6,5,0,14,7,8,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step136365 : Forces 14 118 14 [1,3,0,9,12,13,6,5,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step162789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162790⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162791⟩, step162792⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162793 : Forces 14 118 15 [1,3,0,9,12,0,6,5,13,0,7,8,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step162794 : Forces 14 118 15 [1,3,14,9,12,0,6,5,13,0,7,8,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step181270 : Forces 14 118 17 [1,3,0,9,12,14,6,5,13,0,7,8,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181271 : Forces 14 118 17 [1,3,16,9,12,14,6,5,13,0,7,8,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step181272 : Forces 14 118 17 [1,3,0,9,12,14,6,5,13,16,7,8,2] [] Required := by
  refine collision 3 8 8 13 46 ?_
  decide +kernel

theorem step174542 : Forces 14 118 16 [1,3,0,9,12,14,6,5,13,0,7,8,2] [] Required := by
  refine splitGap ?_ step181270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181271⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181272⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162795 : Forces 14 118 15 [1,3,0,9,12,14,6,5,13,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step174542
  decide +kernel

theorem step162796 : Forces 14 118 15 [1,3,0,9,12,0,6,5,13,14,7,8,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step136366 : Forces 14 118 14 [1,3,0,9,12,0,6,5,13,0,7,8,2] [] Required := by
  refine splitGap ?_ step162793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162794⟩, True.intro⟩, True.intro⟩, step162795⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162796⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162797 : Forces 14 118 15 [1,3,0,9,12,0,6,5,0,13,7,8,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step162798 : Forces 14 118 15 [1,3,14,9,12,0,6,5,0,13,7,8,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step162799 : Forces 14 118 15 [1,3,0,9,12,14,6,5,0,13,7,8,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step162800 : Forces 14 118 15 [1,3,0,9,12,0,6,5,14,13,7,8,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step136367 : Forces 14 118 14 [1,3,0,9,12,0,6,5,0,13,7,8,2] [] Required := by
  refine splitGap ?_ step162797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162798⟩, True.intro⟩, True.intro⟩, step162799⟩, True.intro⟩, True.intro⟩, step162800⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93666 : Forces 14 118 13 [1,3,0,9,12,0,6,5,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step136363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136364⟩, True.intro⟩, True.intro⟩, step136365⟩, True.intro⟩, True.intro⟩, step136366⟩, step136367⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136368 : Forces 14 118 14 [1,3,0,9,0,12,6,5,0,0,7,8,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step136369 : Forces 14 118 14 [1,3,13,9,0,12,6,5,0,0,7,8,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step162801 : Forces 14 118 15 [1,3,0,9,13,12,6,5,0,0,7,8,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step162802 : Forces 14 118 15 [1,3,14,9,13,12,6,5,0,0,7,8,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step162803 : Forces 14 118 15 [1,3,0,9,13,12,6,5,14,0,7,8,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step162804 : Forces 14 118 15 [1,3,0,9,13,12,6,5,0,14,7,8,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step136370 : Forces 14 118 14 [1,3,0,9,13,12,6,5,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step162801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162802⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162803⟩, step162804⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136371 : Forces 14 118 14 [1,3,0,9,0,12,6,5,13,0,7,8,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step136372 : Forces 14 118 14 [1,3,0,9,0,12,6,5,0,13,7,8,2] [] Required := by
  refine priced 10003 [(556,p 0x5ca4a0524e252622394824418820c2),(1111,p 0x2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step93667 : Forces 14 118 13 [1,3,0,9,0,12,6,5,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step136368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136369⟩, True.intro⟩, step136370⟩, True.intro⟩, True.intro⟩, True.intro⟩, step136371⟩, step136372⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93668 : Forces 14 118 13 [1,3,0,9,0,0,6,5,12,0,7,8,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step93669 : Forces 14 118 13 [1,3,0,9,0,0,6,5,0,12,7,8,2] [] Required := by
  refine priced 33 [(1,p 0xd98940b49c9a241482c518828c2),(4,p 0xa94940949c89e294824418820c2),(3,p 0x1a294a)] ?_
  decide +kernel

theorem step54010 : Forces 14 118 12 [1,3,0,9,0,0,6,5,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step93664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93665⟩, True.intro⟩, step93666⟩, step93667⟩, True.intro⟩, True.intro⟩, step93668⟩, step93669⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29264 : Forces 14 118 11 [1,3,0,9,0,0,6,5,0,0,7,8,2] [] Required := by
  refine advance 6 8 ?_ step54010
  decide +kernel

theorem step15694 : Forces 14 118 10 [1,3,0,9,0,0,6,5,0,0,7,8,2] [] Required := by
  refine advance 11 13 ?_ step29264
  decide +kernel

theorem step93670 : Forces 14 118 13 [1,3,0,0,9,0,6,5,0,0,7,8,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step93671 : Forces 14 118 13 [1,3,12,0,9,0,6,5,0,0,7,8,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step136373 : Forces 14 118 14 [1,3,0,12,9,0,6,5,0,0,7,8,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step136374 : Forces 14 118 14 [1,3,13,12,9,0,6,5,0,0,7,8,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step136375 : Forces 14 118 14 [1,3,0,12,9,13,6,5,0,0,7,8,2] [] Required := by
  refine priced 5002 [(278,p 0x36d98940a49c4a4c2c518828c2),(833,p 0xba64a501c318818c2)] ?_
  decide +kernel

theorem step162805 : Forces 14 118 15 [1,3,0,12,9,0,6,5,13,0,7,8,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step162806 : Forces 14 118 15 [1,3,14,12,9,0,6,5,13,0,7,8,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step162807 : Forces 14 118 15 [1,3,0,12,9,14,6,5,13,0,7,8,2] [] Required := by
  refine priced 10000 [(3333,p 0x5a941c318818c2),(3334,p 0x5294)] ?_
  decide +kernel

theorem step162808 : Forces 14 118 15 [1,3,0,12,9,0,6,5,13,14,7,8,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step136376 : Forces 14 118 14 [1,3,0,12,9,0,6,5,13,0,7,8,2] [] Required := by
  refine splitGap ?_ step162805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162806⟩, True.intro⟩, True.intro⟩, step162807⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162808⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162809 : Forces 14 118 15 [1,3,0,12,9,0,6,5,0,13,7,8,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step162810 : Forces 14 118 15 [1,3,14,12,9,0,6,5,0,13,7,8,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step162811 : Forces 14 118 15 [1,3,0,12,9,14,6,5,0,13,7,8,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step162812 : Forces 14 118 15 [1,3,0,12,9,0,6,5,14,13,7,8,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step136377 : Forces 14 118 14 [1,3,0,12,9,0,6,5,0,13,7,8,2] [] Required := by
  refine splitGap ?_ step162809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162810⟩, True.intro⟩, True.intro⟩, step162811⟩, True.intro⟩, True.intro⟩, step162812⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93672 : Forces 14 118 13 [1,3,0,12,9,0,6,5,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step136373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136374⟩, True.intro⟩, True.intro⟩, step136375⟩, True.intro⟩, True.intro⟩, step136376⟩, step136377⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93673 : Forces 14 118 13 [1,3,0,0,9,12,6,5,0,0,7,8,2] [] Required := by
  refine priced 3 [(1,p 0x5d3252812938b1c318818c2)] ?_
  decide +kernel

theorem step93674 : Forces 14 118 13 [1,3,0,0,9,0,6,5,12,0,7,8,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step136378 : Forces 14 118 14 [1,3,0,0,9,0,6,5,0,12,7,8,2] [13] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step136379 : Forces 14 118 14 [1,3,13,0,9,0,6,5,0,12,7,8,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step162813 : Forces 14 118 15 [1,3,0,13,9,0,6,5,0,12,7,8,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step162814 : Forces 14 118 15 [1,3,14,13,9,0,6,5,0,12,7,8,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step162815 : Forces 14 118 15 [1,3,0,13,9,14,6,5,0,12,7,8,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step162816 : Forces 14 118 15 [1,3,0,13,9,0,6,5,14,12,7,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step136380 : Forces 14 118 14 [1,3,0,13,9,0,6,5,0,12,7,8,2] [] Required := by
  refine splitGap ?_ step162813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162814⟩, True.intro⟩, True.intro⟩, step162815⟩, True.intro⟩, True.intro⟩, step162816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136381 : Forces 14 118 14 [1,3,0,0,9,13,6,5,0,12,7,8,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step136382 : Forces 14 118 14 [1,3,0,0,9,0,6,5,13,12,7,8,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step93675 : Forces 14 118 13 [1,3,0,0,9,0,6,5,0,12,7,8,2] [] Required := by
  refine splitGap ?_ step136378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136379⟩, step136380⟩, True.intro⟩, step136381⟩, True.intro⟩, True.intro⟩, step136382⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step54011 : Forces 14 118 12 [1,3,0,0,9,0,6,5,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step93670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93671⟩, step93672⟩, True.intro⟩, step93673⟩, True.intro⟩, True.intro⟩, step93674⟩, step93675⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29265 : Forces 14 118 11 [1,3,0,0,9,0,6,5,0,0,7,8,2] [] Required := by
  refine advance 6 8 ?_ step54011
  decide +kernel

theorem step15695 : Forces 14 118 10 [1,3,0,0,9,0,6,5,0,0,7,8,2] [] Required := by
  refine advance 11 13 ?_ step29265
  decide +kernel

theorem step15696 : Forces 14 118 10 [1,3,0,0,0,9,6,5,0,0,7,8,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step15697 : Forces 14 118 10 [1,3,0,0,0,0,6,5,9,0,7,8,2] [] Required := by
  refine priced 9999 [(476,p 0x366a9235481aa3954d12c518828c2),(476,p 0x14a50f3491c318818c2),(1429,p 0x14a50f2c91c318818c2),(2857,p 0x2108)] ?_
  decide +kernel

theorem step15698 : Forces 14 118 10 [1,3,0,0,0,0,6,5,0,9,7,8,2] [] Required := by
  refine priced 10002 [(556,p 0x1729281293913cd24418820c2),(555,p 0x1729281293913cb24418820c2),(556,p 0x1529281293913cb24418820c2),(555,p 0x94a47962108),(2222,p 0x294a)] ?_
  decide +kernel

theorem step7609 : Forces 14 118 9 [1,3,0,0,0,0,6,5,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step15692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15693⟩, step15694⟩, step15695⟩, step15696⟩, True.intro⟩, True.intro⟩, step15697⟩, step15698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3253 : Forces 14 118 8 [1,3,0,0,0,0,6,5,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step7602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7603⟩, step7604⟩, step7605⟩, step7606⟩, True.intro⟩, True.intro⟩, step7607⟩, step7608⟩, True.intro⟩, step7609⟩, True.intro⟩
  decide +kernel

end Pure14L118
