import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2824 : Forces 15 137 10 [1,6,0,0,4,0,8,0,0,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x75d7595ca41c990628f34518828c2),(2,p 0x75d5d754941c88e628d24418820c2),(2,p 0x7575554c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step6834 : Forces 15 137 11 [1,6,9,0,4,0,8,0,0,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3aebacae520e4c831478c41852082902),(2,p 0x3aeaebaa4a0e44731468841842082102),(2,p 0x3abaaaa6420e3c63142108)] ?_
  decide +kernel

theorem step6835 : Forces 15 137 11 [1,6,9,10,4,0,8,0,0,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x75d7595ca41c99062873103186),(2,p 0x3aeaebaa4a0e4473143188),(2,p 0x1d5d555321071e318a)] ?_
  decide +kernel

theorem step6836 : Forces 15 137 11 [1,6,9,0,4,10,8,0,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(431,p 0x1d75d7572d0714830a41488e41872083902),(191,p 0x1d75d5d7290712830941478e41862083102),(239,p 0x3abaa9a2420e),(718,p 0xeaeaa64210),(239,p 0xcaeaa64210)] ?_
  decide +kernel

theorem step6837 : Forces 15 137 11 [1,6,9,0,4,0,8,10,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(476,p 0x1d75d5cb4a0524e4c931478c41852082902),(476,p 0x1d75d5cb4a0524e4c831468a41852082902),(477,p 0xeaeaa64a503463142108)] ?_
  decide +kernel

theorem step15604 : Forces 15 137 12 [1,6,9,0,4,0,8,0,10,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e4c831478c41852082902),(2,p 0x1d7572d492a4a0e44731468841842082102),(2,p 0x1d5d5294926420e3c63142108)] ?_
  decide +kernel

theorem step15605 : Forces 15 137 12 [1,6,9,11,4,0,8,0,10,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step15606 : Forces 15 137 12 [1,6,9,0,4,11,8,0,10,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step27436 : Forces 15 137 13 [1,6,9,0,4,0,8,11,10,0,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xebae98a48b520528e4c831478c41852082902),(2,p 0x75d5cb524529044731468841842082102),(2,p 0x3abaa52923c63142108)] ?_
  decide +kernel

theorem step27437 : Forces 15 137 13 [1,6,9,12,4,0,8,11,10,0,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step27438 : Forces 15 137 13 [1,6,9,0,4,12,8,11,10,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step34752 : Forces 15 137 14 [1,6,9,0,4,0,8,11,10,12,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad04c831478c41852082902),(2,p 0x1d74b5a85ad244731468841842082102),(2,p 0x3a5ad63c63142108)] ?_
  decide +kernel

theorem step34753 : Forces 15 137 14 [1,6,9,13,4,0,8,11,10,12,0,0,3,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step34754 : Forces 15 137 14 [1,6,9,0,4,13,8,11,10,12,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step34755 : Forces 15 137 14 [1,6,9,0,4,0,8,11,10,12,13,0,3,2] [] Required := by
  refine priced 33 [(2,p 0xe9cc58e62873124c931478c41852082902),(1,p 0x74e62c73144c931478c41852082902)] ?_
  decide +kernel

theorem step34756 : Forces 15 137 14 [1,6,9,0,4,0,8,11,10,12,0,13,3,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step27439 : Forces 15 137 13 [1,6,9,0,4,0,8,11,10,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step34752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34753⟩, True.intro⟩, step34754⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34755⟩, step34756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34757 : Forces 15 137 14 [1,6,9,0,4,0,8,11,10,0,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step34758 : Forces 15 137 14 [1,6,9,13,4,0,8,11,10,0,12,0,3,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step34759 : Forces 15 137 14 [1,6,9,0,4,13,8,11,10,0,12,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step34760 : Forces 15 137 14 [1,6,9,0,4,0,8,11,10,13,12,0,3,2] [] Required := by
  refine priced 33 [(2,p 0xe9cc58e62873124c931478c41852082902),(1,p 0x74e62c73144c931478c41852082902)] ?_
  decide +kernel

theorem step34761 : Forces 15 137 14 [1,6,9,0,4,0,8,11,10,0,12,13,3,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step27440 : Forces 15 137 13 [1,6,9,0,4,0,8,11,10,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step34757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34758⟩, True.intro⟩, step34759⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34760⟩, True.intro⟩, step34761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27441 : Forces 15 137 13 [1,6,9,0,4,0,8,11,10,0,0,12,3,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step15607 : Forces 15 137 12 [1,6,9,0,4,0,8,11,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step27436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27437⟩, True.intro⟩, step27438⟩, True.intro⟩, True.intro⟩, True.intro⟩, step27439⟩, step27440⟩, step27441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27442 : Forces 15 137 13 [1,6,9,0,4,0,8,0,10,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step27443 : Forces 15 137 13 [1,6,9,12,4,0,8,0,10,11,0,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step27444 : Forces 15 137 13 [1,6,9,0,4,12,8,0,10,11,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step34762 : Forces 15 137 14 [1,6,9,0,4,0,8,12,10,11,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad04c831478c41852082902),(2,p 0x1d74b5a85ad244731468841842082102),(2,p 0x3a5ad63c63142108)] ?_
  decide +kernel

theorem step34763 : Forces 15 137 14 [1,6,9,13,4,0,8,12,10,11,0,0,3,2] [] Required := by
  refine collision 0 5 7 10 33 ?_
  decide +kernel

theorem step34764 : Forces 15 137 14 [1,6,9,0,4,13,8,12,10,11,0,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step34765 : Forces 15 137 14 [1,6,9,0,4,0,8,12,10,11,13,0,3,2] [] Required := by
  refine priced 33 [(2,p 0xe9cc58e62873124c931478c41852082902),(1,p 0x74e62c73144c931478c41852082902)] ?_
  decide +kernel

theorem step34766 : Forces 15 137 14 [1,6,9,0,4,0,8,12,10,11,0,13,3,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step27445 : Forces 15 137 13 [1,6,9,0,4,0,8,12,10,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step34762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34763⟩, True.intro⟩, step34764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34765⟩, step34766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27446 : Forces 15 137 13 [1,6,9,0,4,0,8,0,10,11,12,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x74e62c731435892e520e4c931478c41852082902)] ?_
  decide +kernel

theorem step27447 : Forces 15 137 13 [1,6,9,0,4,0,8,0,10,11,0,12,3,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step15608 : Forces 15 137 12 [1,6,9,0,4,0,8,0,10,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step27442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27443⟩, True.intro⟩, step27444⟩, True.intro⟩, step27445⟩, True.intro⟩, True.intro⟩, step27446⟩, step27447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27448 : Forces 15 137 13 [1,6,9,0,4,0,8,0,10,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step27449 : Forces 15 137 13 [1,6,9,12,4,0,8,0,10,0,11,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step27450 : Forces 15 137 13 [1,6,9,0,4,12,8,0,10,0,11,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step27451 : Forces 15 137 13 [1,6,9,0,4,0,8,12,10,0,11,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0x74e62ce98a48b520528e4c931478c41852082902),(123,p 0x74e62ce96a48a520528e44831468a41852082902),(247,p 0x74e62cb94a48f1cc5162106)] ?_
  decide +kernel

theorem step27452 : Forces 15 137 13 [1,6,9,0,4,0,8,0,10,12,11,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x74e62c731435892e520e4c931478c41852082902)] ?_
  decide +kernel

theorem step27453 : Forces 15 137 13 [1,6,9,0,4,0,8,0,10,0,11,12,3,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step15609 : Forces 15 137 12 [1,6,9,0,4,0,8,0,10,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step27448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27449⟩, True.intro⟩, step27450⟩, True.intro⟩, step27451⟩, True.intro⟩, step27452⟩, True.intro⟩, step27453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15610 : Forces 15 137 12 [1,6,9,0,4,0,8,0,10,0,0,11,3,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step6838 : Forces 15 137 11 [1,6,9,0,4,0,8,0,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step15604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15605⟩, True.intro⟩, step15606⟩, True.intro⟩, step15607⟩, True.intro⟩, step15608⟩, step15609⟩, step15610⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15611 : Forces 15 137 12 [1,6,9,0,4,0,8,0,0,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e4c831478c41852082902),(2,p 0x1d74b5a8baa4a0e44731468841842082102),(2,p 0x74b5acaa6420e3c63142108)] ?_
  decide +kernel

theorem step15612 : Forces 15 137 12 [1,6,9,11,4,0,8,0,0,10,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step15613 : Forces 15 137 12 [1,6,9,0,4,11,8,0,0,10,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step15614 : Forces 15 137 12 [1,6,9,0,4,0,8,11,0,10,0,0,3,2] [] Required := by
  refine priced 9999 [(392,p 0xeba72d45cb4a0524e4c931478c41852082902),(392,p 0xeba72d45cb4a0524e4c831468a41852082902),(196,p 0xeba72d45ca4a0524e44831468a41852082902),(393,p 0x1d2d6b2a4a503c63142108)] ?_
  decide +kernel

theorem step27454 : Forces 15 137 13 [1,6,9,0,4,0,8,0,11,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step27455 : Forces 15 137 13 [1,6,9,12,4,0,8,0,11,10,0,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step27456 : Forces 15 137 13 [1,6,9,0,4,12,8,0,11,10,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step34767 : Forces 15 137 14 [1,6,9,0,4,0,8,12,11,10,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad04c831478c41852082902),(2,p 0x1d74b5a85ad244731468841842082102),(2,p 0x3a5ad63c63142108)] ?_
  decide +kernel

theorem step34768 : Forces 15 137 14 [1,6,9,13,4,0,8,12,11,10,0,0,3,2] [] Required := by
  refine collision 0 5 7 10 33 ?_
  decide +kernel

theorem step34769 : Forces 15 137 14 [1,6,9,0,4,13,8,12,11,10,0,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step34770 : Forces 15 137 14 [1,6,9,0,4,0,8,12,11,10,13,0,3,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step34771 : Forces 15 137 14 [1,6,9,0,4,0,8,12,11,10,0,13,3,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step27457 : Forces 15 137 13 [1,6,9,0,4,0,8,12,11,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step34767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34768⟩, True.intro⟩, step34769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34770⟩, step34771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27458 : Forces 15 137 13 [1,6,9,0,4,0,8,0,11,10,12,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x74e62c731435892e520e4c931478c41852082902)] ?_
  decide +kernel

theorem step27459 : Forces 15 137 13 [1,6,9,0,4,0,8,0,11,10,0,12,3,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step15615 : Forces 15 137 12 [1,6,9,0,4,0,8,0,11,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step27454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27455⟩, True.intro⟩, step27456⟩, True.intro⟩, step27457⟩, True.intro⟩, True.intro⟩, step27458⟩, step27459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15616 : Forces 15 137 12 [1,6,9,0,4,0,8,0,0,10,11,0,3,2] [] Required := by
  refine priced 68 [(2,p 0xe9cc58e628dae520e4c931478c41852082902),(4,p 0xe9cc58e628cae520e4c831478c41852082902),(1,p 0x74d62caa6420e3c73142908),(1,p 0x18c61321081a318a)] ?_
  decide +kernel

theorem step15617 : Forces 15 137 12 [1,6,9,0,4,0,8,0,0,10,0,11,3,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step6839 : Forces 15 137 11 [1,6,9,0,4,0,8,0,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step15611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15612⟩, True.intro⟩, step15613⟩, True.intro⟩, step15614⟩, step15615⟩, True.intro⟩, step15616⟩, step15617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6840 : Forces 15 137 11 [1,6,9,0,4,0,8,0,0,0,10,0,3,2] [] Required := by
  refine priced 10000 [(714,p 0x1d398b3acae520e4c931478c41852082902),(80,p 0x1d398b3abae520e4c831468a41852082902),(79,p 0x1d398b3abaa4a0e44831468a41852082902),(79,p 0x74e62cbaa992838f1cc5162106),(159,p 0x74e62cbaa990838f1cc5162106)] ?_
  decide +kernel

theorem step6841 : Forces 15 137 11 [1,6,9,0,4,0,8,0,0,0,0,10,3,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step2825 : Forces 15 137 10 [1,6,9,0,4,0,8,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step6834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step6835⟩, True.intro⟩, step6836⟩, True.intro⟩, step6837⟩, step6838⟩, step6839⟩, step6840⟩, step6841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2826 : Forces 15 137 10 [1,6,0,9,4,0,8,0,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(128,p 0x3aebacae520e4c8314418834518828c2),(641,p 0x3aebacae520e4c8314398834518828c2),(128,p 0x3aeb2baa520e4c831439882c518828c2),(129,p 0x3aeaeaaa4a0e44731439882c518828c2),(128,p 0x1ac6154c8420318c),(128,p 0x318c264210)] ?_
  decide +kernel

theorem step2827 : Forces 15 137 10 [1,6,0,0,4,9,8,0,0,0,0,0,3,2] [] Required := by
  refine priced 10000 [(192,p 0x3aebaeae5a0e29061282913c718838c2),(193,p 0x3aebacae520e250612829134618830c2),(192,p 0x3aebacae520e250612828f34518828c2),(961,p 0xeb2baa990838b1c318818c2)] ?_
  decide +kernel

theorem step2828 : Forces 15 137 10 [1,6,0,0,4,0,8,9,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(588,p 0x3aebab96940a49c992628f2c518828c2),(196,p 0x3aebab96940a49c990628f2c518828c2),(196,p 0x3aebab94940a49c990628d2c518828c2),(196,p 0x1d5d54c94a078c62891c318818c2),(197,p 0x75755325280c63091c318818c2)] ?_
  decide +kernel

theorem step6842 : Forces 15 137 11 [1,6,0,0,4,0,8,0,9,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c990628f34518828c2),(2,p 0x3aeae5a9254941c88e628d24418820c2),(2,p 0x3abaa52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step15618 : Forces 15 137 12 [1,6,10,0,4,0,8,0,9,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e4c831478c41852082902),(2,p 0x1d7572d492a4a0e44731468841842082102),(2,p 0x1d5d5294926420e3c63142108)] ?_
  decide +kernel

theorem step15619 : Forces 15 137 12 [1,6,10,11,4,0,8,0,9,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c99062873103186),(2,p 0x1d7572d492a4a0e4473143188),(2,p 0xeaea94a49321071e318a)] ?_
  decide +kernel

theorem step15620 : Forces 15 137 12 [1,6,10,0,4,11,8,0,9,0,0,0,3,2] [] Required := by
  refine priced 9999 [(175,p 0xebae9ca4972d0714830941488e41872083902),(410,p 0xebae9ca497290712830941478e41862083102),(58,p 0x75d5cb524a92838941868a41842082102),(877,p 0x3abaa52924c841c2108)] ?_
  decide +kernel

theorem step27460 : Forces 15 137 13 [1,6,10,0,4,0,8,11,9,0,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xebae98a48b520528e4c831478c41852082902),(2,p 0x75d5cb524529044731468841842082102),(2,p 0x3abaa52923c63142108)] ?_
  decide +kernel

theorem step27461 : Forces 15 137 13 [1,6,10,12,4,0,8,11,9,0,0,0,3,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step27462 : Forces 15 137 13 [1,6,10,0,4,12,8,11,9,0,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step27463 : Forces 15 137 13 [1,6,10,0,4,0,8,11,9,12,0,0,3,2] [] Required := by
  refine priced 9999 [(588,p 0x3ae9cb50c5a45ad04c931478c41852082902),(118,p 0x3ae9cb50c5a45ad04c831468a41852082902),(235,p 0x1d74d5a85ad24c831468a41852082902),(353,p 0x3a5ad63463142108)] ?_
  decide +kernel

theorem step27464 : Forces 15 137 13 [1,6,10,0,4,0,8,11,9,0,12,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0x74e62ce98a48b520528e4c931478c41852082902),(123,p 0x74e62ce96a48a520528e44831468a41852082902),(247,p 0x74e62cb94a48f1cc5162106)] ?_
  decide +kernel

theorem step27465 : Forces 15 137 13 [1,6,10,0,4,0,8,11,9,0,0,12,3,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step15621 : Forces 15 137 12 [1,6,10,0,4,0,8,11,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step27460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27461⟩, True.intro⟩, step27462⟩, True.intro⟩, True.intro⟩, True.intro⟩, step27463⟩, step27464⟩, step27465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27466 : Forces 15 137 13 [1,6,10,0,4,0,8,0,9,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step27467 : Forces 15 137 13 [1,6,10,12,4,0,8,0,9,11,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step27468 : Forces 15 137 13 [1,6,10,0,4,12,8,0,9,11,0,0,3,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step27469 : Forces 15 137 13 [1,6,10,0,4,0,8,12,9,11,0,0,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step27470 : Forces 15 137 13 [1,6,10,0,4,0,8,0,9,11,12,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x74e62c731435892e520e4c931478c41852082902)] ?_
  decide +kernel

theorem step27471 : Forces 15 137 13 [1,6,10,0,4,0,8,0,9,11,0,12,3,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step15622 : Forces 15 137 12 [1,6,10,0,4,0,8,0,9,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step27466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27467⟩, True.intro⟩, step27468⟩, True.intro⟩, step27469⟩, True.intro⟩, True.intro⟩, step27470⟩, step27471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15623 : Forces 15 137 12 [1,6,10,0,4,0,8,0,9,0,11,0,3,2] [] Required := by
  refine priced 9998 [(556,p 0xe9cc59d31492e520e4c931478c41852082902),(277,p 0xe9cc59d31492e520e4c831478c41852082902),(278,p 0x3a73165ca524992838f1cc5162106)] ?_
  decide +kernel

theorem step15624 : Forces 15 137 12 [1,6,10,0,4,0,8,0,9,0,0,11,3,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step6843 : Forces 15 137 11 [1,6,10,0,4,0,8,0,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step15618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15619⟩, True.intro⟩, step15620⟩, True.intro⟩, step15621⟩, True.intro⟩, step15622⟩, step15623⟩, step15624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6844 : Forces 15 137 11 [1,6,0,10,4,0,8,0,9,0,0,0,3,2] [] Required := by
  refine priced 50 [(1,p 0x1d75d31492e520e4c9314398834518828c2),(3,p 0x1d75d31492e520e4c8314398834518828c2),(1,p 0x1d7572d492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step6845 : Forces 15 137 11 [1,6,0,0,4,10,8,0,9,0,0,0,3,2] [] Required := by
  refine priced 10000 [(128,p 0x1d75d3949325a0e29061482933c718838c2),(513,p 0x1d75d39492e520e250612828f34618830c2),(449,p 0x75954a524992838b1c318818c2),(128,p 0x75754a52499083891c318818c2)] ?_
  decide +kernel

theorem step6846 : Forces 15 137 11 [1,6,0,0,4,0,8,10,9,0,0,0,3,2] [] Required := by
  refine priced 10001 [(645,p 0x1d75d2d4916a40a51c992628f2c518828c2),(323,p 0x1d75d2d4914a40a51c990628d2c518828c2),(322,p 0x75954a52478c628b1c318818c2)] ?_
  decide +kernel

theorem step6847 : Forces 15 137 11 [1,6,0,0,4,0,8,0,9,10,0,0,3,2] [] Required := by
  refine priced 34 [(2,p 0x1d74e5a86ad25ca41c992628f34518828c2),(1,p 0x1d74e5a85ad254a41c990628f2c518828c2),(1,p 0x3a5ad64c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step6848 : Forces 15 137 11 [1,6,0,0,4,0,8,0,9,0,10,0,3,2] [] Required := by
  refine priced 10001 [(135,p 0x1d398b3a72925ca41c992628f34518828c2),(676,p 0x1d398b3a62925ca41c992628f34518828c2),(270,p 0x1d398b2e52924c941c78e628b2c318818c2)] ?_
  decide +kernel

theorem step6849 : Forces 15 137 11 [1,6,0,0,4,0,8,0,9,0,0,10,3,2] [] Required := by
  refine priced 9999 [(833,p 0xeba629254a41c990628f2c518828c2),(834,p 0xcaa52924c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step2829 : Forces 15 137 10 [1,6,0,0,4,0,8,0,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step6842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6843⟩, step6844⟩, True.intro⟩, step6845⟩, True.intro⟩, step6846⟩, True.intro⟩, step6847⟩, step6848⟩, step6849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6850 : Forces 15 137 11 [1,6,0,0,4,0,8,0,0,9,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c990628f34518828c2),(2,p 0x3ae96b51754941c88e628d24418820c2),(2,p 0xe96b5954c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step15625 : Forces 15 137 12 [1,6,10,0,4,0,8,0,0,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e4c831478c41852082902),(2,p 0x1d74b5a8baa4a0e44731468841842082102),(2,p 0x74b5acaa6420e3c63142108)] ?_
  decide +kernel

theorem step15626 : Forces 15 137 12 [1,6,10,11,4,0,8,0,0,9,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c99062873103186),(2,p 0x1d74b5a8baa4a0e4473143188),(2,p 0x3a5ad655321071e318a)] ?_
  decide +kernel

theorem step15627 : Forces 15 137 12 [1,6,10,0,4,11,8,0,0,9,0,0,3,2] [] Required := by
  refine priced 10003 [(244,p 0xeba72d47572d0714830a41488e41862083102),(488,p 0xeba72d4657290712830841478c41852082902),(244,p 0x3ab96b51544841c2908),(244,p 0x3ab96b51544841c2108),(243,p 0xe96b59344841c2108)] ?_
  decide +kernel

theorem step15628 : Forces 15 137 12 [1,6,10,0,4,0,8,11,0,9,0,0,3,2] [] Required := by
  refine priced 9999 [(392,p 0xeba72d45cb4a0524e4c931478c41852082902),(392,p 0xeba72d45cb4a0524e4c831468a41852082902),(196,p 0xeba72d45ca4a0524e44831468a41852082902),(393,p 0x1d2d6b2a4a503c63142108)] ?_
  decide +kernel

theorem step27472 : Forces 15 137 13 [1,6,10,0,4,0,8,0,11,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step27473 : Forces 15 137 13 [1,6,10,12,4,0,8,0,11,9,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step27474 : Forces 15 137 13 [1,6,10,0,4,12,8,0,11,9,0,0,3,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step27475 : Forces 15 137 13 [1,6,10,0,4,0,8,12,11,9,0,0,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step27476 : Forces 15 137 13 [1,6,10,0,4,0,8,0,11,9,12,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x74e62c731435892e520e4c931478c41852082902)] ?_
  decide +kernel

theorem step27477 : Forces 15 137 13 [1,6,10,0,4,0,8,0,11,9,0,12,3,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step15629 : Forces 15 137 12 [1,6,10,0,4,0,8,0,11,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step27472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27473⟩, True.intro⟩, step27474⟩, True.intro⟩, step27475⟩, True.intro⟩, True.intro⟩, step27476⟩, step27477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15630 : Forces 15 137 12 [1,6,10,0,4,0,8,0,0,9,11,0,3,2] [] Required := by
  refine priced 68 [(2,p 0xe9cc58e628dae520e4c931478c41852082902),(4,p 0xe9cc58e628cae520e4c831478c41852082902),(1,p 0x74d62caa6420e3c73142908),(1,p 0x18c61321081a318a)] ?_
  decide +kernel

theorem step15631 : Forces 15 137 12 [1,6,10,0,4,0,8,0,0,9,0,11,3,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step6851 : Forces 15 137 11 [1,6,10,0,4,0,8,0,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step15625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15626⟩, True.intro⟩, step15627⟩, True.intro⟩, step15628⟩, step15629⟩, True.intro⟩, step15630⟩, step15631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6852 : Forces 15 137 11 [1,6,0,10,4,0,8,0,0,9,0,0,3,2] [] Required := by
  refine priced 10004 [(870,p 0x1d74e5a8cae520e4c8314398834518828c2),(434,p 0x3a5ad655321071e318a1c318818c2)] ?_
  decide +kernel

theorem step6853 : Forces 15 137 11 [1,6,0,0,4,10,8,0,0,9,0,0,3,2] [] Required := by
  refine priced 10004 [(870,p 0x1d74e5a8cae520e250610828f34518828c2),(434,p 0x1d2d6b2a99083891c318818c2)] ?_
  decide +kernel

theorem step6854 : Forces 15 137 11 [1,6,0,0,4,0,8,10,0,9,0,0,3,2] [] Required := by
  refine priced 10003 [(164,p 0x1d74e5a8c96940a49c992628f34518828c2),(164,p 0x1d74e5a8b96940a49c992628f2c518828c2),(328,p 0x1d74e5a8b96940a49c990628f2c518828c2),(328,p 0x1d74e5a8b94940a49c990628d2c518828c2),(327,p 0x3a5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step6855 : Forces 15 137 11 [1,6,0,0,4,0,8,0,10,9,0,0,3,2] [] Required := by
  refine priced 34 [(2,p 0x1d74e5a86ad25ca41c992628f34518828c2),(1,p 0x1d74e5a85ad254a41c990628f2c518828c2),(1,p 0x3a5ad64c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step6856 : Forces 15 137 11 [1,6,0,0,4,0,8,0,0,9,10,0,3,2] [] Required := by
  refine priced 10004 [(138,p 0x1d398b1cc51d5cb41c992628f34518828c2),(759,p 0x1d398b1cc5195ca41c990628f34518828c2),(137,p 0xe98c59544841c78c62891c318818c2),(207,p 0x63184c8420318c1c318818c2)] ?_
  decide +kernel

theorem step6857 : Forces 15 137 11 [1,6,0,0,4,0,8,0,0,9,0,10,3,2] [] Required := by
  refine priced 10003 [(308,p 0xe9cb51d5ca41c992628f34518828c2),(154,p 0xe9cb51754a41c992628f2c518828c2),(461,p 0xe9cb51754a41c890628f2c518828c2),(462,p 0x16b5954c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step2830 : Forces 15 137 10 [1,6,0,0,4,0,8,0,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step6850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6851⟩, step6852⟩, True.intro⟩, step6853⟩, True.intro⟩, step6854⟩, step6855⟩, True.intro⟩, step6856⟩, step6857⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2831 : Forces 15 137 10 [1,6,0,0,4,0,8,0,0,0,9,0,3,2] [] Required := by
  refine priced 10002 [(47,p 0x3a731675d5cb41ca9262913c618830c2),(95,p 0x3a731675d5cb41c992628f34518828c2),(283,p 0x3a73167595ca41c992628f34518828c2),(94,p 0x3a73167595ca41c990628f34518828c2),(283,p 0x3a73167575ca41c990628f34518828c2),(330,p 0x3a73165d54c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step2832 : Forces 15 137 10 [1,6,0,0,4,0,8,0,0,0,0,9,3,2] [] Required := by
  refine priced 9997 [(169,p 0x1d75d5ca41c992628f34518828c2),(170,p 0x1d75954a41c992628f34518828c2),(169,p 0x1d75954a41c990628f2c518828c2),(170,p 0x1d75754a41c990628f2c518828c2),(169,p 0x1d75754a41c890628d2c518828c2),(678,p 0x195554c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step1607 : Forces 15 137 9 [1,6,0,0,4,0,8,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step2824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2825⟩, step2826⟩, True.intro⟩, step2827⟩, True.intro⟩, step2828⟩, step2829⟩, step2830⟩, step2831⟩, step2832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2833 : Forces 15 137 10 [1,6,0,0,4,0,0,8,0,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x75d7592d282a990628f34518828c2),(2,p 0x75d5d729282688e628d24418820c2),(2,p 0x75755525282278c62891c318818c2)] ?_
  decide +kernel

theorem step2834 : Forces 15 137 10 [1,6,9,0,4,0,0,8,0,0,0,0,3,2] [] Required := by
  refine priced 10001 [(563,p 0x3aebab9694154c931468c41852082902),(282,p 0x3aebab9694154c831468c41852082902),(141,p 0x3aeb6b94941344831468a41852082902),(141,p 0x3abaaa9294113463142908),(281,p 0x1d5d54c94a089a318a)] ?_
  decide +kernel

theorem step2835 : Forces 15 137 10 [1,6,0,9,4,0,0,8,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(190,p 0x3aebac9694154c9314418834618830c2),(316,p 0x3aebac9694154c8314398834518828c2),(380,p 0x3aebab9694154c831439882c518828c2),(127,p 0x3aeaea94941344731431882c518828c2),(126,p 0x318c2a4a52),(570,p 0xc6304a52)] ?_
  decide +kernel

theorem step2836 : Forces 15 137 10 [1,6,0,0,4,9,0,8,0,0,0,0,3,2] [] Required := by
  refine priced 10005 [(126,p 0x3aebad96941524e612728f34618830c2),(503,p 0x3aebac96941524e612728f34518828c2),(252,p 0x3aebab96941524e610728f34518828c2),(62,p 0x1d5d54c94a088e73091c318818c2),(189,p 0x1d5d54c94a039ce1c318818c2),(189,p 0xeaea92948739c18c6)] ?_
  decide +kernel

theorem step2837 : Forces 15 137 10 [1,6,0,0,4,0,9,8,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(588,p 0x3aebab96940a49c992628f2c518828c2),(196,p 0x3aebab96940a49c990628f2c518828c2),(196,p 0x3aebab94940a49c990628d2c518828c2),(196,p 0x1d5d54c94a078c62891c318818c2),(197,p 0x75755325280c63091c318818c2)] ?_
  decide +kernel

theorem step2838 : Forces 15 137 10 [1,6,0,0,4,0,0,8,9,0,0,0,3,2] [] Required := by
  refine priced 10001 [(529,p 0x3aeba62922d482a992628f34518828c2),(295,p 0x3aeba62922d482a992628d34518828c2),(58,p 0x3aeb25a92294826890628d2c518828c2),(118,p 0x1d65529492268c628b1c318818c2),(59,p 0x1d5d529492268c628b1c318818c2),(117,p 0x757294a2268c628b1c318818c2),(118,p 0x757294a2268c62891c318818c2)] ?_
  decide +kernel

theorem step6858 : Forces 15 137 11 [1,6,0,0,4,0,0,8,0,9,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5192d282a990628f34518828c2),(2,p 0x3ae96b51729282688e628d24418820c2),(2,p 0xe96b59525282278c62891c318818c2)] ?_
  decide +kernel

theorem step6859 : Forces 15 137 11 [1,6,10,0,4,0,0,8,0,9,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x1d74e5a8b9694154c831468c41852082902),(834,p 0x1d5cb5a8a9294113c63142908)] ?_
  decide +kernel

theorem step6860 : Forces 15 137 11 [1,6,0,10,4,0,0,8,0,9,0,0,3,2] [] Required := by
  refine priced 10004 [(870,p 0x1d74e5a8c9694154c8314398834518828c2),(434,p 0x3a5ad65494a089e318a1c318818c2)] ?_
  decide +kernel

theorem step6861 : Forces 15 137 11 [1,6,0,0,4,10,0,8,0,9,0,0,3,2] [] Required := by
  refine priced 10001 [(213,p 0x1d74e5a8e96941528e612729134618830c2),(425,p 0x1d74e5a8c96941524e612728f34518828c2),(213,p 0x1d74e5a8b96941524e610728f34518828c2),(319,p 0xe96b5894a439ce1c318818c2),(107,p 0x1d2d6b12948739c18c6)] ?_
  decide +kernel

theorem step6862 : Forces 15 137 11 [1,6,0,0,4,0,10,8,0,9,0,0,3,2] [] Required := by
  refine priced 10003 [(164,p 0x1d74e5a8c96940a49c992628f34518828c2),(164,p 0x1d74e5a8b96940a49c992628f2c518828c2),(328,p 0x1d74e5a8b96940a49c990628f2c518828c2),(328,p 0x1d74e5a8b94940a49c990628d2c518828c2),(327,p 0x3a5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step6863 : Forces 15 137 11 [1,6,0,0,4,0,0,8,10,9,0,0,3,2] [] Required := by
  refine priced 10003 [(222,p 0x1d74e5a872d231682ea94629134618830c2),(445,p 0x1d74e5a862d22d682a990628f34518828c2),(222,p 0x7572d6a2278c628b24318818c2),(667,p 0x7572d6a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step6864 : Forces 15 137 11 [1,6,0,0,4,0,0,8,0,9,10,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x1d398b1cc5192d282a990628f34518828c2),(1,p 0x1d398b1cc5192d282a990628d2c518828c2),(1,p 0x3c631818c6)] ?_
  decide +kernel

theorem step15632 : Forces 15 137 12 [1,6,0,0,4,0,0,8,0,9,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a990628f34518828c2),(2,p 0xe96b51729282688e628d24418820c2),(2,p 0x16b59525282278c62891c318818c2)] ?_
  decide +kernel

theorem step15633 : Forces 15 137 12 [1,6,11,0,4,0,0,8,0,9,0,10,3,2] [] Required := by
  refine priced 9999 [(833,p 0x74e5a8b96941544831468a41852082902),(834,p 0xb5aca9294113463142908),(833,p 0x2d6b1294913463142108)] ?_
  decide +kernel

theorem step15634 : Forces 15 137 12 [1,6,0,11,4,0,0,8,0,9,0,10,3,2] [] Required := by
  refine collision 3 5 11 14 15 ?_
  decide +kernel

theorem step15635 : Forces 15 137 12 [1,6,0,0,4,11,0,8,0,9,0,10,3,2] [] Required := by
  refine collision 4 6 11 14 15 ?_
  decide +kernel

theorem step15636 : Forces 15 137 12 [1,6,0,0,4,0,11,8,0,9,0,10,3,2] [] Required := by
  refine priced 99 [(4,p 0x74e5a8c96940a49c992628f2c518828c2),(2,p 0x74e5a8b94940a49c990628f2c518828c2),(3,p 0x74e5a8b94940a49c890628d2c518828c2),(2,p 0x325ad45494a078e628b1c318818c2),(4,p 0x5ad65494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step15637 : Forces 15 137 12 [1,6,0,0,4,0,0,8,11,9,0,10,3,2] [] Required := by
  refine priced 10004 [(68,p 0x74e5a872d239682ea94629134618830c2),(67,p 0x74e5a86ad22d682a990628f34518828c2),(608,p 0x74e5a862d22d682a990628f34518828c2),(68,p 0x74e5a862d22d682a990628d2c518828c2),(405,p 0x2d6b2278c628b1c318818c2),(203,p 0x2d6b2268c62891c318818c2)] ?_
  decide +kernel

theorem step15638 : Forces 15 137 12 [1,6,0,0,4,0,0,8,0,9,11,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a990628f34518828c2),(2,p 0x1729282688e628d24418820c2),(2,p 0x1525282278c62891c318818c2)] ?_
  decide +kernel

theorem step6865 : Forces 15 137 11 [1,6,0,0,4,0,0,8,0,9,0,10,3,2] [] Required := by
  refine splitGap ?_ step15632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15633⟩, step15634⟩, True.intro⟩, step15635⟩, step15636⟩, True.intro⟩, step15637⟩, True.intro⟩, step15638⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2839 : Forces 15 137 10 [1,6,0,0,4,0,0,8,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step6858 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6859⟩, step6860⟩, True.intro⟩, step6861⟩, step6862⟩, True.intro⟩, step6863⟩, True.intro⟩, step6864⟩, step6865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2840 : Forces 15 137 10 [1,6,0,0,4,0,0,8,0,0,9,0,3,2] [] Required := by
  refine priced 9999 [(189,p 0x3a73167592d282a992628f34518828c2),(188,p 0x3a73167592d282a992628d34518828c2),(189,p 0x3a73167572d282a992628d34518828c2),(189,p 0x3a73167572d2826992628d34518828c2),(188,p 0x3a73167572d2826990628d2c518828c2),(189,p 0x3a73165d525282678e628b24318818c2)] ?_
  decide +kernel

theorem step6866 : Forces 15 137 11 [1,6,0,0,4,0,0,8,0,0,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x1d7592d282a990628f34518828c2),(2,p 0x1d5d729282688e628d24418820c2),(2,p 0x1755525282278c62891c318818c2)] ?_
  decide +kernel

theorem step6867 : Forces 15 137 11 [1,6,10,0,4,0,0,8,0,0,0,9,3,2] [] Required := by
  refine priced 10003 [(870,p 0xebab9494134c831468a41852082902),(434,p 0xcaaa9294113c63142908),(435,p 0xcaaa9294113463142908),(435,p 0xbaaa9294113463142108)] ?_
  decide +kernel

theorem step6868 : Forces 15 137 11 [1,6,0,10,4,0,0,8,0,0,0,9,3,2] [] Required := by
  refine collision 3 5 11 14 14 ?_
  decide +kernel

theorem step6869 : Forces 15 137 11 [1,6,0,0,4,10,0,8,0,0,0,9,3,2] [] Required := by
  refine collision 4 6 11 14 14 ?_
  decide +kernel

theorem step6870 : Forces 15 137 11 [1,6,0,0,4,0,10,8,0,0,0,9,3,2] [] Required := by
  refine priced 10001 [(556,p 0xebac96940a49c992628f34518828c2),(370,p 0xebab94940a49c990628d2c518828c2),(185,p 0x6555494a078c628b1c318818c2),(185,p 0x5d54c94a068c62891c318818c2)] ?_
  decide +kernel

theorem step6871 : Forces 15 137 11 [1,6,0,0,4,0,0,8,10,0,0,9,3,2] [] Required := by
  refine priced 9998 [(55,p 0xeba729231482a992628f34618830c2),(110,p 0xeba72922d482a992628f34518828c2),(494,p 0xeba62922d482a992628f34518828c2),(110,p 0xeba62922d482a992628f2c518828c2),(385,p 0x65529492268c628b1c318818c2),(384,p 0x17294a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step15639 : Forces 15 137 12 [1,6,0,0,4,0,0,8,0,10,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a990628f34518828c2),(2,p 0xe96b51729282688e628d24418820c2),(2,p 0x16b59525282278c62891c318818c2)] ?_
  decide +kernel

theorem step15640 : Forces 15 137 12 [1,6,11,0,4,0,0,8,0,10,0,9,3,2] [] Required := by
  refine priced 10001 [(893,p 0x74e5a8b94941544831468a41852082902),(178,p 0x74b5a8a9294113c63142908),(179,p 0xb5aca9294113c63142908),(357,p 0xb5aca9294113463142908),(536,p 0xb5aca9294113463142108)] ?_
  decide +kernel

theorem step15641 : Forces 15 137 12 [1,6,0,11,4,0,0,8,0,10,0,9,3,2] [] Required := by
  refine priced 10004 [(870,p 0x74e5a8c9694154c8314398834518828c2),(434,p 0x5ad65494a089e318a1c318818c2)] ?_
  decide +kernel

theorem step15642 : Forces 15 137 12 [1,6,0,0,4,11,0,8,0,10,0,9,3,2] [] Required := by
  refine priced 11 [(1,p 0x74e5a8c96941524e610728f34518828c2),(1,p 0x12948739c18c6)] ?_
  decide +kernel

theorem step15643 : Forces 15 137 12 [1,6,0,0,4,0,11,8,0,10,0,9,3,2] [] Required := by
  refine priced 99 [(4,p 0x74e5a8c96940a49c992628f2c518828c2),(2,p 0x74e5a8b94940a49c990628f2c518828c2),(3,p 0x74e5a8b94940a49c890628d2c518828c2),(2,p 0x325ad45494a078e628b1c318818c2),(4,p 0x5ad65494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step15644 : Forces 15 137 12 [1,6,0,0,4,0,0,8,11,10,0,9,3,2] [] Required := by
  refine priced 10004 [(68,p 0x74e5a872d239682ea94629134618830c2),(67,p 0x74e5a86ad22d682a990628f34518828c2),(608,p 0x74e5a862d22d682a990628f34518828c2),(68,p 0x74e5a862d22d682a990628d2c518828c2),(405,p 0x2d6b2278c628b1c318818c2),(203,p 0x2d6b2268c62891c318818c2)] ?_
  decide +kernel

theorem step15645 : Forces 15 137 12 [1,6,0,0,4,0,0,8,0,10,11,9,3,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a990628f34518828c2),(2,p 0x1729282688e628d24418820c2),(2,p 0x1525282278c62891c318818c2)] ?_
  decide +kernel

theorem step6872 : Forces 15 137 11 [1,6,0,0,4,0,0,8,0,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step15639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15640⟩, step15641⟩, True.intro⟩, step15642⟩, step15643⟩, True.intro⟩, step15644⟩, True.intro⟩, step15645⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6873 : Forces 15 137 11 [1,6,0,0,4,0,0,8,0,0,10,9,3,2] [] Required := by
  refine priced 9999 [(833,p 0x7592d2826990628f2c518828c2),(834,p 0x5d325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step2841 : Forces 15 137 10 [1,6,0,0,4,0,0,8,0,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step6866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6867⟩, step6868⟩, True.intro⟩, step6869⟩, step6870⟩, True.intro⟩, step6871⟩, step6872⟩, step6873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1608 : Forces 15 137 9 [1,6,0,0,4,0,0,8,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step2833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2834⟩, step2835⟩, True.intro⟩, step2836⟩, step2837⟩, True.intro⟩, step2838⟩, step2839⟩, step2840⟩, step2841⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
