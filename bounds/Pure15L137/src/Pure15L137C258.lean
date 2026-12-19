import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2851 : Forces 15 137 10 [1,6,0,0,4,0,0,0,0,8,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x75d396a32baa990628f34518828c2),(2,p 0x75d2d6a2eaa688e628d24418820c2),(2,p 0x1d2d6b2a9a278c62891c318818c2)] ?_
  decide +kernel

theorem step6898 : Forces 15 137 11 [1,6,9,0,4,0,0,0,0,8,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195d54c831478c41852082902),(2,p 0x3ae96b51755344731468841842082102),(2,p 0xe96b5954d13c63142108)] ?_
  decide +kernel

theorem step6899 : Forces 15 137 11 [1,6,9,10,4,0,0,0,0,8,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x75d396a32baa99062873103186),(2,p 0x3ae96b5175534473143188),(2,p 0x74b5acaa689e318a)] ?_
  decide +kernel

theorem step6900 : Forces 15 137 11 [1,6,9,0,4,10,0,0,0,8,0,0,3,2] [] Required := by
  refine priced 9999 [(204,p 0x1d74e5a8eaeb94730a39478e41862083102),(204,p 0x1d74e5a8caea92730939478c41862083102),(204,p 0x1d74e5a8caea92730839478c41852082902),(204,p 0x1d74e5a8baea92730839478c41852082902),(511,p 0x74b5ac9a239ce),(102,p 0x64b5ac9a239ce)] ?_
  decide +kernel

theorem step15688 : Forces 15 137 12 [1,6,9,0,4,0,10,0,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e4c831478c41852082902),(2,p 0x1d74b5a8baa4a0e44731468841842082102),(2,p 0x74b5acaa6420e3c63142108)] ?_
  decide +kernel

theorem step15689 : Forces 15 137 12 [1,6,9,11,4,0,10,0,0,8,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step15690 : Forces 15 137 12 [1,6,9,0,4,11,10,0,0,8,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step15691 : Forces 15 137 12 [1,6,9,0,4,0,10,11,0,8,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0xeba72d45cb4a0524e4c831468c41852082902),(834,p 0x7572d6a2a4a503c63142908)] ?_
  decide +kernel

theorem step27526 : Forces 15 137 13 [1,6,9,0,4,0,10,0,11,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step27527 : Forces 15 137 13 [1,6,9,12,4,0,10,0,11,8,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step27528 : Forces 15 137 13 [1,6,9,0,4,12,10,0,11,8,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step27529 : Forces 15 137 13 [1,6,9,0,4,0,10,12,11,8,0,0,3,2] [] Required := by
  refine priced 10000 [(571,p 0x3ae9cb50c5a45ad04c931478c41852082902),(286,p 0x1d74e5a85ad244831468a41852082902),(572,p 0xeae5ad43c63142908)] ?_
  decide +kernel

theorem step27530 : Forces 15 137 13 [1,6,9,0,4,0,10,0,11,8,12,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x74e62c731435892e520e4c931478c41852082902)] ?_
  decide +kernel

theorem step27531 : Forces 15 137 13 [1,6,9,0,4,0,10,0,11,8,0,12,3,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step15692 : Forces 15 137 12 [1,6,9,0,4,0,10,0,11,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step27526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27527⟩, True.intro⟩, step27528⟩, True.intro⟩, step27529⟩, True.intro⟩, True.intro⟩, step27530⟩, step27531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15693 : Forces 15 137 12 [1,6,9,0,4,0,10,0,0,8,11,0,3,2] [] Required := by
  refine priced 68 [(2,p 0xe9cc58e628dae520e4c931478c41852082902),(4,p 0xe9cc58e628cae520e4c831478c41852082902),(1,p 0x74d62caa6420e3c73142908),(1,p 0x18c61321081a318a)] ?_
  decide +kernel

theorem step15694 : Forces 15 137 12 [1,6,9,0,4,0,10,0,0,8,0,11,3,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step6901 : Forces 15 137 11 [1,6,9,0,4,0,10,0,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step15688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15689⟩, True.intro⟩, step15690⟩, True.intro⟩, step15691⟩, step15692⟩, True.intro⟩, step15693⟩, step15694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6902 : Forces 15 137 11 [1,6,9,0,4,0,0,10,0,8,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x1d74e5a8b9694154c831468c41852082902),(834,p 0x1d5cb5a8a9294113c63142908)] ?_
  decide +kernel

theorem step15695 : Forces 15 137 12 [1,6,9,0,4,0,0,0,10,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25d54c831478c41852082902),(2,p 0x1d74b5a85ad255344731468841842082102),(2,p 0x3a5ad64d13c63142108)] ?_
  decide +kernel

theorem step15696 : Forces 15 137 12 [1,6,9,11,4,0,0,0,10,8,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step15697 : Forces 15 137 12 [1,6,9,0,4,11,0,0,10,8,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step27532 : Forces 15 137 13 [1,6,9,0,4,0,11,0,10,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step27533 : Forces 15 137 13 [1,6,9,12,4,0,11,0,10,8,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step27534 : Forces 15 137 13 [1,6,9,0,4,12,11,0,10,8,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step34797 : Forces 15 137 14 [1,6,9,0,4,0,11,12,10,8,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad04c831478c41852082902),(2,p 0x1d74b5a85ad244731468841842082102),(2,p 0x3a5ad63c63142108)] ?_
  decide +kernel

theorem step34798 : Forces 15 137 14 [1,6,9,13,4,0,11,12,10,8,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step34799 : Forces 15 137 14 [1,6,9,0,4,13,11,12,10,8,0,0,3,2] [] Required := by
  refine priced 9999 [(75,p 0x75d396a1cb48b5a088e41862083102),(18,p 0x75d396a18b48b5a088c41862083102),(75,p 0x75d396a18b48b5a078c41862083102),(654,p 0x75d396a18b48b5a078c41852082902),(38,p 0xeba5ad42d691a2106),(37,p 0x74c5ac2108),(262,p 0x74b5ac2108),(37,p 0x3a5ad6),(150,p 0x365ad6),(56,p 0x325ad6)] ?_
  decide +kernel

theorem step34800 : Forces 15 137 14 [1,6,9,0,4,0,11,12,10,8,13,0,3,2] [] Required := by
  refine priced 33 [(2,p 0xe9cc58e62873124c931478c41852082902),(1,p 0x74e62c73144c931478c41852082902)] ?_
  decide +kernel

theorem step34801 : Forces 15 137 14 [1,6,9,0,4,0,11,12,10,8,0,13,3,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step27535 : Forces 15 137 13 [1,6,9,0,4,0,11,12,10,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step34797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34798⟩, True.intro⟩, step34799⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34800⟩, step34801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27536 : Forces 15 137 13 [1,6,9,0,4,0,11,0,10,8,12,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x74e62c731435892e520e4c931478c41852082902)] ?_
  decide +kernel

theorem step27537 : Forces 15 137 13 [1,6,9,0,4,0,11,0,10,8,0,12,3,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step15698 : Forces 15 137 12 [1,6,9,0,4,0,11,0,10,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step27532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27533⟩, True.intro⟩, step27534⟩, True.intro⟩, step27535⟩, True.intro⟩, True.intro⟩, step27536⟩, step27537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15699 : Forces 15 137 12 [1,6,9,0,4,0,0,11,10,8,0,0,3,2] [] Required := by
  refine priced 10002 [(377,p 0xeba72d4396916b41754931478c41862083102),(283,p 0xeba72d4316916b4154c831478c41852082902),(95,p 0xeba72d4316916b4154c831468a41852082902),(566,p 0xe96b5913463142908)] ?_
  decide +kernel

theorem step15700 : Forces 15 137 12 [1,6,9,0,4,0,0,0,10,8,11,0,3,2] [] Required := by
  refine priced 9999 [(467,p 0xe9cc58e628731265754931478c41862083102),(94,p 0xe9cc58e62873125d54c831478c41852082902),(187,p 0xe9cc58e62863125d54c831478c41852082902),(93,p 0xe9cc58e62863125d344731468a41852082902)] ?_
  decide +kernel

theorem step15701 : Forces 15 137 12 [1,6,9,0,4,0,0,0,10,8,0,11,3,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step6903 : Forces 15 137 11 [1,6,9,0,4,0,0,0,10,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step15695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15696⟩, True.intro⟩, step15697⟩, step15698⟩, step15699⟩, True.intro⟩, True.intro⟩, step15700⟩, step15701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6904 : Forces 15 137 11 [1,6,9,0,4,0,0,0,0,8,10,0,3,2] [] Required := by
  refine priced 10004 [(870,p 0x1d398b1cc5195d54c831478c41852082902),(434,p 0x1cc6154d13c63142108)] ?_
  decide +kernel

theorem step6905 : Forces 15 137 11 [1,6,9,0,4,0,0,0,0,8,0,10,3,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step2852 : Forces 15 137 10 [1,6,9,0,4,0,0,0,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step6898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step6899⟩, True.intro⟩, step6900⟩, step6901⟩, step6902⟩, step6903⟩, True.intro⟩, step6904⟩, step6905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2853 : Forces 15 137 10 [1,6,0,9,4,0,0,0,0,8,0,0,3,2] [] Required := by
  refine priced 10004 [(870,p 0x3ae9cb5195d54c8314398834518828c2),(434,p 0x74b5acaa689e318a1c318818c2)] ?_
  decide +kernel

theorem step2854 : Forces 15 137 10 [1,6,0,0,4,9,0,0,0,8,0,0,3,2] [] Required := by
  refine priced 9998 [(318,p 0x3ae9cb51d5d528e614729134618830c2),(446,p 0x3ae9cb5195d524e610728f34518828c2),(64,p 0x3ae9cb51755320e610728d34518828c2),(255,p 0x1d2d6b2689e39cc1c318818c2),(95,p 0x74b5ac9a239ce1c318818c2),(32,p 0xe96b59344739c18c6)] ?_
  decide +kernel

theorem step6906 : Forces 15 137 11 [1,6,0,0,4,0,9,0,0,8,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c990628f34518828c2),(2,p 0x3ae96b51754941c88e628d24418820c2),(2,p 0xe96b5954c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step15702 : Forces 15 137 12 [1,6,10,0,4,0,9,0,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a8cae520e4c831478c41852082902),(2,p 0x1d74b5a8baa4a0e44731468841842082102),(2,p 0x74b5acaa6420e3c63142108)] ?_
  decide +kernel

theorem step15703 : Forces 15 137 12 [1,6,10,11,4,0,9,0,0,8,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3ae9cb5195ca41c99062873103186),(2,p 0x1d74b5a8baa4a0e4473143188),(2,p 0x3a5ad655321071e318a)] ?_
  decide +kernel

theorem step15704 : Forces 15 137 12 [1,6,10,0,4,11,9,0,0,8,0,0,3,2] [] Required := by
  refine priced 10003 [(244,p 0xeba72d47572d0714830a41488e41862083102),(488,p 0xeba72d4657290712830841478c41852082902),(244,p 0x3ab96b51544841c2908),(244,p 0x3ab96b51544841c2108),(243,p 0xe96b59344841c2108)] ?_
  decide +kernel

theorem step15705 : Forces 15 137 12 [1,6,10,0,4,0,9,11,0,8,0,0,3,2] [] Required := by
  refine priced 9999 [(392,p 0xeba72d45cb4a0524e4c931478c41852082902),(392,p 0xeba72d45cb4a0524e4c831468a41852082902),(196,p 0xeba72d45ca4a0524e44831468a41852082902),(393,p 0x1d2d6b2a4a503c63142108)] ?_
  decide +kernel

theorem step27538 : Forces 15 137 13 [1,6,10,0,4,0,9,0,11,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step27539 : Forces 15 137 13 [1,6,10,12,4,0,9,0,11,8,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step27540 : Forces 15 137 13 [1,6,10,0,4,12,9,0,11,8,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step27541 : Forces 15 137 13 [1,6,10,0,4,0,9,12,11,8,0,0,3,2] [] Required := by
  refine priced 10000 [(571,p 0x3ae9cb50c5a45ad04c931478c41852082902),(286,p 0x1d74e5a85ad244831468a41852082902),(572,p 0xeae5ad43c63142908)] ?_
  decide +kernel

theorem step27542 : Forces 15 137 13 [1,6,10,0,4,0,9,0,11,8,12,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x74e62c731435892e520e4c931478c41852082902)] ?_
  decide +kernel

theorem step27543 : Forces 15 137 13 [1,6,10,0,4,0,9,0,11,8,0,12,3,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step15706 : Forces 15 137 12 [1,6,10,0,4,0,9,0,11,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step27538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27539⟩, True.intro⟩, step27540⟩, True.intro⟩, step27541⟩, True.intro⟩, True.intro⟩, step27542⟩, step27543⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15707 : Forces 15 137 12 [1,6,10,0,4,0,9,0,0,8,11,0,3,2] [] Required := by
  refine priced 68 [(2,p 0xe9cc58e628dae520e4c931478c41852082902),(4,p 0xe9cc58e628cae520e4c831478c41852082902),(1,p 0x74d62caa6420e3c73142908),(1,p 0x18c61321081a318a)] ?_
  decide +kernel

theorem step15708 : Forces 15 137 12 [1,6,10,0,4,0,9,0,0,8,0,11,3,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step6907 : Forces 15 137 11 [1,6,10,0,4,0,9,0,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step15702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15703⟩, True.intro⟩, step15704⟩, True.intro⟩, step15705⟩, step15706⟩, True.intro⟩, step15707⟩, step15708⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6908 : Forces 15 137 11 [1,6,0,10,4,0,9,0,0,8,0,0,3,2] [] Required := by
  refine priced 10004 [(870,p 0x1d74e5a8cae520e4c8314398834518828c2),(434,p 0x3a5ad655321071e318a1c318818c2)] ?_
  decide +kernel

theorem step6909 : Forces 15 137 11 [1,6,0,0,4,10,9,0,0,8,0,0,3,2] [] Required := by
  refine priced 10004 [(870,p 0x1d74e5a8cae520e250610828f34518828c2),(434,p 0x1d2d6b2a99083891c318818c2)] ?_
  decide +kernel

theorem step6910 : Forces 15 137 11 [1,6,0,0,4,0,9,10,0,8,0,0,3,2] [] Required := by
  refine priced 10003 [(164,p 0x1d74e5a8c96940a49c992628f34518828c2),(164,p 0x1d74e5a8b96940a49c992628f2c518828c2),(328,p 0x1d74e5a8b96940a49c990628f2c518828c2),(328,p 0x1d74e5a8b94940a49c990628d2c518828c2),(327,p 0x3a5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step6911 : Forces 15 137 11 [1,6,0,0,4,0,9,0,10,8,0,0,3,2] [] Required := by
  refine priced 34 [(2,p 0x1d74e5a86ad25ca41c992628f34518828c2),(1,p 0x1d74e5a85ad254a41c990628f2c518828c2),(1,p 0x3a5ad64c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step6912 : Forces 15 137 11 [1,6,0,0,4,0,9,0,0,8,10,0,3,2] [] Required := by
  refine priced 10004 [(138,p 0x1d398b1cc51d5cb41c992628f34518828c2),(759,p 0x1d398b1cc5195ca41c990628f34518828c2),(137,p 0xe98c59544841c78c62891c318818c2),(207,p 0x63184c8420318c1c318818c2)] ?_
  decide +kernel

theorem step6913 : Forces 15 137 11 [1,6,0,0,4,0,9,0,0,8,0,10,3,2] [] Required := by
  refine priced 10003 [(308,p 0xe9cb51d5ca41c992628f34518828c2),(154,p 0xe9cb51754a41c992628f2c518828c2),(461,p 0xe9cb51754a41c890628f2c518828c2),(462,p 0x16b5954c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step2855 : Forces 15 137 10 [1,6,0,0,4,0,9,0,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step6906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6907⟩, step6908⟩, True.intro⟩, step6909⟩, True.intro⟩, step6910⟩, step6911⟩, True.intro⟩, step6912⟩, step6913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6914 : Forces 15 137 11 [1,6,0,0,4,0,0,9,0,8,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3ae9cb5192d282a990628f34518828c2),(2,p 0x3ae96b51729282688e628d24418820c2),(2,p 0xe96b59525282278c62891c318818c2)] ?_
  decide +kernel

theorem step6915 : Forces 15 137 11 [1,6,10,0,4,0,0,9,0,8,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x1d74e5a8b9694154c831468c41852082902),(834,p 0x1d5cb5a8a9294113c63142908)] ?_
  decide +kernel

theorem step6916 : Forces 15 137 11 [1,6,0,10,4,0,0,9,0,8,0,0,3,2] [] Required := by
  refine priced 10004 [(870,p 0x1d74e5a8c9694154c8314398834518828c2),(434,p 0x3a5ad65494a089e318a1c318818c2)] ?_
  decide +kernel

theorem step6917 : Forces 15 137 11 [1,6,0,0,4,10,0,9,0,8,0,0,3,2] [] Required := by
  refine priced 10001 [(213,p 0x1d74e5a8e96941528e612729134618830c2),(425,p 0x1d74e5a8c96941524e612728f34518828c2),(213,p 0x1d74e5a8b96941524e610728f34518828c2),(319,p 0xe96b5894a439ce1c318818c2),(107,p 0x1d2d6b12948739c18c6)] ?_
  decide +kernel

theorem step6918 : Forces 15 137 11 [1,6,0,0,4,0,10,9,0,8,0,0,3,2] [] Required := by
  refine priced 10003 [(164,p 0x1d74e5a8c96940a49c992628f34518828c2),(164,p 0x1d74e5a8b96940a49c992628f2c518828c2),(328,p 0x1d74e5a8b96940a49c990628f2c518828c2),(328,p 0x1d74e5a8b94940a49c990628d2c518828c2),(327,p 0x3a5ad65494a078c62891c318818c2)] ?_
  decide +kernel

theorem step6919 : Forces 15 137 11 [1,6,0,0,4,0,0,9,10,8,0,0,3,2] [] Required := by
  refine priced 9997 [(57,p 0x1d74e5a872d231682ea9462913c618830c2),(170,p 0x1d74e5a872d22d682ea94628f34518828c2),(568,p 0x1d74e5a862d22d682a990628f34518828c2),(512,p 0x1d2d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step6920 : Forces 15 137 11 [1,6,0,0,4,0,0,9,0,8,10,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x1d398b1cc5192d282a990628f34518828c2),(1,p 0x1d398b1cc5192d282a990628d2c518828c2),(1,p 0x3c631818c6)] ?_
  decide +kernel

theorem step15709 : Forces 15 137 12 [1,6,0,0,4,0,0,9,0,8,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0xe9cb5192d282a990628f34518828c2),(2,p 0xe96b51729282688e628d24418820c2),(2,p 0x16b59525282278c62891c318818c2)] ?_
  decide +kernel

theorem step15710 : Forces 15 137 12 [1,6,11,0,4,0,0,9,0,8,0,10,3,2] [] Required := by
  refine priced 10001 [(893,p 0x74e5a8b94941544831468a41852082902),(178,p 0x74b5a8a9294113c63142908),(179,p 0xb5aca9294113c63142908),(357,p 0xb5aca9294113463142908),(536,p 0xb5aca9294113463142108)] ?_
  decide +kernel

theorem step15711 : Forces 15 137 12 [1,6,0,11,4,0,0,9,0,8,0,10,3,2] [] Required := by
  refine collision 3 5 11 14 15 ?_
  decide +kernel

theorem step15712 : Forces 15 137 12 [1,6,0,0,4,11,0,9,0,8,0,10,3,2] [] Required := by
  refine collision 4 6 11 14 15 ?_
  decide +kernel

theorem step15713 : Forces 15 137 12 [1,6,0,0,4,0,11,9,0,8,0,10,3,2] [] Required := by
  refine priced 99 [(4,p 0x74e5a8c96940a49c992628f2c518828c2),(2,p 0x74e5a8b94940a49c990628f2c518828c2),(3,p 0x74e5a8b94940a49c890628d2c518828c2),(2,p 0x325ad45494a078e628b1c318818c2),(4,p 0x5ad65494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step15714 : Forces 15 137 12 [1,6,0,0,4,0,0,9,11,8,0,10,3,2] [] Required := by
  refine priced 10004 [(68,p 0x74e5a872d239682ea94629134618830c2),(67,p 0x74e5a86ad22d682a990628f34518828c2),(608,p 0x74e5a862d22d682a990628f34518828c2),(68,p 0x74e5a862d22d682a990628d2c518828c2),(405,p 0x2d6b2278c628b1c318818c2),(203,p 0x2d6b2268c62891c318818c2)] ?_
  decide +kernel

theorem step15715 : Forces 15 137 12 [1,6,0,0,4,0,0,9,0,8,11,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x192d282a990628f34518828c2),(2,p 0x1729282688e628d24418820c2),(2,p 0x1525282278c62891c318818c2)] ?_
  decide +kernel

theorem step6921 : Forces 15 137 11 [1,6,0,0,4,0,0,9,0,8,0,10,3,2] [] Required := by
  refine splitGap ?_ step15709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15710⟩, step15711⟩, True.intro⟩, step15712⟩, step15713⟩, True.intro⟩, step15714⟩, True.intro⟩, step15715⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2856 : Forces 15 137 10 [1,6,0,0,4,0,0,9,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step6914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6915⟩, step6916⟩, True.intro⟩, step6917⟩, step6918⟩, True.intro⟩, step6919⟩, True.intro⟩, step6920⟩, step6921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2857 : Forces 15 137 10 [1,6,0,0,4,0,0,0,9,8,0,0,3,2] [] Required := by
  refine priced 10001 [(111,p 0x3ae9cb50e5a4baea94628f3c618830c2),(111,p 0x3ae9cb50e5a4baaa92628f34618830c2),(222,p 0x3ae9cb50e5a4baa992628f34518828c2),(334,p 0x3ae9cb50c5a4baa990628f34518828c2),(444,p 0x74b5ac9a268c628b1c318818c2),(334,p 0x739c18c6)] ?_
  decide +kernel

theorem step2858 : Forces 15 137 10 [1,6,0,0,4,0,0,0,0,8,9,0,3,2] [] Required := by
  refine priced 10004 [(870,p 0x3a7316398a32baa990628f34518828c2),(434,p 0x398c2a9a278c62891c318818c2)] ?_
  decide +kernel

theorem step2859 : Forces 15 137 10 [1,6,0,0,4,0,0,0,0,8,0,9,3,2] [] Required := by
  refine priced 11 [(1,p 0x1d396a32baa990628f34518828c2),(1,p 0x4d13c631818c6)] ?_
  decide +kernel

theorem step1610 : Forces 15 137 9 [1,6,0,0,4,0,0,0,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step2851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2852⟩, step2853⟩, True.intro⟩, step2854⟩, step2855⟩, step2856⟩, step2857⟩, True.intro⟩, step2858⟩, step2859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1611 : Forces 15 137 9 [1,6,0,0,4,0,0,0,0,0,8,0,3,2] [] Required := by
  refine priced 10004 [(122,p 0x74e62cebabae992628f34618830c2),(366,p 0x74e62ceb2baa992628f34518828c2),(122,p 0x74e62ceb2baa990628f34518828c2),(244,p 0x74e62ceaeba6990628d34518828c2),(122,p 0x74e62cbaa9a278e628b24318818c2),(122,p 0x74e62cbaa9a278e628b1c318818c2),(365,p 0x1344739c18c6)] ?_
  decide +kernel

theorem step1612 : Forces 15 137 9 [1,6,0,0,4,0,0,0,0,0,0,8,3,2] [] Required := by
  refine priced 9999 [(408,p 0x3aeb6baa992628f34518828c2),(204,p 0x3aeb2aaa990628f34518828c2),(204,p 0x3aeaeaaa890628d2c518828c2),(408,p 0x32aaa9a278c628b1c318818c2),(205,p 0x2eaa69a268c628b1c318818c2),(204,p 0x5d54d13cd18c51218c6)] ?_
  decide +kernel

theorem step1051 : Forces 15 137 8 [1,0,6,0,4,0,0,0,0,0,0,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0xebaeb2baa990628f1883162882),(2,p 0xebabaeaa688e628d1083122082),(2,p 0x3abaaaa689e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step2860 : Forces 15 137 10 [1,7,6,0,4,0,0,0,0,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x75d7595d54c831478c41852082902),(2,p 0x75d5d755344731468841842082102),(2,p 0x7575554d13c63142108)] ?_
  decide +kernel

theorem step2861 : Forces 15 137 10 [1,7,6,9,4,0,0,0,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step2862 : Forces 15 137 10 [1,7,6,0,4,9,0,0,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step6922 : Forces 15 137 11 [1,7,6,0,4,0,9,0,0,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3aebacae520e4c831478c41852082902),(2,p 0x3aeaebaa4a0e44731468841842082102),(2,p 0x3abaaaa6420e3c63142108)] ?_
  decide +kernel

theorem step6923 : Forces 15 137 11 [1,7,6,10,4,0,9,0,0,0,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step6924 : Forces 15 137 11 [1,7,6,0,4,10,9,0,0,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step6925 : Forces 15 137 11 [1,7,6,0,4,0,9,10,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(476,p 0x1d75d5cb4a0524e4c931478c41852082902),(476,p 0x1d75d5cb4a0524e4c831468a41852082902),(477,p 0xeaeaa64a503463142108)] ?_
  decide +kernel

theorem step15716 : Forces 15 137 12 [1,7,6,0,4,0,9,0,10,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e4c831478c41852082902),(2,p 0x1d7572d492a4a0e44731468841842082102),(2,p 0x1d5d5294926420e3c63142108)] ?_
  decide +kernel

theorem step15717 : Forces 15 137 12 [1,7,6,11,4,0,9,0,10,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c99062873103186),(2,p 0x1d7572d492a4a0e4473143188),(2,p 0xeaea94a49321071e318a)] ?_
  decide +kernel

theorem step15718 : Forces 15 137 12 [1,7,6,0,4,11,9,0,10,0,0,0,3,2] [] Required := by
  refine priced 9999 [(175,p 0xebae9ca4972d0714830941488e41872083902),(410,p 0xebae9ca497290712830941478e41862083102),(58,p 0x75d5cb524a92838941868a41842082102),(877,p 0x3abaa52924c841c2108)] ?_
  decide +kernel

theorem step15719 : Forces 15 137 12 [1,7,6,0,4,0,9,11,10,0,0,0,3,2] [] Required := by
  refine priced 10001 [(659,p 0xebae96a48b520528e4c931468c41852082902),(220,p 0xebae96a48b520528e4c831468a41852082902),(110,p 0xebac96a48a520528e44831468a41852082902),(440,p 0xeae52943463142108)] ?_
  decide +kernel

theorem step27544 : Forces 15 137 13 [1,7,6,0,4,0,9,0,10,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step27545 : Forces 15 137 13 [1,7,6,12,4,0,9,0,10,11,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step27546 : Forces 15 137 13 [1,7,6,0,4,12,9,0,10,11,0,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step27547 : Forces 15 137 13 [1,7,6,0,4,0,9,12,10,11,0,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step27548 : Forces 15 137 13 [1,7,6,0,4,0,9,0,10,11,12,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x74e62c731435892e520e4c931478c41852082902)] ?_
  decide +kernel

theorem step27549 : Forces 15 137 13 [1,7,6,0,4,0,9,0,10,11,0,12,3,2] [] Required := by
  refine priced 10000 [(909,p 0x3a72d431692a520e44831468a41852082902),(455,p 0x2d6b26420e3c63142108),(454,p 0xb5ac42103c63142108),(909,p 0x1084063182108)] ?_
  decide +kernel

theorem step15720 : Forces 15 137 12 [1,7,6,0,4,0,9,0,10,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step27544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27545⟩, True.intro⟩, step27546⟩, True.intro⟩, step27547⟩, True.intro⟩, True.intro⟩, step27548⟩, step27549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15721 : Forces 15 137 12 [1,7,6,0,4,0,9,0,10,0,11,0,3,2] [] Required := by
  refine priced 10003 [(326,p 0xe9cc59d35492e520e4c931478c41852082902),(435,p 0xe9cc59d31492e520e4c931478c41852082902),(109,p 0xe9cc5992d492a4a0e44831468a41852082902),(217,p 0x3a73165ca524992838f1cc5162106)] ?_
  decide +kernel

theorem step15722 : Forces 15 137 12 [1,7,6,0,4,0,9,0,10,0,0,11,3,2] [] Required := by
  refine collision 0 3 11 13 14 ?_
  decide +kernel

theorem step6926 : Forces 15 137 11 [1,7,6,0,4,0,9,0,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step15716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15717⟩, True.intro⟩, step15718⟩, True.intro⟩, step15719⟩, True.intro⟩, step15720⟩, step15721⟩, step15722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6927 : Forces 15 137 11 [1,7,6,0,4,0,9,0,0,10,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x1d74e5a8baa520e4c831468c41852082902),(1,p 0x325ad64c8420318c)] ?_
  decide +kernel

theorem step6928 : Forces 15 137 11 [1,7,6,0,4,0,9,0,0,0,10,0,3,2] [] Required := by
  refine priced 10000 [(714,p 0x1d398b3acae520e4c931478c41852082902),(80,p 0x1d398b3abae520e4c831468a41852082902),(79,p 0x1d398b3abaa4a0e44831468a41852082902),(79,p 0x74e62cbaa992838f1cc5162106),(159,p 0x74e62cbaa990838f1cc5162106)] ?_
  decide +kernel

theorem step6929 : Forces 15 137 11 [1,7,6,0,4,0,9,0,0,0,0,10,3,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

theorem step2863 : Forces 15 137 10 [1,7,6,0,4,0,9,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step6922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step6923⟩, True.intro⟩, step6924⟩, True.intro⟩, step6925⟩, step6926⟩, step6927⟩, step6928⟩, step6929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2864 : Forces 15 137 10 [1,7,6,0,4,0,0,9,0,0,0,0,3,2] [] Required := by
  refine priced 10001 [(563,p 0x3aebab9694154c931468c41852082902),(282,p 0x3aebab9694154c831468c41852082902),(141,p 0x3aeb6b94941344831468a41852082902),(141,p 0x3abaaa9294113463142908),(281,p 0x1d5d54c94a089a318a)] ?_
  decide +kernel

theorem step6930 : Forces 15 137 11 [1,7,6,0,4,0,0,0,9,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925d54c831478c41852082902),(2,p 0x3aeae5a9255344731468841842082102),(2,p 0x3abaa52924d13c63142108)] ?_
  decide +kernel

theorem step6931 : Forces 15 137 11 [1,7,6,10,4,0,0,0,9,0,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step6932 : Forces 15 137 11 [1,7,6,0,4,10,0,0,9,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step15723 : Forces 15 137 12 [1,7,6,0,4,0,10,0,9,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e4c831478c41852082902),(2,p 0x1d7572d492a4a0e44731468841842082102),(2,p 0x1d5d5294926420e3c63142108)] ?_
  decide +kernel

theorem step15724 : Forces 15 137 12 [1,7,6,11,4,0,10,0,9,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c99062873103186),(2,p 0x1d7572d492a4a0e4473143188),(2,p 0xeaea94a49321071e318a)] ?_
  decide +kernel

theorem step15725 : Forces 15 137 12 [1,7,6,0,4,11,10,0,9,0,0,0,3,2] [] Required := by
  refine priced 9999 [(175,p 0xebae9ca4972d0714830941488e41872083902),(410,p 0xebae9ca497290712830941478e41862083102),(58,p 0x75d5cb524a92838941868a41842082102),(877,p 0x3abaa52924c841c2108)] ?_
  decide +kernel

theorem step15726 : Forces 15 137 12 [1,7,6,0,4,0,10,11,9,0,0,0,3,2] [] Required := by
  refine priced 10001 [(659,p 0xebae96a48b520528e4c931468c41852082902),(220,p 0xebae96a48b520528e4c831468a41852082902),(110,p 0xebac96a48a520528e44831468a41852082902),(440,p 0xeae52943463142108)] ?_
  decide +kernel

theorem step27550 : Forces 15 137 13 [1,7,6,0,4,0,10,0,9,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step27551 : Forces 15 137 13 [1,7,6,12,4,0,10,0,9,11,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step27552 : Forces 15 137 13 [1,7,6,0,4,12,10,0,9,11,0,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0x75d396a1cb497290714830941478e41862083102),(666,p 0xeae5ad44c841c2108)] ?_
  decide +kernel

theorem step27553 : Forces 15 137 13 [1,7,6,0,4,0,10,12,9,11,0,0,3,2] [] Required := by
  refine priced 9999 [(588,p 0x3ae9cb50c5a45ad04c931478c41852082902),(118,p 0x3ae9cb50c5a45ad04c831468a41852082902),(235,p 0x1d74d5a85ad24c831468a41852082902),(353,p 0x3a5ad63463142108)] ?_
  decide +kernel

theorem step27554 : Forces 15 137 13 [1,7,6,0,4,0,10,0,9,11,12,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x74e62c731435892e520e4c931478c41852082902)] ?_
  decide +kernel

theorem step27555 : Forces 15 137 13 [1,7,6,0,4,0,10,0,9,11,0,12,3,2] [] Required := by
  refine priced 10000 [(909,p 0x3a72d431692a520e44831468a41852082902),(455,p 0x2d6b26420e3c63142108),(454,p 0xb5ac42103c63142108),(909,p 0x1084063182108)] ?_
  decide +kernel

theorem step15727 : Forces 15 137 12 [1,7,6,0,4,0,10,0,9,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step27550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27551⟩, True.intro⟩, step27552⟩, True.intro⟩, step27553⟩, True.intro⟩, True.intro⟩, step27554⟩, step27555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15728 : Forces 15 137 12 [1,7,6,0,4,0,10,0,9,0,11,0,3,2] [] Required := by
  refine priced 10003 [(326,p 0xe9cc59d35492e520e4c931478c41852082902),(435,p 0xe9cc59d31492e520e4c931478c41852082902),(109,p 0xe9cc5992d492a4a0e44831468a41852082902),(217,p 0x3a73165ca524992838f1cc5162106)] ?_
  decide +kernel

theorem step15729 : Forces 15 137 12 [1,7,6,0,4,0,10,0,9,0,0,11,3,2] [] Required := by
  refine collision 0 3 11 13 14 ?_
  decide +kernel

theorem step6933 : Forces 15 137 11 [1,7,6,0,4,0,10,0,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step15723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15724⟩, True.intro⟩, step15725⟩, True.intro⟩, step15726⟩, True.intro⟩, step15727⟩, step15728⟩, step15729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6934 : Forces 15 137 11 [1,7,6,0,4,0,0,10,9,0,0,0,3,2] [] Required := by
  refine priced 10003 [(159,p 0x1d75d394916a4174c931478c41862083102),(635,p 0x1d75d2d4916a4154c931468c41852082902),(158,p 0x1d7572d4914a4133c731458a41852082902),(159,p 0xeaea94a4913463142908),(318,p 0x1d5ca52889a318a)] ?_
  decide +kernel

theorem step6935 : Forces 15 137 11 [1,7,6,0,4,0,0,0,9,10,0,0,3,2] [] Required := by
  refine priced 9999 [(417,p 0x1d74e5a872d25d54c931478c41862083102),(416,p 0x1d74e5a85ad25d54c831468c41852082902),(417,p 0x3a5ad64d13463142108)] ?_
  decide +kernel

theorem step6936 : Forces 15 137 11 [1,7,6,0,4,0,0,0,9,0,10,0,3,2] [] Required := by
  refine priced 10003 [(157,p 0x1d398b3a72925d54c931478c41862083102),(552,p 0x1d398b3a62925d54c931468c41852082902),(236,p 0x1d398b325a9255344831468a41852082902),(79,p 0x74e62cb94a4934cf1cc5162906),(236,p 0x6b18294a2279a318a)] ?_
  decide +kernel

theorem step6937 : Forces 15 137 11 [1,7,6,0,4,0,0,0,9,0,0,10,3,2] [] Required := by
  refine collision 1 3 11 13 13 ?_
  decide +kernel

theorem step2865 : Forces 15 137 10 [1,7,6,0,4,0,0,0,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step6930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step6931⟩, True.intro⟩, step6932⟩, step6933⟩, step6934⟩, True.intro⟩, step6935⟩, step6936⟩, step6937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2866 : Forces 15 137 10 [1,7,6,0,4,0,0,0,0,9,0,0,3,2] [] Required := by
  refine priced 9998 [(135,p 0x3ae9cb51d5d554931478e41862083102),(473,p 0x3ae9cb5195d54c831478c41852082902),(203,p 0x3ae9cb5175d54c831468c41852082902),(67,p 0x3ae9cb5175554c831468c41852082902),(203,p 0xe96b5954d13463142108),(203,p 0x74b5acaa289a318a)] ?_
  decide +kernel

theorem step2867 : Forces 15 137 10 [1,7,6,0,4,0,0,0,0,0,9,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x3a73167595d54c831478c41852082902),(1,p 0x3a731675755344831468a41852082902),(1,p 0xc630aa689e318c),(2,p 0x2689e318c)] ?_
  decide +kernel

theorem step2868 : Forces 15 137 10 [1,7,6,0,4,0,0,0,0,0,0,9,3,2] [] Required := by
  refine collision 0 3 11 14 14 ?_
  decide +kernel

theorem step1613 : Forces 15 137 9 [1,7,6,0,4,0,0,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step2860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step2861⟩, True.intro⟩, step2862⟩, step2863⟩, step2864⟩, step2865⟩, step2866⟩, step2867⟩, step2868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1052 : Forces 15 137 8 [1,7,6,0,4,0,0,0,0,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step1613
  decide +kernel

theorem step1053 : Forces 15 137 8 [1,0,6,7,4,0,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x75d7595d54c8314398818c3162882),(2,p 0x3aeaebaa9a2398a18c4122082),(2,p 0x1d5d555344f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step1054 : Forces 15 137 8 [1,0,6,0,4,7,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(27,p 0x75d75d6572ce61672932483224082),(245,p 0x75d75d5d524e612728f1c831a3082),(69,p 0x75d7595d524e612728f18831a3082),(381,p 0x75d7595d524e610728f1883162882),(68,p 0x75d7575d324e610728d1883162882),(205,p 0xeaeaaa9a239cc10840e1882),(327,p 0x75755344f1ce60e1882),(190,p 0x16b59321080e1882)] ?_
  decide +kernel

theorem step1055 : Forces 15 137 8 [1,0,6,0,4,0,7,0,0,0,0,0,3,2] [] Required := by
  refine priced 10004 [(625,p 0x75d7595ca41c992628f1883162882),(156,p 0x75d75754a41c992628f1883162882),(157,p 0x75d75754a41c890628d1483162882),(312,p 0xeaeaa6421018c60e1882),(312,p 0x25290a1082)] ?_
  decide +kernel

theorem step1056 : Forces 15 137 8 [1,0,6,0,4,0,0,7,0,0,0,0,3,2] [] Required := by
  refine priced 10004 [(435,p 0x75d7592d282a992628f1883162882),(435,p 0x75d7592d282a990628f1883162882),(434,p 0x1d5d54c94a089a318a10840e1882)] ?_
  decide +kernel

theorem step1057 : Forces 15 137 8 [1,0,6,0,4,0,0,0,7,0,0,0,3,2] [] Required := by
  refine priced 10002 [(178,p 0x75d74e524baa992628f18831a3082),(44,p 0x75d74e524baa992628f1883162882),(534,p 0x75d74c524baa992628f1883162882),(44,p 0x75d5cb524aa678e628b1483122082),(133,p 0x75d5ca5249a678e628b14830e1882),(223,p 0x1d5d529492689a318a14840e1882),(88,p 0x1d5d529492689a318a10840e1882),(178,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step1058 : Forces 15 137 8 [1,0,6,0,4,0,0,0,0,7,0,0,3,2] [] Required := by
  refine priced 10004 [(870,p 0x75d396a32baa990628f1883162882),(434,p 0x74b5acaa689e318a10840e1882),(653,p 0xa1082)] ?_
  decide +kernel

theorem step1059 : Forces 15 137 8 [1,0,6,0,4,0,0,0,0,0,7,0,3,2] [] Required := by
  refine priced 10003 [(159,p 0x74e62ceb6baa992628f18831a3082),(635,p 0x74e62ceb2baa990628f1883162882),(158,p 0x74e62cbae9a6890628b10830e1882),(159,p 0x74e62cbaa9a678e628b10830e1882),(318,p 0x1321080a1082)] ?_
  decide +kernel

theorem step1060 : Forces 15 137 8 [1,0,6,0,4,0,0,0,0,0,0,7,3,2] [] Required := by
  refine priced 9998 [(470,p 0x3aeb2baa990628f1883162882),(214,p 0x3aeaeaa6990628d1883162882),(42,p 0x3aeaeaa6890628d1483162882),(171,p 0x3aeaeaa6890628b1483162882),(43,p 0x3abaaaa678e628b1483122082),(43,p 0xeaaaa689e318a14840e1882),(555,p 0xbaaaa689e318a10840e1882),(43,p 0xbaa9a679a318a10840e1882)] ?_
  decide +kernel

theorem step541 : Forces 15 137 7 [1,0,6,0,4,0,0,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step1051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step1052⟩, True.intro⟩, step1053⟩, True.intro⟩, step1054⟩, step1055⟩, step1056⟩, step1057⟩, step1058⟩, step1059⟩, step1060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step542 : Forces 15 137 7 [1,0,0,6,4,0,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(469,p 0xebaeb6baa99262873106962882),(156,p 0xebaeaebaa99262873106962882),(312,p 0xebadaeaa689062863105962882),(313,p 0x7575554d13c631438e1882),(625,p 0xa1082)] ?_
  decide +kernel

end Pure15L137
