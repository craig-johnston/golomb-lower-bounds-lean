import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2842 : Forces 15 137 10 [1,6,0,0,4,0,0,0,8,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x75d74c524baa990628f34518828c2),(2,p 0x75d5cb524aa688e628d24418820c2),(2,p 0x75754a5249a278c62891c318818c2)] ?_
  decide +kernel

theorem step6874 : Forces 15 137 11 [1,6,9,0,4,0,0,0,8,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925d54c831478c41852082902),(2,p 0x3aeae5a9255344731468841842082102),(2,p 0x3abaa52924d13c63142108)] ?_
  decide +kernel

theorem step6875 : Forces 15 137 11 [1,6,9,10,4,0,0,0,8,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x75d74c524baa99062873103186),(2,p 0x3aeae5a925534473143188),(2,p 0x1d5d529492689e318a)] ?_
  decide +kernel

theorem step6876 : Forces 15 137 11 [1,6,9,0,4,10,0,0,8,0,0,0,3,2] [] Required := by
  refine priced 10004 [(569,p 0x1d75d39492ea92730939478c41862083102),(163,p 0x1d75d2d492ea92730939478c41862083102),(488,p 0xeaea94a4934473982108),(243,p 0x192d6b2239ce),(244,p 0xb5ac4210)] ?_
  decide +kernel

theorem step15646 : Forces 15 137 12 [1,6,9,0,4,0,10,0,8,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e4c831478c41852082902),(2,p 0x1d7572d492a4a0e44731468841842082102),(2,p 0x1d5d5294926420e3c63142108)] ?_
  decide +kernel

theorem step15647 : Forces 15 137 12 [1,6,9,11,4,0,10,0,8,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step15648 : Forces 15 137 12 [1,6,9,0,4,11,10,0,8,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step27478 : Forces 15 137 13 [1,6,9,0,4,0,10,11,8,0,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xebae98a48b520528e4c831478c41852082902),(2,p 0x75d5cb524529044731468841842082102),(2,p 0x3abaa52923c63142108)] ?_
  decide +kernel

theorem step27479 : Forces 15 137 13 [1,6,9,12,4,0,10,11,8,0,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step27480 : Forces 15 137 13 [1,6,9,0,4,12,10,11,8,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step27481 : Forces 15 137 13 [1,6,9,0,4,0,10,11,8,12,0,0,3,2] [] Required := by
  refine priced 9999 [(588,p 0x3ae9cb50c5a45ad04c931478c41852082902),(118,p 0x3ae9cb50c5a45ad04c831468a41852082902),(235,p 0x1d74d5a85ad24c831468a41852082902),(353,p 0x3a5ad63463142108)] ?_
  decide +kernel

theorem step34772 : Forces 15 137 14 [1,6,9,0,4,0,10,11,8,0,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step34773 : Forces 15 137 14 [1,6,9,13,4,0,10,11,8,0,12,0,3,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step34774 : Forces 15 137 14 [1,6,9,0,4,13,10,11,8,0,12,0,3,2] [] Required := by
  refine priced 9998 [(833,p 0xe9cc59d314916a40a51c78c41852082902),(417,p 0x3a631654a5242908)] ?_
  decide +kernel

theorem step34775 : Forces 15 137 14 [1,6,9,0,4,0,10,11,8,13,12,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step34776 : Forces 15 137 14 [1,6,9,0,4,0,10,11,8,0,12,13,3,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step27482 : Forces 15 137 13 [1,6,9,0,4,0,10,11,8,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step34772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34773⟩, True.intro⟩, step34774⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34775⟩, True.intro⟩, step34776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27483 : Forces 15 137 13 [1,6,9,0,4,0,10,11,8,0,0,12,3,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step15649 : Forces 15 137 12 [1,6,9,0,4,0,10,11,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step27478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27479⟩, True.intro⟩, step27480⟩, True.intro⟩, True.intro⟩, True.intro⟩, step27481⟩, step27482⟩, step27483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27484 : Forces 15 137 13 [1,6,9,0,4,0,10,0,8,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step27485 : Forces 15 137 13 [1,6,9,12,4,0,10,0,8,11,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step27486 : Forces 15 137 13 [1,6,9,0,4,12,10,0,8,11,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step27487 : Forces 15 137 13 [1,6,9,0,4,0,10,12,8,11,0,0,3,2] [] Required := by
  refine priced 9997 [(208,p 0x3ae9cb50e5a45ad04c931478c41852082902),(625,p 0x3ae9cb50c5a45ad04c931478c41852082902),(417,p 0x3a5ad63463142908)] ?_
  decide +kernel

theorem step27488 : Forces 15 137 13 [1,6,9,0,4,0,10,0,8,11,12,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x74e62c731435892e520e4c931478c41852082902)] ?_
  decide +kernel

theorem step27489 : Forces 15 137 13 [1,6,9,0,4,0,10,0,8,11,0,12,3,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step15650 : Forces 15 137 12 [1,6,9,0,4,0,10,0,8,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step27484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27485⟩, True.intro⟩, step27486⟩, True.intro⟩, step27487⟩, True.intro⟩, True.intro⟩, step27488⟩, step27489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27490 : Forces 15 137 13 [1,6,9,0,4,0,10,0,8,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step27491 : Forces 15 137 13 [1,6,9,12,4,0,10,0,8,0,11,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step27492 : Forces 15 137 13 [1,6,9,0,4,12,10,0,8,0,11,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step34777 : Forces 15 137 14 [1,6,9,0,4,0,10,12,8,0,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step34778 : Forces 15 137 14 [1,6,9,13,4,0,10,12,8,0,11,0,3,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step34779 : Forces 15 137 14 [1,6,9,0,4,13,10,12,8,0,11,0,3,2] [] Required := by
  refine priced 9998 [(833,p 0xe9cc59d314916a40a51c78c41852082902),(278,p 0xe9cc5972949162106)] ?_
  decide +kernel

theorem step34780 : Forces 15 137 14 [1,6,9,0,4,0,10,12,8,13,11,0,3,2] [] Required := by
  refine priced 33 [(2,p 0xe9cc58e62873124c931478c41852082902),(1,p 0x74e62c73144c931478c41852082902)] ?_
  decide +kernel

theorem step34781 : Forces 15 137 14 [1,6,9,0,4,0,10,12,8,0,11,13,3,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step27493 : Forces 15 137 13 [1,6,9,0,4,0,10,12,8,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step34777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34778⟩, True.intro⟩, step34779⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34780⟩, True.intro⟩, step34781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27494 : Forces 15 137 13 [1,6,9,0,4,0,10,0,8,12,11,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x74e62c731435892e520e4c931478c41852082902)] ?_
  decide +kernel

theorem step27495 : Forces 15 137 13 [1,6,9,0,4,0,10,0,8,0,11,12,3,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step15651 : Forces 15 137 12 [1,6,9,0,4,0,10,0,8,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step27490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27491⟩, True.intro⟩, step27492⟩, True.intro⟩, step27493⟩, True.intro⟩, step27494⟩, True.intro⟩, step27495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15652 : Forces 15 137 12 [1,6,9,0,4,0,10,0,8,0,0,11,3,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step6877 : Forces 15 137 11 [1,6,9,0,4,0,10,0,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step15646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15647⟩, True.intro⟩, step15648⟩, True.intro⟩, step15649⟩, True.intro⟩, step15650⟩, step15651⟩, step15652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15653 : Forces 15 137 12 [1,6,9,0,4,0,0,10,8,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a4154c831478c41852082902),(2,p 0x1d7572d4914a41344731468841842082102),(2,p 0xeaea94a4913c63142108)] ?_
  decide +kernel

theorem step15654 : Forces 15 137 12 [1,6,9,11,4,0,0,10,8,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step15655 : Forces 15 137 12 [1,6,9,0,4,11,0,10,8,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step27496 : Forces 15 137 13 [1,6,9,0,4,0,11,10,8,0,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xebae98a48b520528e4c831478c41852082902),(2,p 0x75d5cb524529044731468841842082102),(2,p 0x3abaa52923c63142108)] ?_
  decide +kernel

theorem step27497 : Forces 15 137 13 [1,6,9,12,4,0,11,10,8,0,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step27498 : Forces 15 137 13 [1,6,9,0,4,12,11,10,8,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step27499 : Forces 15 137 13 [1,6,9,0,4,0,11,10,8,12,0,0,3,2] [] Required := by
  refine priced 9997 [(208,p 0x3ae9cb50e5a45ad04c931478c41852082902),(625,p 0x3ae9cb50c5a45ad04c931478c41852082902),(417,p 0x3a5ad63463142908)] ?_
  decide +kernel

theorem step34782 : Forces 15 137 14 [1,6,9,0,4,0,11,10,8,0,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step34783 : Forces 15 137 14 [1,6,9,13,4,0,11,10,8,0,12,0,3,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step34784 : Forces 15 137 14 [1,6,9,0,4,13,11,10,8,0,12,0,3,2] [] Required := by
  refine priced 9998 [(833,p 0xe9cc59d314916a40a51c78c41852082902),(278,p 0xe9cc5972949162106)] ?_
  decide +kernel

theorem step34785 : Forces 15 137 14 [1,6,9,0,4,0,11,10,8,13,12,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step34786 : Forces 15 137 14 [1,6,9,0,4,0,11,10,8,0,12,13,3,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step27500 : Forces 15 137 13 [1,6,9,0,4,0,11,10,8,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step34782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34783⟩, True.intro⟩, step34784⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34785⟩, True.intro⟩, step34786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27501 : Forces 15 137 13 [1,6,9,0,4,0,11,10,8,0,0,12,3,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step15656 : Forces 15 137 12 [1,6,9,0,4,0,11,10,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step27496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27497⟩, True.intro⟩, step27498⟩, True.intro⟩, True.intro⟩, True.intro⟩, step27499⟩, step27500⟩, step27501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15657 : Forces 15 137 12 [1,6,9,0,4,0,0,10,8,11,0,0,3,2] [] Required := by
  refine priced 9999 [(233,p 0xeba72d4316916b4154c931468c41852082902),(465,p 0xeba72d42d6916b4154c931468c41852082902),(232,p 0xeba72d42d6916b4154c831468c41852082902),(117,p 0x3a5ad644d18c5162106),(348,p 0xe96b5913463142108)] ?_
  decide +kernel

theorem step27502 : Forces 15 137 13 [1,6,9,0,4,0,0,10,8,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a4154c831478c41852082902),(2,p 0xe9cc5972d4914a41344731468841842082102),(2,p 0xe630a94a4913c63142108)] ?_
  decide +kernel

theorem step27503 : Forces 15 137 13 [1,6,9,12,4,0,0,10,8,0,11,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step27504 : Forces 15 137 13 [1,6,9,0,4,12,0,10,8,0,11,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step34787 : Forces 15 137 14 [1,6,9,0,4,0,12,10,8,0,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step34788 : Forces 15 137 14 [1,6,9,13,4,0,12,10,8,0,11,0,3,2] [] Required := by
  refine collision 2 4 6 8 22 ?_
  decide +kernel

theorem step34789 : Forces 15 137 14 [1,6,9,0,4,13,12,10,8,0,11,0,3,2] [] Required := by
  refine priced 9998 [(833,p 0xe9cc59d314916a40a51c78c41852082902),(278,p 0xe9cc5972949162106)] ?_
  decide +kernel

theorem step34790 : Forces 15 137 14 [1,6,9,0,4,0,12,10,8,13,11,0,3,2] [] Required := by
  refine priced 33 [(2,p 0xe9cc58e62873124c931478c41852082902),(1,p 0x74e62c73144c931478c41852082902)] ?_
  decide +kernel

theorem step34791 : Forces 15 137 14 [1,6,9,0,4,0,12,10,8,0,11,13,3,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step27505 : Forces 15 137 13 [1,6,9,0,4,0,12,10,8,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step34787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34788⟩, True.intro⟩, step34789⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34790⟩, True.intro⟩, step34791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27506 : Forces 15 137 13 [1,6,9,0,4,0,0,10,8,12,11,0,3,2] [] Required := by
  refine priced 9999 [(227,p 0x3a7316398a1cc49754931478c41862083102),(228,p 0x3a7316398a1ac4954c931478c41852082902),(227,p 0x3a7316398a1ac4954c931468c41852082902),(227,p 0x3a7316398a18c4954c831468c41852082902)] ?_
  decide +kernel

theorem step27507 : Forces 15 137 13 [1,6,9,0,4,0,0,10,8,0,11,12,3,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step15658 : Forces 15 137 12 [1,6,9,0,4,0,0,10,8,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step27502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27503⟩, True.intro⟩, step27504⟩, step27505⟩, True.intro⟩, True.intro⟩, step27506⟩, True.intro⟩, step27507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15659 : Forces 15 137 12 [1,6,9,0,4,0,0,10,8,0,0,11,3,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step6878 : Forces 15 137 11 [1,6,9,0,4,0,0,10,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step15653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15654⟩, True.intro⟩, step15655⟩, step15656⟩, True.intro⟩, True.intro⟩, step15657⟩, step15658⟩, step15659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6879 : Forces 15 137 11 [1,6,9,0,4,0,0,0,8,10,0,0,3,2] [] Required := by
  refine priced 50 [(1,p 0x1d74e5a872d25d554931478c41862083102),(1,p 0x1d74e5a872d25d54c931478c41852082902),(1,p 0x1d74e5a862d25d54c931478c41852082902),(1,p 0x1d74e5a862d25d54c831478c41852082902),(2,p 0x3a5ad64d13463142908)] ?_
  decide +kernel

theorem step15660 : Forces 15 137 12 [1,6,9,0,4,0,0,0,8,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925d54c831478c41852082902),(2,p 0x1d398b2e5a9255344731468841842082102),(2,p 0x398c2a52924d13c63142108)] ?_
  decide +kernel

theorem step15661 : Forces 15 137 12 [1,6,9,11,4,0,0,0,8,0,10,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step15662 : Forces 15 137 12 [1,6,9,0,4,11,0,0,8,0,10,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step15663 : Forces 15 137 12 [1,6,9,0,4,0,11,0,8,0,10,0,3,2] [] Required := by
  refine priced 10003 [(326,p 0xe9cc59d35492e520e4c931478c41852082902),(435,p 0xe9cc59d31492e520e4c931478c41852082902),(109,p 0xe9cc5992d492a4a0e44831468a41852082902),(217,p 0x3a73165ca524992838f1cc5162106)] ?_
  decide +kernel

theorem step27508 : Forces 15 137 13 [1,6,9,0,4,0,0,11,8,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a4154c831478c41852082902),(2,p 0xe9cc5972d4914a41344731468841842082102),(2,p 0xe630a94a4913c63142108)] ?_
  decide +kernel

theorem step27509 : Forces 15 137 13 [1,6,9,12,4,0,0,11,8,0,10,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step27510 : Forces 15 137 13 [1,6,9,0,4,12,0,11,8,0,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step34792 : Forces 15 137 14 [1,6,9,0,4,0,12,11,8,0,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step34793 : Forces 15 137 14 [1,6,9,13,4,0,12,11,8,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c99062873103186),(2,p 0x3a73165cb52452904473143188),(2,p 0x1cc61529491e318a)] ?_
  decide +kernel

theorem step34794 : Forces 15 137 14 [1,6,9,0,4,13,12,11,8,0,10,0,3,2] [] Required := by
  refine priced 9998 [(833,p 0xe9cc59d314916a40a51c78c41852082902),(278,p 0xe9cc5972949162106)] ?_
  decide +kernel

theorem step34795 : Forces 15 137 14 [1,6,9,0,4,0,12,11,8,13,10,0,3,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step34796 : Forces 15 137 14 [1,6,9,0,4,0,12,11,8,0,10,13,3,2] [] Required := by
  refine collision 0 3 11 13 16 ?_
  decide +kernel

theorem step27511 : Forces 15 137 13 [1,6,9,0,4,0,12,11,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step34792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step34793⟩, True.intro⟩, step34794⟩, True.intro⟩, True.intro⟩, True.intro⟩, step34795⟩, True.intro⟩, step34796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27512 : Forces 15 137 13 [1,6,9,0,4,0,0,11,8,12,10,0,3,2] [] Required := by
  refine priced 9999 [(227,p 0x3a7316398a1cc49754931478c41862083102),(228,p 0x3a7316398a1ac4954c931478c41852082902),(227,p 0x3a7316398a1ac4954c931468c41852082902),(227,p 0x3a7316398a18c4954c831468c41852082902)] ?_
  decide +kernel

theorem step27513 : Forces 15 137 13 [1,6,9,0,4,0,0,11,8,0,10,12,3,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step15664 : Forces 15 137 12 [1,6,9,0,4,0,0,11,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step27508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27509⟩, True.intro⟩, step27510⟩, step27511⟩, True.intro⟩, True.intro⟩, step27512⟩, True.intro⟩, step27513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15665 : Forces 15 137 12 [1,6,9,0,4,0,0,0,8,11,10,0,3,2] [] Required := by
  refine priced 9999 [(467,p 0xe9cc58e628731265754931478c41862083102),(94,p 0xe9cc58e62873125d54c831478c41852082902),(187,p 0xe9cc58e62863125d54c831478c41852082902),(93,p 0xe9cc58e62863125d344731468a41852082902)] ?_
  decide +kernel

theorem step15666 : Forces 15 137 12 [1,6,9,0,4,0,0,0,8,0,10,11,3,2] [] Required := by
  refine collision 0 3 11 14 16 ?_
  decide +kernel

theorem step6880 : Forces 15 137 11 [1,6,9,0,4,0,0,0,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step15660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15661⟩, True.intro⟩, step15662⟩, step15663⟩, step15664⟩, True.intro⟩, step15665⟩, True.intro⟩, step15666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6881 : Forces 15 137 11 [1,6,9,0,4,0,0,0,8,0,0,10,3,2] [] Required := by
  refine collision 1 3 11 14 15 ?_
  decide +kernel

theorem step2843 : Forces 15 137 10 [1,6,9,0,4,0,0,0,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step6874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step6875⟩, True.intro⟩, step6876⟩, step6877⟩, step6878⟩, True.intro⟩, step6879⟩, step6880⟩, step6881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2844 : Forces 15 137 10 [1,6,0,9,4,0,0,0,8,0,0,0,3,2] [] Required := by
  refine priced 10002 [(63,p 0x3aeba62925d54c9314418834618830c2),(696,p 0x3aeba62925d54c8314398834518828c2),(127,p 0x3aeb25a925554c831439882c518828c2),(127,p 0x3aeae5a9255344731439882c518828c2),(126,p 0x1ac60a52889e318c),(253,p 0xc6304210)] ?_
  decide +kernel

theorem step2845 : Forces 15 137 10 [1,6,0,0,4,9,0,0,8,0,0,0,3,2] [] Required := by
  refine priced 9999 [(312,p 0x3aeba72925d528e612728f34618830c2),(209,p 0x3aeba6a925d528e612728f34618830c2),(208,p 0x3aeba62925d524e612728f34618830c2),(104,p 0x3aeae52924d120e60e728b1c318818c2),(313,p 0x759294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step6882 : Forces 15 137 11 [1,6,0,0,4,0,9,0,8,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c990628f34518828c2),(2,p 0x3aeae5a9254941c88e628d24418820c2),(2,p 0x3abaa52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step15667 : Forces 15 137 12 [1,6,10,0,4,0,9,0,8,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e4c831478c41852082902),(2,p 0x1d7572d492a4a0e44731468841842082102),(2,p 0x1d5d5294926420e3c63142108)] ?_
  decide +kernel

theorem step15668 : Forces 15 137 12 [1,6,10,11,4,0,9,0,8,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c99062873103186),(2,p 0x1d7572d492a4a0e4473143188),(2,p 0xeaea94a49321071e318a)] ?_
  decide +kernel

theorem step15669 : Forces 15 137 12 [1,6,10,0,4,11,9,0,8,0,0,0,3,2] [] Required := by
  refine priced 9999 [(175,p 0xebae9ca4972d0714830941488e41872083902),(410,p 0xebae9ca497290712830941478e41862083102),(58,p 0x75d5cb524a92838941868a41842082102),(877,p 0x3abaa52924c841c2108)] ?_
  decide +kernel

theorem step27514 : Forces 15 137 13 [1,6,10,0,4,0,9,11,8,0,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xebae98a48b520528e4c831478c41852082902),(2,p 0x75d5cb524529044731468841842082102),(2,p 0x3abaa52923c63142108)] ?_
  decide +kernel

theorem step27515 : Forces 15 137 13 [1,6,10,12,4,0,9,11,8,0,0,0,3,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step27516 : Forces 15 137 13 [1,6,10,0,4,12,9,11,8,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step27517 : Forces 15 137 13 [1,6,10,0,4,0,9,11,8,12,0,0,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step27518 : Forces 15 137 13 [1,6,10,0,4,0,9,11,8,0,12,0,3,2] [] Required := by
  refine priced 10000 [(699,p 0x74e62ce98a48b520528e4c931478c41852082902),(131,p 0x74e62ce96a48b520528e4c831468a41852082902),(43,p 0x3a73165cb524529044731458a41852082902),(262,p 0x74e62cb94a48f1cc5162106)] ?_
  decide +kernel

theorem step27519 : Forces 15 137 13 [1,6,10,0,4,0,9,11,8,0,0,12,3,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step15670 : Forces 15 137 12 [1,6,10,0,4,0,9,11,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step27514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27515⟩, True.intro⟩, step27516⟩, True.intro⟩, True.intro⟩, True.intro⟩, step27517⟩, step27518⟩, step27519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27520 : Forces 15 137 13 [1,6,10,0,4,0,9,0,8,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step27521 : Forces 15 137 13 [1,6,10,12,4,0,9,0,8,11,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step27522 : Forces 15 137 13 [1,6,10,0,4,12,9,0,8,11,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step27523 : Forces 15 137 13 [1,6,10,0,4,0,9,12,8,11,0,0,3,2] [] Required := by
  refine priced 9997 [(208,p 0x3ae9cb50e5a45ad04c931478c41852082902),(625,p 0x3ae9cb50c5a45ad04c931478c41852082902),(417,p 0x3a5ad63463142908)] ?_
  decide +kernel

theorem step27524 : Forces 15 137 13 [1,6,10,0,4,0,9,0,8,11,12,0,3,2] [] Required := by
  refine priced 11 [(1,p 0x74e62c731435892e520e4c931478c41852082902)] ?_
  decide +kernel

theorem step27525 : Forces 15 137 13 [1,6,10,0,4,0,9,0,8,11,0,12,3,2] [] Required := by
  refine collision 0 3 11 14 17 ?_
  decide +kernel

theorem step15671 : Forces 15 137 12 [1,6,10,0,4,0,9,0,8,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step27520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27521⟩, True.intro⟩, step27522⟩, True.intro⟩, step27523⟩, True.intro⟩, True.intro⟩, step27524⟩, step27525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15672 : Forces 15 137 12 [1,6,10,0,4,0,9,0,8,0,11,0,3,2] [] Required := by
  refine priced 10003 [(326,p 0xe9cc59d35492e520e4c931478c41852082902),(435,p 0xe9cc59d31492e520e4c931478c41852082902),(109,p 0xe9cc5992d492a4a0e44831468a41852082902),(217,p 0x3a73165ca524992838f1cc5162106)] ?_
  decide +kernel

theorem step15673 : Forces 15 137 12 [1,6,10,0,4,0,9,0,8,0,0,11,3,2] [] Required := by
  refine collision 1 3 11 14 16 ?_
  decide +kernel

theorem step6883 : Forces 15 137 11 [1,6,10,0,4,0,9,0,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step15667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step15668⟩, True.intro⟩, step15669⟩, True.intro⟩, step15670⟩, True.intro⟩, step15671⟩, step15672⟩, step15673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6884 : Forces 15 137 11 [1,6,0,10,4,0,9,0,8,0,0,0,3,2] [] Required := by
  refine priced 50 [(1,p 0x1d75d31492e520e4c9314398834518828c2),(3,p 0x1d75d31492e520e4c8314398834518828c2),(1,p 0x1d7572d492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step6885 : Forces 15 137 11 [1,6,0,0,4,10,9,0,8,0,0,0,3,2] [] Required := by
  refine priced 10000 [(128,p 0x1d75d3949325a0e29061482933c718838c2),(513,p 0x1d75d39492e520e250612828f34618830c2),(449,p 0x75954a524992838b1c318818c2),(128,p 0x75754a52499083891c318818c2)] ?_
  decide +kernel

theorem step15674 : Forces 15 137 12 [1,6,0,0,4,0,9,10,8,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a40a51c990628f34518828c2),(2,p 0xebab96a48a52088e628d24418820c2),(2,p 0x75754a52478c62891c318818c2)] ?_
  decide +kernel

theorem step15675 : Forces 15 137 12 [1,6,11,0,4,0,9,10,8,0,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step15676 : Forces 15 137 12 [1,6,0,11,4,0,9,10,8,0,0,0,3,2] [] Required := by
  refine priced 9998 [(469,p 0xebae9aa48b520528e4c9314398834518828c2),(156,p 0xebae96a48b520528e4c9314398834518828c2),(312,p 0x75d6cb524529044831431882c518828c2),(313,p 0x1d5d529491e318a1c318818c2)] ?_
  decide +kernel

theorem step15677 : Forces 15 137 12 [1,6,0,0,4,11,9,10,8,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62922d4814a38f34518828c2),(2,p 0x1d7572d4914a40d24418820c2),(2,p 0xeaea94a4891c318818c2)] ?_
  decide +kernel

theorem step15678 : Forces 15 137 12 [1,6,0,0,4,0,9,10,8,11,0,0,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step15679 : Forces 15 137 12 [1,6,0,0,4,0,9,10,8,0,11,0,3,2] [] Required := by
  refine priced 10004 [(429,p 0xe9cc59d314916a40a51c992628f34518828c2),(357,p 0xe9cc59d314916a40a51c992628f2c518828c2),(143,p 0x74e62cb96a48a52088e628d2c518828c2),(214,p 0x3a73165ca52478e628b1c318818c2)] ?_
  decide +kernel

theorem step15680 : Forces 15 137 12 [1,6,0,0,4,0,9,10,8,0,0,11,3,2] [] Required := by
  refine priced 9997 [(263,p 0x75d394916a40a51c992628f34518828c2),(263,p 0x75d314916a40a51c992628f34518828c2),(263,p 0x75d314916a40a51c992628f2c518828c2),(790,p 0x5ca52868c628b1c318818c2)] ?_
  decide +kernel

theorem step6886 : Forces 15 137 11 [1,6,0,0,4,0,9,10,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step15674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15675⟩, step15676⟩, True.intro⟩, step15677⟩, True.intro⟩, True.intro⟩, True.intro⟩, step15678⟩, step15679⟩, step15680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6887 : Forces 15 137 11 [1,6,0,0,4,0,9,0,8,10,0,0,3,2] [] Required := by
  refine priced 34 [(2,p 0x1d74e5a86ad25ca41c992628f34518828c2),(1,p 0x1d74e5a85ad254a41c990628f2c518828c2),(1,p 0x3a5ad64c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step6888 : Forces 15 137 11 [1,6,0,0,4,0,9,0,8,0,10,0,3,2] [] Required := by
  refine priced 10001 [(135,p 0x1d398b3a72925ca41c992628f34518828c2),(676,p 0x1d398b3a62925ca41c992628f34518828c2),(270,p 0x1d398b2e52924c941c78e628b2c318818c2)] ?_
  decide +kernel

theorem step15681 : Forces 15 137 12 [1,6,0,0,4,0,9,0,8,0,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c990628f34518828c2),(2,p 0xeae5a9254941c88e628d24418820c2),(2,p 0xbaa52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step15682 : Forces 15 137 12 [1,6,11,0,4,0,9,0,8,0,0,10,3,2] [] Required := by
  refine priced 10001 [(385,p 0x75d39492e520e4c931478c41852082902),(192,p 0x75d31492a520e4c831478c41852082902),(192,p 0x7592d492a4a0e44731468a41852082902),(769,p 0x655294926420e3c63142908),(193,p 0x5d5294926420e3463142908)] ?_
  decide +kernel

theorem step15683 : Forces 15 137 12 [1,6,0,11,4,0,9,0,8,0,0,10,3,2] [] Required := by
  refine collision 3 5 11 14 15 ?_
  decide +kernel

theorem step15684 : Forces 15 137 12 [1,6,0,0,4,11,9,0,8,0,0,10,3,2] [] Required := by
  refine collision 4 6 11 14 15 ?_
  decide +kernel

theorem step15685 : Forces 15 137 12 [1,6,0,0,4,0,9,11,8,0,0,10,3,2] [] Required := by
  refine priced 9997 [(263,p 0x75d394916a40a51c992628f34518828c2),(263,p 0x75d314916a40a51c992628f34518828c2),(263,p 0x75d314916a40a51c992628f2c518828c2),(790,p 0x5ca52868c628b1c318818c2)] ?_
  decide +kernel

theorem step15686 : Forces 15 137 12 [1,6,0,0,4,0,9,0,8,11,0,10,3,2] [] Required := by
  refine priced 9999 [(357,p 0x74e5a872d25ca41c992628f34618830c2),(357,p 0x74e5a872d25ca41c992628f34518828c2),(715,p 0x5ad64c841c68c628b1c318818c2)] ?_
  decide +kernel

theorem step15687 : Forces 15 137 12 [1,6,0,0,4,0,9,0,8,0,11,10,3,2] [] Required := by
  refine priced 10003 [(217,p 0x3a62925ca41c990628f34518828c2),(435,p 0x3a629254941c990628f2c518828c2),(218,p 0x3a5a9254941c88e628d2c518828c2),(652,p 0x2e52924c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step6889 : Forces 15 137 11 [1,6,0,0,4,0,9,0,8,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step15681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15682⟩, step15683⟩, True.intro⟩, step15684⟩, True.intro⟩, step15685⟩, True.intro⟩, step15686⟩, step15687⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2846 : Forces 15 137 10 [1,6,0,0,4,0,9,0,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step6882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6883⟩, step6884⟩, True.intro⟩, step6885⟩, True.intro⟩, step6886⟩, True.intro⟩, step6887⟩, step6888⟩, step6889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6890 : Forces 15 137 11 [1,6,0,0,4,0,0,9,8,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62922d482a990628f34518828c2),(2,p 0x3aeae5a9229482688e628d24418820c2),(2,p 0x1d5d529492278c62891c318818c2)] ?_
  decide +kernel

theorem step6891 : Forces 15 137 11 [1,6,10,0,4,0,0,9,8,0,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step6892 : Forces 15 137 11 [1,6,0,10,4,0,0,9,8,0,0,0,3,2] [] Required := by
  refine priced 10001 [(112,p 0x1d75d314916a4154c8314418834518828c2),(675,p 0x1d75d314916a4154c8314398834518828c2),(112,p 0x1d7592d4914a4154c8314398834518828c2),(112,p 0x1d757294914a4134c731439882c518828c2)] ?_
  decide +kernel

theorem step6893 : Forces 15 137 11 [1,6,0,0,4,10,0,9,8,0,0,0,3,2] [] Required := by
  refine priced 10004 [(870,p 0x1d75d314916a41524e612728f34518828c2),(217,p 0x757294a0e738b1c318818c2),(217,p 0x1d5ca52839ce1c318818c2)] ?_
  decide +kernel

theorem step6894 : Forces 15 137 11 [1,6,0,0,4,0,10,9,8,0,0,0,3,2] [] Required := by
  refine priced 10002 [(596,p 0x1d75d314916a40a51c992628f34518828c2),(199,p 0x1d75d2d4916a40a51c992628d2c518828c2),(66,p 0xebac96a48a520890628d2c518828c2),(132,p 0x75d5ca52478e628b24318818c2),(332,p 0x75754a52468c628b1c318818c2)] ?_
  decide +kernel

theorem step6895 : Forces 15 137 11 [1,6,0,0,4,0,0,9,8,10,0,0,3,2] [] Required := by
  refine priced 9997 [(57,p 0x1d74e5a872d231682ea9462913c618830c2),(170,p 0x1d74e5a872d22d682ea94628f34518828c2),(568,p 0x1d74e5a862d22d682a990628f34518828c2),(512,p 0x1d2d6b2268c628b1c318818c2)] ?_
  decide +kernel

theorem step6896 : Forces 15 137 11 [1,6,0,0,4,0,0,9,8,0,10,0,3,2] [] Required := by
  refine priced 10000 [(286,p 0x1d398b3a6a922d482a992628f34518828c2),(571,p 0x1d398b3a62922d482a992628f34518828c2),(286,p 0x3a6316294a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step6897 : Forces 15 137 11 [1,6,0,0,4,0,0,9,8,0,0,10,3,2] [] Required := by
  refine priced 9998 [(55,p 0xeba729231482a992628f34618830c2),(110,p 0xeba72922d482a992628f34518828c2),(494,p 0xeba62922d482a992628f34518828c2),(110,p 0xeba62922d482a992628f2c518828c2),(385,p 0x65529492268c628b1c318818c2),(384,p 0x17294a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step2847 : Forces 15 137 10 [1,6,0,0,4,0,0,9,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step6890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step6891⟩, step6892⟩, True.intro⟩, step6893⟩, step6894⟩, True.intro⟩, True.intro⟩, step6895⟩, step6896⟩, step6897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2848 : Forces 15 137 10 [1,6,0,0,4,0,0,0,8,9,0,0,3,2] [] Required := by
  refine priced 10001 [(111,p 0x3ae9cb50e5a4baea94628f3c618830c2),(111,p 0x3ae9cb50e5a4baaa92628f34618830c2),(222,p 0x3ae9cb50e5a4baa992628f34518828c2),(334,p 0x3ae9cb50c5a4baa990628f34518828c2),(444,p 0x74b5ac9a268c628b1c318818c2),(334,p 0x739c18c6)] ?_
  decide +kernel

theorem step2849 : Forces 15 137 10 [1,6,0,0,4,0,0,0,8,0,9,0,3,2] [] Required := by
  refine priced 9997 [(306,p 0x3a731674e524baa992628f34618830c2),(408,p 0x3a731674d524baa992628f34518828c2),(102,p 0x3a73165cb524aa6890628d2c518828c2),(204,p 0x3a73165ca5249a678e628b24318818c2),(409,p 0x44739c18c6)] ?_
  decide +kernel

theorem step2850 : Forces 15 137 10 [1,6,0,0,4,0,0,0,8,0,0,9,3,2] [] Required := by
  refine priced 9998 [(192,p 0x1d74e524baa992628f34518828c2),(193,p 0x1d74d524aaa992628f34518828c2),(192,p 0x1d74c524aaa992628f34518828c2),(192,p 0x1d74c524aaa990628f34518828c2),(193,p 0x1954a5249a278c628b1c318818c2),(576,p 0x1954a5249a268c628b1c318818c2)] ?_
  decide +kernel

theorem step1609 : Forces 15 137 9 [1,6,0,0,4,0,0,0,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step2842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step2843⟩, step2844⟩, True.intro⟩, step2845⟩, step2846⟩, step2847⟩, True.intro⟩, step2848⟩, step2849⟩, step2850⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
