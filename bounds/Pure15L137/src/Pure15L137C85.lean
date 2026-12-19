import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4714 : Forces 15 137 11 [1,3,0,0,6,0,9,0,8,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c990628f34518828c2),(2,p 0x3aeae5a9254941c88e628d24418820c2),(2,p 0x3abaa52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step10407 : Forces 15 137 12 [1,3,10,0,6,0,9,0,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e4c831478c41852082902),(2,p 0x1d7572d492a4a0e44731468841842082102),(2,p 0x1d5d5294926420e3c63142108)] ?_
  decide +kernel

theorem step10408 : Forces 15 137 12 [1,3,10,11,6,0,9,0,8,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62925ca41c99062873103186),(2,p 0x1d7572d492a4a0e4473143188),(2,p 0xeaea94a49321071e318a)] ?_
  decide +kernel

theorem step10409 : Forces 15 137 12 [1,3,10,0,6,11,9,0,8,0,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0xebae98a497290712830941478c41862083102),(370,p 0x3ab94a5084202108),(1482,p 0x195ca5284210)] ?_
  decide +kernel

theorem step19696 : Forces 15 137 13 [1,3,10,0,6,0,9,11,8,0,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xebae98a48b520528e4c831478c41852082902),(2,p 0x75d5cb524529044731468841842082102),(2,p 0x3abaa52923c63142108)] ?_
  decide +kernel

theorem step19697 : Forces 15 137 13 [1,3,10,12,6,0,9,11,8,0,0,0,5,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step19698 : Forces 15 137 13 [1,3,10,0,6,12,9,11,8,0,0,0,5,2] [] Required := by
  refine priced 16 [(1,p 0x1d7592d4916a40a51c78c41862083102),(3,p 0x75754a5242108),(5,p 0x5ad6)] ?_
  decide +kernel

theorem step19699 : Forces 15 137 13 [1,3,10,0,6,0,9,11,8,12,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step38792 : Forces 15 137 16 [1,3,10,0,6,0,9,11,8,0,12,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step38793 : Forces 15 137 16 [1,3,10,15,6,0,9,11,8,0,12,0,5,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step38794 : Forces 15 137 16 [1,3,10,0,6,15,9,11,8,0,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xe9cc5992d4914a40a51c68a41852082902),(2,p 0xc6305294)] ?_
  decide +kernel

theorem step38795 : Forces 15 137 16 [1,3,10,0,6,0,9,11,8,15,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x74e62c63144c831468a41852082902),(1,p 0xc630318c)] ?_
  decide +kernel

theorem step38796 : Forces 15 137 16 [1,3,10,0,6,0,9,11,8,0,12,15,5,2] [] Required := by
  refine collision 6 8 11 13 20 ?_
  decide +kernel

theorem step35985 : Forces 15 137 15 [1,3,10,0,6,0,9,11,8,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step38792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38793⟩, True.intro⟩, step38794⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38795⟩, True.intro⟩, step38796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29885 : Forces 15 137 14 [1,3,10,0,6,0,9,11,8,0,12,0,5,2] [] Required := by
  refine advance 0 3 ?_ step35985
  decide +kernel

theorem step19700 : Forces 15 137 13 [1,3,10,0,6,0,9,11,8,0,12,0,5,2] [] Required := by
  refine advance 1 3 ?_ step29885
  decide +kernel

theorem step19701 : Forces 15 137 13 [1,3,10,0,6,0,9,11,8,0,0,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step10410 : Forces 15 137 12 [1,3,10,0,6,0,9,11,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step19696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19697⟩, True.intro⟩, step19698⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19699⟩, step19700⟩, step19701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19702 : Forces 15 137 13 [1,3,10,0,6,0,9,0,8,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step19703 : Forces 15 137 13 [1,3,10,12,6,0,9,0,8,11,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c99062873103186),(2,p 0xeba5ad42d692a4a0e4473143188),(2,p 0xe96b59321071e318a)] ?_
  decide +kernel

theorem step19704 : Forces 15 137 13 [1,3,10,0,6,12,9,0,8,11,0,0,5,2] [] Required := by
  refine priced 42 [(1,p 0x75d396a1cb4972d0714830a41478e41862083102),(2,p 0x75d396a1cb497290712830941478c41862083102),(2,p 0x3a5ad64c841c2108)] ?_
  decide +kernel

theorem step38797 : Forces 15 137 16 [1,3,10,0,6,0,9,12,8,11,0,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad04c831478c41852082902),(2,p 0x1d74b5a85ad244731468841842082102),(2,p 0x3a5ad63c63142108)] ?_
  decide +kernel

theorem step38798 : Forces 15 137 16 [1,3,10,15,6,0,9,12,8,11,0,0,5,2] [] Required := by
  refine collision 2 5 7 10 31 ?_
  decide +kernel

theorem step38799 : Forces 15 137 16 [1,3,10,0,6,15,9,12,8,11,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step40638 : Forces 15 137 17 [1,3,10,0,6,0,9,12,8,11,15,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc58e62863124c831478c41852082902),(2,p 0x3a731644731468841842082102),(2,p 0x73183c63142108)] ?_
  decide +kernel

theorem step40639 : Forces 15 137 17 [1,3,10,16,6,0,9,12,8,11,15,0,5,2] [] Required := by
  refine collision 2 4 9 11 26 ?_
  decide +kernel

theorem step40640 : Forces 15 137 17 [1,3,10,0,6,16,9,12,8,11,15,0,5,2] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step40641 : Forces 15 137 17 [1,3,10,0,6,0,9,12,8,11,15,16,5,2] [] Required := by
  refine collision 6 8 11 13 21 ?_
  decide +kernel

theorem step38800 : Forces 15 137 16 [1,3,10,0,6,0,9,12,8,11,15,0,5,2] [] Required := by
  refine splitGap ?_ step40638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40639⟩, True.intro⟩, step40640⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38801 : Forces 15 137 16 [1,3,10,0,6,0,9,12,8,11,0,15,5,2] [] Required := by
  refine collision 7 9 11 13 20 ?_
  decide +kernel

theorem step35986 : Forces 15 137 15 [1,3,10,0,6,0,9,12,8,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step38797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38798⟩, True.intro⟩, step38799⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38800⟩, step38801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29886 : Forces 15 137 14 [1,3,10,0,6,0,9,12,8,11,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step35986
  decide +kernel

theorem step19705 : Forces 15 137 13 [1,3,10,0,6,0,9,12,8,11,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step29886
  decide +kernel

theorem step19706 : Forces 15 137 13 [1,3,10,0,6,0,9,0,8,11,12,0,5,2] [] Required := by
  refine priced 9999 [(351,p 0x74e62c731439892e5a0e54931478c41862083102),(175,p 0x74e62c731439892e520e4c831478c41852082902),(351,p 0x74e62c731431892e520e4c831478a41852082902),(176,p 0x18c608420318c)] ?_
  decide +kernel

theorem step19707 : Forces 15 137 13 [1,3,10,0,6,0,9,0,8,11,0,12,5,2] [] Required := by
  refine collision 8 10 11 14 19 ?_
  decide +kernel

theorem step10411 : Forces 15 137 12 [1,3,10,0,6,0,9,0,8,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step19702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19703⟩, True.intro⟩, step19704⟩, True.intro⟩, step19705⟩, True.intro⟩, True.intro⟩, step19706⟩, step19707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19708 : Forces 15 137 13 [1,3,10,0,6,0,9,0,8,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step19709 : Forces 15 137 13 [1,3,10,12,6,0,9,0,8,0,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step38802 : Forces 15 137 16 [1,3,10,0,6,12,9,0,8,0,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step38803 : Forces 15 137 16 [1,3,10,15,6,12,9,0,8,0,11,0,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step38804 : Forces 15 137 16 [1,3,10,0,6,12,9,15,8,0,11,0,5,2] [] Required := by
  refine priced 10002 [(455,p 0xe9cc59d314916a40a51c78c41862083102),(454,p 0x74e62cc96a48a52068a41852082902),(2273,p 0xc6305294)] ?_
  decide +kernel

theorem step38805 : Forces 15 137 16 [1,3,10,0,6,12,9,0,8,15,11,0,5,2] [] Required := by
  refine priced 9998 [(769,p 0x3a7316398a1ac497290712830941478c41862083102),(1539,p 0xc6304210)] ?_
  decide +kernel

theorem step40642 : Forces 15 137 17 [1,3,10,0,6,12,9,0,8,0,11,15,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe98a497290712830841478c41852082902),(2,p 0x5cb524a92838841868841842082102),(2,p 0x2a52924c841c2108)] ?_
  decide +kernel

theorem step40643 : Forces 15 137 17 [1,3,10,16,6,12,9,0,8,0,11,15,5,2] [] Required := by
  refine collision 3 5 11 14 22 ?_
  decide +kernel

theorem step40644 : Forces 15 137 17 [1,3,10,0,6,12,9,16,8,0,11,15,5,2] [] Required := by
  refine collision 6 9 10 14 33 ?_
  decide +kernel

theorem step40645 : Forces 15 137 17 [1,3,10,0,6,12,9,0,8,16,11,15,5,2] [] Required := by
  refine collision 4 7 9 11 27 ?_
  decide +kernel

theorem step38806 : Forces 15 137 16 [1,3,10,0,6,12,9,0,8,0,11,15,5,2] [] Required := by
  refine splitGap ?_ step40642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40643⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40644⟩, True.intro⟩, step40645⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35987 : Forces 15 137 15 [1,3,10,0,6,12,9,0,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step38802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38803⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38804⟩, True.intro⟩, step38805⟩, True.intro⟩, step38806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29887 : Forces 15 137 14 [1,3,10,0,6,12,9,0,8,0,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step35987
  decide +kernel

theorem step19710 : Forces 15 137 13 [1,3,10,0,6,12,9,0,8,0,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step29887
  decide +kernel

theorem step38807 : Forces 15 137 16 [1,3,10,0,6,0,9,12,8,0,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step38808 : Forces 15 137 16 [1,3,10,15,6,0,9,12,8,0,11,0,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step38809 : Forces 15 137 16 [1,3,10,0,6,15,9,12,8,0,11,0,5,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step40646 : Forces 15 137 17 [1,3,10,0,6,0,9,12,8,15,11,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc58e62863124c831478c41852082902),(2,p 0x3a731644731468841842082102),(2,p 0x73183c63142108)] ?_
  decide +kernel

theorem step40647 : Forces 15 137 17 [1,3,10,16,6,0,9,12,8,15,11,0,5,2] [] Required := by
  refine collision 2 4 9 11 26 ?_
  decide +kernel

theorem step42132 : Forces 15 137 18 [1,3,10,0,6,16,9,12,8,15,11,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1d398b1cc50c62478c41852082902),(2,p 0x74e62c68841842082102),(2,p 0xe6302108)] ?_
  decide +kernel

theorem step42133 : Forces 15 137 18 [1,3,10,17,6,16,9,12,8,15,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step42134 : Forces 15 137 18 [1,3,10,0,6,16,9,12,8,15,11,17,5,2] [] Required := by
  refine collision 4 6 11 13 22 ?_
  decide +kernel

theorem step40648 : Forces 15 137 17 [1,3,10,0,6,16,9,12,8,15,11,0,5,2] [] Required := by
  refine splitGap ?_ step42132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step42133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40649 : Forces 15 137 17 [1,3,10,0,6,0,9,12,8,15,11,16,5,2] [] Required := by
  refine collision 8 10 11 14 23 ?_
  decide +kernel

theorem step38810 : Forces 15 137 16 [1,3,10,0,6,0,9,12,8,15,11,0,5,2] [] Required := by
  refine splitGap ?_ step40646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40647⟩, True.intro⟩, step40648⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38811 : Forces 15 137 16 [1,3,10,0,6,0,9,12,8,0,11,15,5,2] [] Required := by
  refine collision 7 9 11 13 20 ?_
  decide +kernel

theorem step35988 : Forces 15 137 15 [1,3,10,0,6,0,9,12,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step38807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38808⟩, True.intro⟩, step38809⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38810⟩, True.intro⟩, step38811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29888 : Forces 15 137 14 [1,3,10,0,6,0,9,12,8,0,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step35988
  decide +kernel

theorem step19711 : Forces 15 137 13 [1,3,10,0,6,0,9,12,8,0,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step29888
  decide +kernel

theorem step19712 : Forces 15 137 13 [1,3,10,0,6,0,9,0,8,12,11,0,5,2] [] Required := by
  refine priced 9999 [(253,p 0x74e62c731439892e5a0e54931478c41862083102),(253,p 0x74e62c731439892e520e4c931478c41862083102),(380,p 0x74e62c731431892e520e4c831468a41852082902),(127,p 0x18c608420318c)] ?_
  decide +kernel

theorem step19713 : Forces 15 137 13 [1,3,10,0,6,0,9,0,8,0,11,12,5,2] [] Required := by
  refine priced 20 [(1,p 0x1d2d492a4a0e44731458a41852082902),(2,p 0x172949264a0e3c731458a41842082102),(6,p 0x14a508420318c)] ?_
  decide +kernel

theorem step10412 : Forces 15 137 12 [1,3,10,0,6,0,9,0,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step19708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19709⟩, True.intro⟩, step19710⟩, True.intro⟩, step19711⟩, True.intro⟩, step19712⟩, True.intro⟩, step19713⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10413 : Forces 15 137 12 [1,3,10,0,6,0,9,0,8,0,0,11,5,2] [] Required := by
  refine priced 10000 [(952,p 0x7592d492a4a0e44731468a41852082902),(477,p 0x5d5294926420e3c63142908),(476,p 0x5d529491084063182108),(2381,p 0xb94a508420318c)] ?_
  decide +kernel

theorem step4715 : Forces 15 137 11 [1,3,10,0,6,0,9,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step10407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step10408⟩, True.intro⟩, step10409⟩, True.intro⟩, step10410⟩, True.intro⟩, step10411⟩, step10412⟩, step10413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4716 : Forces 15 137 11 [1,3,0,10,6,0,9,0,8,0,0,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x1d75d31492e520e4c8314398834518828c2),(527,p 0x1d75931492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step10414 : Forces 15 137 12 [1,3,0,0,6,10,9,0,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d31492e520e250610828f34518828c2),(2,p 0xebab96a495250710830d24418820c2),(2,p 0x75754a52499083891c318818c2)] ?_
  decide +kernel

theorem step10415 : Forces 15 137 12 [1,3,11,0,6,10,9,0,8,0,0,0,5,2] [] Required := by
  refine priced 10003 [(741,p 0xebae98a497290712830941478c41862083102),(370,p 0x3ab94a5084202108),(1482,p 0x195ca5284210)] ?_
  decide +kernel

theorem step10416 : Forces 15 137 12 [1,3,0,11,6,10,9,0,8,0,0,0,5,2] [] Required := by
  refine priced 25 [(1,p 0xebae9ca49729071483094144a083c718838c2),(1,p 0x75d74c524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step10417 : Forces 15 137 12 [1,3,0,0,6,10,9,11,8,0,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step10418 : Forces 15 137 12 [1,3,0,0,6,10,9,0,8,11,0,0,5,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step19714 : Forces 15 137 13 [1,3,0,0,6,10,9,0,8,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step19715 : Forces 15 137 13 [1,3,12,0,6,10,9,0,8,0,11,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step19716 : Forces 15 137 13 [1,3,0,12,6,10,9,0,8,0,11,0,5,2] [] Required := by
  refine priced 10000 [(91,p 0x3a731674e524b9483894184a0a34618830c2),(454,p 0x3a731674c524b9483894184a0a34518828c2),(182,p 0x3a731674c524a948389418420a2c518828c2),(182,p 0x3a731664b524a928388418420a2c518828c2),(182,p 0xe98c597294926420e1c318818c2),(182,p 0x1cc615294926420e1c318818c2)] ?_
  decide +kernel

theorem step19717 : Forces 15 137 13 [1,3,0,0,6,10,9,12,8,0,11,0,5,2] [] Required := by
  refine priced 9999 [(625,p 0x1d398b3a62922d4814a38f34518828c2),(208,p 0x1d398b365a922d4814a38f34518828c2),(417,p 0x74d62cb94a48b1c318818c2)] ?_
  decide +kernel

theorem step19718 : Forces 15 137 13 [1,3,0,0,6,10,9,0,8,12,11,0,5,2] [] Required := by
  refine priced 9996 [(208,p 0x74e62c731439892e5a0e29061482913c618830c2),(625,p 0x74e62c731439892e520e250612828f34518828c2)] ?_
  decide +kernel

theorem step19719 : Forces 15 137 13 [1,3,0,0,6,10,9,0,8,0,11,12,5,2] [] Required := by
  refine collision 5 7 11 14 19 ?_
  decide +kernel

theorem step10419 : Forces 15 137 12 [1,3,0,0,6,10,9,0,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step19714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19715⟩, step19716⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19717⟩, True.intro⟩, step19718⟩, True.intro⟩, step19719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10420 : Forces 15 137 12 [1,3,0,0,6,10,9,0,8,0,0,11,5,2] [] Required := by
  refine collision 4 6 11 13 16 ?_
  decide +kernel

theorem step4717 : Forces 15 137 11 [1,3,0,0,6,10,9,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step10414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10415⟩, step10416⟩, True.intro⟩, True.intro⟩, True.intro⟩, step10417⟩, True.intro⟩, step10418⟩, step10419⟩, step10420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10421 : Forces 15 137 12 [1,3,0,0,6,0,9,10,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d75d314916a40a51c990628f34518828c2),(2,p 0xebab96a48a52088e628d24418820c2),(2,p 0x75754a52478c62891c318818c2)] ?_
  decide +kernel

theorem step19720 : Forces 15 137 13 [1,3,11,0,6,0,9,10,8,0,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xebae98a48b520528e4c831478c41852082902),(2,p 0x75d5cb524529044731468841842082102),(2,p 0x3abaa52923c63142108)] ?_
  decide +kernel

theorem step19721 : Forces 15 137 13 [1,3,11,12,6,0,9,10,8,0,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step19722 : Forces 15 137 13 [1,3,11,0,6,12,9,10,8,0,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step19723 : Forces 15 137 13 [1,3,11,0,6,0,9,10,8,12,0,0,5,2] [] Required := by
  refine priced 9999 [(714,p 0x3ae9cb50b5a45ad04c931468a41852082902),(357,p 0x1d74c5a85ad24c831468a41852082902),(179,p 0x3a5ad63c63142108),(179,p 0xe96b5863182108)] ?_
  decide +kernel

theorem step29889 : Forces 15 137 14 [1,3,11,0,6,0,9,10,8,0,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step29890 : Forces 15 137 14 [1,3,11,13,6,0,9,10,8,0,12,0,5,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step29891 : Forces 15 137 14 [1,3,11,0,6,13,9,10,8,0,12,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step29892 : Forces 15 137 14 [1,3,11,0,6,0,9,10,8,13,12,0,5,2] [] Required := by
  refine priced 10003 [(351,p 0x74e62c73144c831478a41852082902),(702,p 0x74e62c73144c831468a41852082902),(175,p 0x73183c63142108),(702,p 0x318c)] ?_
  decide +kernel

theorem step29893 : Forces 15 137 14 [1,3,11,0,6,0,9,10,8,0,12,13,5,2] [] Required := by
  refine collision 7 9 11 13 18 ?_
  decide +kernel

theorem step19724 : Forces 15 137 13 [1,3,11,0,6,0,9,10,8,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step29889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step29890⟩, True.intro⟩, step29891⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29892⟩, True.intro⟩, step29893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19725 : Forces 15 137 13 [1,3,11,0,6,0,9,10,8,0,0,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step10422 : Forces 15 137 12 [1,3,11,0,6,0,9,10,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step19720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19721⟩, True.intro⟩, step19722⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19723⟩, step19724⟩, step19725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10423 : Forces 15 137 12 [1,3,0,11,6,0,9,10,8,0,0,0,5,2] [] Required := by
  refine priced 10003 [(769,p 0xebae98a48b520528e4c8314398834518828c2),(257,p 0xebab96a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step10424 : Forces 15 137 12 [1,3,0,0,6,11,9,10,8,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3aeba62922d4814a38f34518828c2),(2,p 0x1d7572d4914a40d24418820c2),(2,p 0xeaea94a4891c318818c2)] ?_
  decide +kernel

theorem step10425 : Forces 15 137 12 [1,3,0,0,6,0,9,10,8,11,0,0,5,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step19726 : Forces 15 137 13 [1,3,0,0,6,0,9,10,8,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c990628f34518828c2),(2,p 0x74e62cb96a48a52088e628d24418820c2),(2,p 0x731854a52478c62891c318818c2)] ?_
  decide +kernel

theorem step29894 : Forces 15 137 14 [1,3,12,0,6,0,9,10,8,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step29895 : Forces 15 137 14 [1,3,12,13,6,0,9,10,8,0,11,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step29896 : Forces 15 137 14 [1,3,12,0,6,13,9,10,8,0,11,0,5,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step29897 : Forces 15 137 14 [1,3,12,0,6,0,9,10,8,13,11,0,5,2] [] Required := by
  refine priced 10000 [(91,p 0xe9cc58e62873124c931478c41862083102),(454,p 0xe9cc58e62863124c931478c41852082902),(182,p 0xe9cc58e62863124c831468a41852082902),(182,p 0x74e62c631444831468a41852082902),(182,p 0x3a63163c73142908),(182,p 0x73183463142108)] ?_
  decide +kernel

theorem step29898 : Forces 15 137 14 [1,3,12,0,6,0,9,10,8,0,11,13,5,2] [] Required := by
  refine collision 7 9 11 13 18 ?_
  decide +kernel

theorem step19727 : Forces 15 137 13 [1,3,12,0,6,0,9,10,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step29894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step29895⟩, True.intro⟩, step29896⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29897⟩, True.intro⟩, step29898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19728 : Forces 15 137 13 [1,3,0,12,6,0,9,10,8,0,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step19729 : Forces 15 137 13 [1,3,0,0,6,12,9,10,8,0,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step19730 : Forces 15 137 13 [1,3,0,0,6,0,9,10,8,12,11,0,5,2] [] Required := by
  refine priced 9997 [(189,p 0x1d398b1cc50e624992628f34618830c2),(377,p 0x1d398b1cc50e624992628f34518828c2),(377,p 0xe9cc58c628992628d2c518828c2),(566,p 0xc63018c6)] ?_
  decide +kernel

theorem step19731 : Forces 15 137 13 [1,3,0,0,6,0,9,10,8,0,11,12,5,2] [] Required := by
  refine collision 6 8 11 14 19 ?_
  decide +kernel

theorem step10426 : Forces 15 137 12 [1,3,0,0,6,0,9,10,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step19726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19727⟩, step19728⟩, True.intro⟩, step19729⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19730⟩, True.intro⟩, step19731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10427 : Forces 15 137 12 [1,3,0,0,6,0,9,10,8,0,0,11,5,2] [] Required := by
  refine collision 7 9 11 14 18 ?_
  decide +kernel

theorem step4718 : Forces 15 137 11 [1,3,0,0,6,0,9,10,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step10421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10422⟩, step10423⟩, True.intro⟩, step10424⟩, True.intro⟩, True.intro⟩, True.intro⟩, step10425⟩, step10426⟩, step10427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10428 : Forces 15 137 12 [1,3,0,0,6,0,9,0,8,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d74e5a862d25ca41c990628f34518828c2),(2,p 0x1d74b5a85ad254941c88e628d24418820c2),(2,p 0x3a5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step19732 : Forces 15 137 13 [1,3,11,0,6,0,9,0,8,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xeba72d431692e520e4c831478c41852082902),(2,p 0xeba5ad42d692a4a0e44731468841842082102),(2,p 0x1d2d6b26420e3c63142108)] ?_
  decide +kernel

theorem step19733 : Forces 15 137 13 [1,3,11,12,6,0,9,0,8,10,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step19734 : Forces 15 137 13 [1,3,11,0,6,12,9,0,8,10,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step29899 : Forces 15 137 14 [1,3,11,0,6,0,9,12,8,10,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad04c831478c41852082902),(2,p 0x1d74b5a85ad244731468841842082102),(2,p 0x3a5ad63c63142108)] ?_
  decide +kernel

theorem step29900 : Forces 15 137 14 [1,3,11,13,6,0,9,12,8,10,0,0,5,2] [] Required := by
  refine collision 2 5 7 10 30 ?_
  decide +kernel

theorem step29901 : Forces 15 137 14 [1,3,11,0,6,13,9,12,8,10,0,0,5,2] [] Required := by
  refine priced 9996 [(650,p 0xeba72d4396916b40b59c78e41862083102),(163,p 0x7572d6a122106),(569,p 0x74b5ac2108)] ?_
  decide +kernel

theorem step29902 : Forces 15 137 14 [1,3,11,0,6,0,9,12,8,10,13,0,5,2] [] Required := by
  refine priced 10000 [(222,p 0xe9cc58e628731254931478e41862083102),(667,p 0xe9cc58e62863124c831478a41852082902),(222,p 0x73183c63142108)] ?_
  decide +kernel

theorem step29903 : Forces 15 137 14 [1,3,11,0,6,0,9,12,8,10,0,13,5,2] [] Required := by
  refine collision 7 9 11 14 20 ?_
  decide +kernel

theorem step19735 : Forces 15 137 13 [1,3,11,0,6,0,9,12,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step29899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step29900⟩, True.intro⟩, step29901⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29902⟩, step29903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19736 : Forces 15 137 13 [1,3,11,0,6,0,9,0,8,10,12,0,5,2] [] Required := by
  refine priced 9999 [(253,p 0x74e62c731439892e5a0e54931478c41862083102),(253,p 0x74e62c731439892e520e4c931478c41862083102),(380,p 0x74e62c731431892e520e4c831468a41852082902),(127,p 0x18c608420318c)] ?_
  decide +kernel

theorem step19737 : Forces 15 137 13 [1,3,11,0,6,0,9,0,8,10,0,12,5,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b1084063182108)] ?_
  decide +kernel

theorem step10429 : Forces 15 137 12 [1,3,11,0,6,0,9,0,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step19732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19733⟩, True.intro⟩, step19734⟩, True.intro⟩, step19735⟩, True.intro⟩, True.intro⟩, step19736⟩, step19737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10430 : Forces 15 137 12 [1,3,0,11,6,0,9,0,8,10,0,0,5,2] [] Required := by
  refine priced 4999 [(345,p 0xeba72d431692e520e4c8314398834518828c2),(172,p 0xeba62d42d692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step10431 : Forces 15 137 12 [1,3,0,0,6,11,9,0,8,10,0,0,5,2] [] Required := by
  refine priced 102 [(1,p 0xeba72d439692e5a0e29061282913c718838c2),(5,p 0xeba72d439692e5a0e290612828f34618830c2),(1,p 0xeba72d439692e520e290612828f34618830c2),(2,p 0x74b5ac990838b1c318818c2),(1,p 0x74b5ac99083891c318818c2),(2,p 0x1d2d6b1084091c318818c2)] ?_
  decide +kernel

theorem step19738 : Forces 15 137 13 [1,3,0,0,6,0,9,11,8,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d396a18b48b5a0990628f34518828c2),(2,p 0x3ae96b50b5a488e628d24418820c2),(2,p 0x74b5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step29904 : Forces 15 137 14 [1,3,12,0,6,0,9,11,8,10,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x3ae9cb50c5a45ad04c831478c41852082902),(2,p 0x1d74b5a85ad244731468841842082102),(2,p 0x3a5ad63c63142108)] ?_
  decide +kernel

theorem step29905 : Forces 15 137 14 [1,3,12,13,6,0,9,11,8,10,0,0,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step29906 : Forces 15 137 14 [1,3,12,0,6,13,9,11,8,10,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step29907 : Forces 15 137 14 [1,3,12,0,6,0,9,11,8,10,13,0,5,2] [] Required := by
  refine priced 10000 [(222,p 0xe9cc58e628731254931478e41862083102),(667,p 0xe9cc58e62863124c831478a41852082902),(222,p 0x73183c63142108)] ?_
  decide +kernel

theorem step29908 : Forces 15 137 14 [1,3,12,0,6,0,9,11,8,10,0,13,5,2] [] Required := by
  refine collision 6 8 11 14 20 ?_
  decide +kernel

theorem step19739 : Forces 15 137 13 [1,3,12,0,6,0,9,11,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step29904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step29905⟩, True.intro⟩, step29906⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29907⟩, step29908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19740 : Forces 15 137 13 [1,3,0,12,6,0,9,11,8,10,0,0,5,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step19741 : Forces 15 137 13 [1,3,0,0,6,12,9,11,8,10,0,0,5,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step19742 : Forces 15 137 13 [1,3,0,0,6,0,9,11,8,10,12,0,5,2] [] Required := by
  refine priced 10004 [(870,p 0x1d398b1cc50c624990628f34518828c2),(434,p 0xe63078c62891c318818c2)] ?_
  decide +kernel

theorem step19743 : Forces 15 137 13 [1,3,0,0,6,0,9,11,8,10,0,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step10432 : Forces 15 137 12 [1,3,0,0,6,0,9,11,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step19738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19739⟩, step19740⟩, True.intro⟩, step19741⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19742⟩, step19743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10433 : Forces 15 137 12 [1,3,0,0,6,0,9,0,8,10,11,0,5,2] [] Required := by
  refine priced 9998 [(417,p 0xe9cc58e62873125cb41ca92628f34618830c2),(416,p 0xe9cc58e62873125ca41c990628f34518828c2)] ?_
  decide +kernel

theorem step10434 : Forces 15 137 12 [1,3,0,0,6,0,9,0,8,10,0,11,5,2] [] Required := by
  refine collision 8 10 11 14 18 ?_
  decide +kernel

theorem step4719 : Forces 15 137 11 [1,3,0,0,6,0,9,0,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step10428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10429⟩, step10430⟩, True.intro⟩, step10431⟩, True.intro⟩, step10432⟩, True.intro⟩, True.intro⟩, step10433⟩, step10434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10435 : Forces 15 137 12 [1,3,0,0,6,0,9,0,8,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c990628f34518828c2),(2,p 0x1d398b2e5a9254941c88e628d24418820c2),(2,p 0x398c2a52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step19744 : Forces 15 137 13 [1,3,11,0,6,0,9,0,8,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e4c831478c41852082902),(2,p 0xe9cc5972d492a4a0e44731468841842082102),(2,p 0x1cc615294926420e3c63142108)] ?_
  decide +kernel

theorem step19745 : Forces 15 137 13 [1,3,11,12,6,0,9,0,8,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1d398b3a62925ca41c99062873103186),(2,p 0xe9cc5972d492a4a0e4473143188),(2,p 0xe630a94a49321071e318a)] ?_
  decide +kernel

theorem step29909 : Forces 15 137 14 [1,3,11,0,6,12,9,0,8,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step29910 : Forces 15 137 14 [1,3,11,13,6,12,9,0,8,0,10,0,5,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step29911 : Forces 15 137 14 [1,3,11,0,6,12,9,13,8,0,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step29912 : Forces 15 137 14 [1,3,11,0,6,12,9,0,8,13,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step29913 : Forces 15 137 14 [1,3,11,0,6,12,9,0,8,0,10,13,5,2] [] Required := by
  refine collision 4 6 11 13 18 ?_
  decide +kernel

theorem step19746 : Forces 15 137 13 [1,3,11,0,6,12,9,0,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step29909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step29910⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29911⟩, True.intro⟩, step29912⟩, True.intro⟩, step29913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29914 : Forces 15 137 14 [1,3,11,0,6,0,9,12,8,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step29915 : Forces 15 137 14 [1,3,11,13,6,0,9,12,8,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c99062873103186),(2,p 0x3a73165cb52452904473143188),(2,p 0x1cc61529491e318a)] ?_
  decide +kernel

theorem step40650 : Forces 15 137 17 [1,3,11,0,6,13,9,12,8,0,10,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step40651 : Forces 15 137 17 [1,3,11,16,6,13,9,12,8,0,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step40652 : Forces 15 137 17 [1,3,11,0,6,13,9,12,8,16,10,0,5,2] [] Required := by
  refine collision 5 8 8 11 34 ?_
  decide +kernel

theorem step40653 : Forces 15 137 17 [1,3,11,0,6,13,9,12,8,0,10,16,5,2] [] Required := by
  refine collision 6 8 11 13 21 ?_
  decide +kernel

theorem step38812 : Forces 15 137 16 [1,3,11,0,6,13,9,12,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step40650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40651⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40652⟩, True.intro⟩, step40653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35989 : Forces 15 137 15 [1,3,11,0,6,13,9,12,8,0,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step38812
  decide +kernel

theorem step29916 : Forces 15 137 14 [1,3,11,0,6,13,9,12,8,0,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step35989
  decide +kernel

theorem step29917 : Forces 15 137 14 [1,3,11,0,6,0,9,12,8,13,10,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step29918 : Forces 15 137 14 [1,3,11,0,6,0,9,12,8,0,10,13,5,2] [] Required := by
  refine collision 7 9 11 14 20 ?_
  decide +kernel

theorem step19747 : Forces 15 137 13 [1,3,11,0,6,0,9,12,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step29914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step29915⟩, True.intro⟩, step29916⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29917⟩, True.intro⟩, step29918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19748 : Forces 15 137 13 [1,3,11,0,6,0,9,0,8,12,10,0,5,2] [] Required := by
  refine priced 9999 [(253,p 0x74e62c731439892e5a0e54931478c41862083102),(253,p 0x74e62c731439892e520e4c931478c41862083102),(380,p 0x74e62c731431892e520e4c831468a41852082902),(127,p 0x18c608420318c)] ?_
  decide +kernel

theorem step19749 : Forces 15 137 13 [1,3,11,0,6,0,9,0,8,0,10,12,5,2] [] Required := by
  refine priced 10003 [(455,p 0x1d31492e520e4c831478c41852082902),(454,p 0x172d49264a0e3c731458841842082102),(455,p 0x5cb524992838f1cc5162106),(454,p 0x5ca524992838f1cc5162106)] ?_
  decide +kernel

theorem step10436 : Forces 15 137 12 [1,3,11,0,6,0,9,0,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step19744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step19745⟩, True.intro⟩, step19746⟩, True.intro⟩, step19747⟩, True.intro⟩, step19748⟩, True.intro⟩, step19749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10437 : Forces 15 137 12 [1,3,0,11,6,0,9,0,8,0,10,0,5,2] [] Required := by
  refine priced 10003 [(769,p 0xe9cc59d31492e520e4c8314398834518828c2),(257,p 0xe9cc5992d492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step19750 : Forces 15 137 13 [1,3,0,0,6,11,9,0,8,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d31492e520e250610828f34518828c2),(2,p 0x74e62cb96a495250710830d24418820c2),(2,p 0x731854a52499083891c318818c2)] ?_
  decide +kernel

theorem step29919 : Forces 15 137 14 [1,3,12,0,6,11,9,0,8,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a497290712830841478c41852082902),(2,p 0x3a73165cb524a92838841868841842082102),(2,p 0x398c2a52924c841c2108)] ?_
  decide +kernel

theorem step29920 : Forces 15 137 14 [1,3,12,13,6,11,9,0,8,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x3a731674c524b948389418420a),(2,p 0x1d398b2e5a9254941c420c),(2,p 0x1cc615294926420e)] ?_
  decide +kernel

theorem step35990 : Forces 15 137 15 [1,3,12,0,6,11,9,13,8,0,10,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step35991 : Forces 15 137 15 [1,3,12,14,6,11,9,13,8,0,10,0,5,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step35992 : Forces 15 137 15 [1,3,12,0,6,11,9,13,8,14,10,0,5,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step35993 : Forces 15 137 15 [1,3,12,0,6,11,9,13,8,0,10,14,5,2] [] Required := by
  refine collision 7 9 11 14 21 ?_
  decide +kernel

theorem step29921 : Forces 15 137 14 [1,3,12,0,6,11,9,13,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step35990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35991⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35992⟩, True.intro⟩, step35993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29922 : Forces 15 137 14 [1,3,12,0,6,11,9,0,8,13,10,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a7316398a1cc4972d0714830941478c41862083102),(1,p 0x6318)] ?_
  decide +kernel

theorem step29923 : Forces 15 137 14 [1,3,12,0,6,11,9,0,8,0,10,13,5,2] [] Required := by
  refine collision 5 7 11 14 20 ?_
  decide +kernel

theorem step19751 : Forces 15 137 13 [1,3,12,0,6,11,9,0,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step29919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step29920⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29921⟩, True.intro⟩, step29922⟩, True.intro⟩, step29923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19752 : Forces 15 137 13 [1,3,0,12,6,11,9,0,8,0,10,0,5,2] [] Required := by
  refine priced 10000 [(91,p 0x3a731674e524b9483894184a0a34618830c2),(454,p 0x3a731674c524b9483894184a0a34518828c2),(182,p 0x3a731674c524a948389418420a2c518828c2),(182,p 0x3a731664b524a928388418420a2c518828c2),(182,p 0xe98c597294926420e1c318818c2),(182,p 0x1cc615294926420e1c318818c2)] ?_
  decide +kernel

theorem step19753 : Forces 15 137 13 [1,3,0,0,6,11,9,12,8,0,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step19754 : Forces 15 137 13 [1,3,0,0,6,11,9,0,8,12,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step19755 : Forces 15 137 13 [1,3,0,0,6,11,9,0,8,0,10,12,5,2] [] Required := by
  refine collision 4 6 11 13 17 ?_
  decide +kernel

theorem step10438 : Forces 15 137 12 [1,3,0,0,6,11,9,0,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step19750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19751⟩, step19752⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19753⟩, True.intro⟩, step19754⟩, True.intro⟩, step19755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19756 : Forces 15 137 13 [1,3,0,0,6,0,9,11,8,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c990628f34518828c2),(2,p 0x74e62cb96a48a52088e628d24418820c2),(2,p 0x731854a52478c62891c318818c2)] ?_
  decide +kernel

theorem step29924 : Forces 15 137 14 [1,3,12,0,6,0,9,11,8,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x74e62ce98a48b520528e4c831478c41852082902),(2,p 0x3a73165cb524529044731468841842082102),(2,p 0x398c2a52923c63142108)] ?_
  decide +kernel

theorem step29925 : Forces 15 137 14 [1,3,12,13,6,0,9,11,8,0,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step29926 : Forces 15 137 14 [1,3,12,0,6,13,9,11,8,0,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step29927 : Forces 15 137 14 [1,3,12,0,6,0,9,11,8,13,10,0,5,2] [] Required := by
  refine priced 10000 [(222,p 0xe9cc58e628731254931478e41862083102),(667,p 0xe9cc58e62863124c831478a41852082902),(222,p 0x73183c63142108)] ?_
  decide +kernel

theorem step29928 : Forces 15 137 14 [1,3,12,0,6,0,9,11,8,0,10,13,5,2] [] Required := by
  refine collision 6 8 11 14 20 ?_
  decide +kernel

theorem step19757 : Forces 15 137 13 [1,3,12,0,6,0,9,11,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step29924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step29925⟩, True.intro⟩, step29926⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29927⟩, True.intro⟩, step29928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19758 : Forces 15 137 13 [1,3,0,12,6,0,9,11,8,0,10,0,5,2] [] Required := by
  refine priced 10002 [(217,p 0x74e62ce98a48b520528e4c9314398834518828c2),(435,p 0x74e62ce96a48b520528e4c931439882c518828c2),(218,p 0x74e62ce96a48b520528e4c831439882c518828c2),(217,p 0x3a73165cb524529044731431882c518828c2)] ?_
  decide +kernel

theorem step29929 : Forces 15 137 14 [1,3,0,0,6,12,9,11,8,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1d398b3a62922d4814a38f34518828c2),(2,p 0xe9cc5972d4914a40d24418820c2),(2,p 0xe630a94a4891c318818c2)] ?_
  decide +kernel

theorem step35994 : Forces 15 137 15 [1,3,13,0,6,12,9,11,8,0,10,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0xe9cc59d314916a40a51c78c41852082902),(2,p 0x74e62cb96a48a52068841842082102),(2,p 0x731854a5242108)] ?_
  decide +kernel

theorem step35995 : Forces 15 137 15 [1,3,13,14,6,12,9,11,8,0,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step35996 : Forces 15 137 15 [1,3,13,0,6,12,9,11,8,14,10,0,5,2] [] Required := by
  refine collision 5 8 8 11 32 ?_
  decide +kernel

theorem step35997 : Forces 15 137 15 [1,3,13,0,6,12,9,11,8,0,10,14,5,2] [] Required := by
  refine collision 5 7 11 14 21 ?_
  decide +kernel

theorem step29930 : Forces 15 137 14 [1,3,13,0,6,12,9,11,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step35994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step35995⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step35996⟩, True.intro⟩, step35997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29931 : Forces 15 137 14 [1,3,0,13,6,12,9,11,8,0,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step29932 : Forces 15 137 14 [1,3,0,0,6,12,9,11,8,13,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step29933 : Forces 15 137 14 [1,3,0,0,6,12,9,11,8,0,10,13,5,2] [] Required := by
  refine collision 6 8 11 14 20 ?_
  decide +kernel

theorem step19759 : Forces 15 137 13 [1,3,0,0,6,12,9,11,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step29929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step29930⟩, step29931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step29932⟩, True.intro⟩, step29933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19760 : Forces 15 137 13 [1,3,0,0,6,0,9,11,8,12,10,0,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step19761 : Forces 15 137 13 [1,3,0,0,6,0,9,11,8,0,10,12,5,2] [] Required := by
  refine collision 7 9 11 14 19 ?_
  decide +kernel

theorem step10439 : Forces 15 137 12 [1,3,0,0,6,0,9,11,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step19756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19757⟩, step19758⟩, True.intro⟩, step19759⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19760⟩, True.intro⟩, step19761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10440 : Forces 15 137 12 [1,3,0,0,6,0,9,0,8,11,10,0,5,2] [] Required := by
  refine priced 9998 [(417,p 0xe9cc58e62873125cb41ca92628f34618830c2),(416,p 0xe9cc58e62873125ca41c990628f34518828c2)] ?_
  decide +kernel

theorem step10441 : Forces 15 137 12 [1,3,0,0,6,0,9,0,8,0,10,11,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a629254a41c990628f2c518828c2),(1,p 0x2e52924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step4720 : Forces 15 137 11 [1,3,0,0,6,0,9,0,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step10435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10436⟩, step10437⟩, True.intro⟩, step10438⟩, True.intro⟩, step10439⟩, True.intro⟩, step10440⟩, True.intro⟩, step10441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10442 : Forces 15 137 12 [1,3,0,0,6,0,9,0,8,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c990628f34518828c2),(2,p 0xeae5a9254941c88e628d24418820c2),(2,p 0xbaa52924c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step10443 : Forces 15 137 12 [1,3,11,0,6,0,9,0,8,0,0,10,5,2] [] Required := by
  refine collision 0 3 11 13 15 ?_
  decide +kernel

theorem step10444 : Forces 15 137 12 [1,3,0,11,6,0,9,0,8,0,0,10,5,2] [] Required := by
  refine collision 3 5 11 14 17 ?_
  decide +kernel

theorem step10445 : Forces 15 137 12 [1,3,0,0,6,11,9,0,8,0,0,10,5,2] [] Required := by
  refine collision 4 6 11 14 17 ?_
  decide +kernel

theorem step19762 : Forces 15 137 13 [1,3,0,0,6,0,9,11,8,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x75d314916a40a51c990628f34518828c2),(2,p 0x3ab96a48a52088e628d24418820c2),(2,p 0x1754a52478c62891c318818c2)] ?_
  decide +kernel

theorem step19763 : Forces 15 137 13 [1,3,12,0,6,0,9,11,8,0,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step19764 : Forces 15 137 13 [1,3,0,12,6,0,9,11,8,0,0,10,5,2] [] Required := by
  refine priced 9 [(1,p 0x3ae96a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step19765 : Forces 15 137 13 [1,3,0,0,6,12,9,11,8,0,0,10,5,2] [] Required := by
  refine priced 9999 [(625,p 0xeba62922d4814a38f2c518828c2),(208,p 0xeb25a92294814a38f2c518828c2),(834,p 0x32a94a48b1c318818c2)] ?_
  decide +kernel

theorem step19766 : Forces 15 137 13 [1,3,0,0,6,0,9,11,8,12,0,10,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step19767 : Forces 15 137 13 [1,3,0,0,6,0,9,11,8,0,12,10,5,2] [] Required := by
  refine priced 9997 [(615,p 0x1d314916a40a51c990628f2c518828c2),(154,p 0xc96a48a520990628f2c518828c2),(769,p 0x5ca52478e628b24318818c2)] ?_
  decide +kernel

theorem step10446 : Forces 15 137 12 [1,3,0,0,6,0,9,11,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step19762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19763⟩, step19764⟩, True.intro⟩, step19765⟩, True.intro⟩, True.intro⟩, True.intro⟩, step19766⟩, step19767⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19768 : Forces 15 137 13 [1,3,0,0,6,0,9,0,8,11,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x74e5a862d25ca41c990628f34518828c2),(2,p 0x74b5a85ad254941c88e628d24418820c2),(2,p 0x5ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step19769 : Forces 15 137 13 [1,3,12,0,6,0,9,0,8,11,0,10,5,2] [] Required := by
  refine collision 1 3 11 13 15 ?_
  decide +kernel

theorem step19770 : Forces 15 137 13 [1,3,0,12,6,0,9,0,8,11,0,10,5,2] [] Required := by
  refine priced 10000 [(556,p 0x3a72d431692a520e4c831439882c518828c2),(555,p 0x3a6ad42d692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step19771 : Forces 15 137 13 [1,3,0,0,6,12,9,0,8,11,0,10,5,2] [] Required := by
  refine priced 10003 [(741,p 0x3a72d439692e520e290612828f34618830c2),(370,p 0xb5ac99083891c318818c2)] ?_
  decide +kernel

theorem step19772 : Forces 15 137 13 [1,3,0,0,6,0,9,12,8,11,0,10,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1d396a18b48b5a0990628f2c518828c2),(834,p 0xb5ac78c628b1c318818c2)] ?_
  decide +kernel

theorem step19773 : Forces 15 137 13 [1,3,0,0,6,0,9,0,8,11,12,10,5,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step10447 : Forces 15 137 12 [1,3,0,0,6,0,9,0,8,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step19768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19769⟩, step19770⟩, True.intro⟩, step19771⟩, True.intro⟩, step19772⟩, True.intro⟩, True.intro⟩, step19773⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10448 : Forces 15 137 12 [1,3,0,0,6,0,9,0,8,0,11,10,5,2] [] Required := by
  refine priced 13 [(1,p 0x3a629254a41c990628f2c518828c2),(1,p 0x2e52924c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step4721 : Forces 15 137 11 [1,3,0,0,6,0,9,0,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step10442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10443⟩, step10444⟩, True.intro⟩, step10445⟩, True.intro⟩, step10446⟩, True.intro⟩, step10447⟩, step10448⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2269 : Forces 15 137 10 [1,3,0,0,6,0,9,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step4714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4715⟩, step4716⟩, True.intro⟩, step4717⟩, True.intro⟩, step4718⟩, True.intro⟩, step4719⟩, step4720⟩, step4721⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
