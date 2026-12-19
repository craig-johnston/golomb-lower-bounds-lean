import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33843 : Forces 14 118 11 [1,4,0,0,3,0,7,0,9,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step64695 : Forces 14 118 12 [1,4,10,0,3,0,7,0,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step64696 : Forces 14 118 12 [1,4,10,11,3,0,7,0,9,0,0,6,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step64697 : Forces 14 118 12 [1,4,10,0,3,11,7,0,9,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step111631 : Forces 14 118 13 [1,4,10,0,3,0,7,11,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step111632 : Forces 14 118 13 [1,4,10,12,3,0,7,11,9,0,0,6,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step111633 : Forces 14 118 13 [1,4,10,0,3,12,7,11,9,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step149824 : Forces 14 118 14 [1,4,10,0,3,0,7,11,9,12,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step149825 : Forces 14 118 14 [1,4,10,13,3,0,7,11,9,12,0,6,2] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step149826 : Forces 14 118 14 [1,4,10,0,3,13,7,11,9,12,0,6,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step149827 : Forces 14 118 14 [1,4,10,0,3,0,7,11,9,12,13,6,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step111634 : Forces 14 118 13 [1,4,10,0,3,0,7,11,9,12,0,6,2] [] Required := by
  refine splitGap ?_ step149824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149825⟩, True.intro⟩, step149826⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111635 : Forces 14 118 13 [1,4,10,0,3,0,7,11,9,0,12,6,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step64698 : Forces 14 118 12 [1,4,10,0,3,0,7,11,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step111631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111632⟩, True.intro⟩, step111633⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111634⟩, step111635⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111636 : Forces 14 118 13 [1,4,10,0,3,0,7,0,9,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step111637 : Forces 14 118 13 [1,4,10,12,3,0,7,0,9,11,0,6,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step111638 : Forces 14 118 13 [1,4,10,0,3,12,7,0,9,11,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step149828 : Forces 14 118 14 [1,4,10,0,3,0,7,12,9,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step149829 : Forces 14 118 14 [1,4,10,13,3,0,7,12,9,11,0,6,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step149830 : Forces 14 118 14 [1,4,10,0,3,13,7,12,9,11,0,6,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step149831 : Forces 14 118 14 [1,4,10,0,3,0,7,12,9,11,13,6,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step111639 : Forces 14 118 13 [1,4,10,0,3,0,7,12,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step149828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149829⟩, True.intro⟩, step149830⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111640 : Forces 14 118 13 [1,4,10,0,3,0,7,0,9,11,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step64699 : Forces 14 118 12 [1,4,10,0,3,0,7,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step111636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111637⟩, True.intro⟩, step111638⟩, True.intro⟩, step111639⟩, True.intro⟩, True.intro⟩, step111640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111641 : Forces 14 118 13 [1,4,10,0,3,0,7,0,9,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step111642 : Forces 14 118 13 [1,4,10,12,3,0,7,0,9,0,11,6,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step111643 : Forces 14 118 13 [1,4,10,0,3,12,7,0,9,0,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step111644 : Forces 14 118 13 [1,4,10,0,3,0,7,12,9,0,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step111645 : Forces 14 118 13 [1,4,10,0,3,0,7,0,9,12,11,6,2] [] Required := by
  refine priced 9998 [(833,p 0x2a520e44831468a41852082902),(417,p 0x26420e3c73142908),(417,p 0x26420e3c63142908),(416,p 0x22420e3c63142908)] ?_
  decide +kernel

theorem step64700 : Forces 14 118 12 [1,4,10,0,3,0,7,0,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step111641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111642⟩, True.intro⟩, step111643⟩, True.intro⟩, step111644⟩, True.intro⟩, step111645⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33844 : Forces 14 118 11 [1,4,10,0,3,0,7,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step64695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step64696⟩, True.intro⟩, step64697⟩, True.intro⟩, step64698⟩, True.intro⟩, step64699⟩, step64700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33845 : Forces 14 118 11 [1,4,0,10,3,0,7,0,9,0,0,6,2] [] Required := by
  refine priced 9998 [(690,p 0x6db35492e520e4c8314398834518828c2),(344,p 0x6db2d492a4a0e4c831439882c518828c2),(345,p 0xb5ac4210)] ?_
  decide +kernel

theorem step33846 : Forces 14 118 11 [1,4,0,0,3,10,7,0,9,0,0,6,2] [] Required := by
  refine priced 5002 [(435,p 0x6db35492a520e250612828f34518828c2),(217,p 0x1b5ca52499083891c318818c2)] ?_
  decide +kernel

theorem step64701 : Forces 14 118 12 [1,4,0,0,3,0,7,10,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step111646 : Forces 14 118 13 [1,4,11,0,3,0,7,10,9,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step111647 : Forces 14 118 13 [1,4,11,12,3,0,7,10,9,0,0,6,2] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step111648 : Forces 14 118 13 [1,4,11,0,3,12,7,10,9,0,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step111649 : Forces 14 118 13 [1,4,11,0,3,0,7,10,9,12,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c931478a41852082902)] ?_
  decide +kernel

theorem step149832 : Forces 14 118 14 [1,4,11,0,3,0,7,10,9,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c831478c41852082902),(2,p 0x6ca524529044731468841842082102),(2,p 0x52943c63142108)] ?_
  decide +kernel

theorem step149833 : Forces 14 118 14 [1,4,11,13,3,0,7,10,9,0,12,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step149834 : Forces 14 118 14 [1,4,11,0,3,13,7,10,9,0,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step149835 : Forces 14 118 14 [1,4,11,0,3,0,7,10,9,13,12,6,2] [] Required := by
  refine priced 10003 [(1053,p 0x4c831468a41852082902),(526,p 0x3c63142108)] ?_
  decide +kernel

theorem step111650 : Forces 14 118 13 [1,4,11,0,3,0,7,10,9,0,12,6,2] [] Required := by
  refine splitGap ?_ step149832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149833⟩, True.intro⟩, step149834⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149835⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64702 : Forces 14 118 12 [1,4,11,0,3,0,7,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step111646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111647⟩, True.intro⟩, step111648⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111649⟩, step111650⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64703 : Forces 14 118 12 [1,4,0,11,3,0,7,10,9,0,0,6,2] [] Required := by
  refine priced 4999 [(115,p 0x36d9aa48b520528e4c8314418834518828c2),(230,p 0x36d9aa48b520528e4c8314398834518828c2),(115,p 0x1b6cb52452904c831439882c518828c2),(57,p 0x1b6cb524529044731439882c518828c2)] ?_
  decide +kernel

theorem step64704 : Forces 14 118 12 [1,4,0,0,3,11,7,10,9,0,0,6,2] [] Required := by
  refine priced 9998 [(86,p 0x36d9aa48d5205a8e294614a2913c618830c2),(345,p 0xdb66a922d4814a3913c618830c2),(86,p 0xdb66a922d4814a39134618830c2),(86,p 0x36c94a48d1c318818c2),(1035,p 0x36b94a48b1c318818c2)] ?_
  decide +kernel

theorem step64705 : Forces 14 118 12 [1,4,0,0,3,0,7,10,9,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0992628f2c518828c2)] ?_
  decide +kernel

theorem step64706 : Forces 14 118 12 [1,4,0,0,3,0,7,10,9,0,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step33847 : Forces 14 118 11 [1,4,0,0,3,0,7,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step64701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64702⟩, step64703⟩, True.intro⟩, step64704⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64705⟩, step64706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64707 : Forces 14 118 12 [1,4,0,0,3,0,7,0,9,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step111651 : Forces 14 118 13 [1,4,11,0,3,0,7,0,9,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step111652 : Forces 14 118 13 [1,4,11,12,3,0,7,0,9,10,0,6,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step111653 : Forces 14 118 13 [1,4,11,0,3,12,7,0,9,10,0,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step111654 : Forces 14 118 13 [1,4,11,0,3,0,7,12,9,10,0,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step111655 : Forces 14 118 13 [1,4,11,0,3,0,7,0,9,10,12,6,2] [] Required := by
  refine priced 9998 [(833,p 0x2a520e44831468a41852082902),(417,p 0x26420e3c73142908),(417,p 0x26420e3c63142908),(416,p 0x22420e3c63142908)] ?_
  decide +kernel

theorem step64708 : Forces 14 118 12 [1,4,11,0,3,0,7,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step111651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111652⟩, True.intro⟩, step111653⟩, True.intro⟩, step111654⟩, True.intro⟩, True.intro⟩, step111655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64709 : Forces 14 118 12 [1,4,0,11,3,0,7,0,9,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step64710 : Forces 14 118 12 [1,4,0,0,3,11,7,0,9,10,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x366ad435692a520e250612828f34518828c2),(1,p 0x6cb5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step64711 : Forces 14 118 12 [1,4,0,0,3,0,7,11,9,10,0,6,2] [] Required := by
  refine priced 10003 [(526,p 0x1b356a1ab48b5a0a92628f2c518828c2),(527,p 0xd9ab50d5a4990628d2c518828c2)] ?_
  decide +kernel

theorem step64712 : Forces 14 118 12 [1,4,0,0,3,0,7,0,9,10,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step33848 : Forces 14 118 11 [1,4,0,0,3,0,7,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step64707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64708⟩, step64709⟩, True.intro⟩, step64710⟩, True.intro⟩, step64711⟩, True.intro⟩, True.intro⟩, step64712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64713 : Forces 14 118 12 [1,4,0,0,3,0,7,0,9,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step64714 : Forces 14 118 12 [1,4,11,0,3,0,7,0,9,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step64715 : Forces 14 118 12 [1,4,0,11,3,0,7,0,9,0,10,6,2] [] Required := by
  refine priced 10002 [(114,p 0x1b35492e520e4c9314418834518828c2),(568,p 0x1b35492e520e4c8314398834518828c2),(113,p 0x1b35492a520e4c8314398834518828c2),(228,p 0x1b2d49264a0e44831439882c518828c2)] ?_
  decide +kernel

theorem step64716 : Forces 14 118 12 [1,4,0,0,3,11,7,0,9,0,10,6,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step64717 : Forces 14 118 12 [1,4,0,0,3,0,7,11,9,0,10,6,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step64718 : Forces 14 118 12 [1,4,0,0,3,0,7,0,9,11,10,6,2] [] Required := by
  refine priced 10000 [(571,p 0x5ca41c990628f34518828c2),(286,p 0x5ca41c890628d2c518828c2),(572,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step33849 : Forces 14 118 11 [1,4,0,0,3,0,7,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step64713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64714⟩, step64715⟩, True.intro⟩, step64716⟩, True.intro⟩, step64717⟩, True.intro⟩, step64718⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18025 : Forces 14 118 10 [1,4,0,0,3,0,7,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step33843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33844⟩, step33845⟩, True.intro⟩, step33846⟩, True.intro⟩, step33847⟩, True.intro⟩, step33848⟩, step33849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33850 : Forces 14 118 11 [1,4,0,0,3,0,7,0,0,9,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step64719 : Forces 14 118 12 [1,4,10,0,3,0,7,0,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step64720 : Forces 14 118 12 [1,4,10,11,3,0,7,0,0,9,0,6,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step64721 : Forces 14 118 12 [1,4,10,0,3,11,7,0,0,9,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step111656 : Forces 14 118 13 [1,4,10,0,3,0,7,11,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step111657 : Forces 14 118 13 [1,4,10,12,3,0,7,11,0,9,0,6,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step111658 : Forces 14 118 13 [1,4,10,0,3,12,7,11,0,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step149836 : Forces 14 118 14 [1,4,10,0,3,0,7,11,12,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step149837 : Forces 14 118 14 [1,4,10,13,3,0,7,11,12,9,0,6,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step149838 : Forces 14 118 14 [1,4,10,0,3,13,7,11,12,9,0,6,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step149839 : Forces 14 118 14 [1,4,10,0,3,0,7,11,12,9,13,6,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step111659 : Forces 14 118 13 [1,4,10,0,3,0,7,11,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step149836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149837⟩, True.intro⟩, step149838⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111660 : Forces 14 118 13 [1,4,10,0,3,0,7,11,0,9,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step64722 : Forces 14 118 12 [1,4,10,0,3,0,7,11,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step111656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111657⟩, True.intro⟩, step111658⟩, True.intro⟩, True.intro⟩, step111659⟩, True.intro⟩, step111660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111661 : Forces 14 118 13 [1,4,10,0,3,0,7,0,11,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step111662 : Forces 14 118 13 [1,4,10,12,3,0,7,0,11,9,0,6,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step111663 : Forces 14 118 13 [1,4,10,0,3,12,7,0,11,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step149840 : Forces 14 118 14 [1,4,10,0,3,0,7,12,11,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step149841 : Forces 14 118 14 [1,4,10,13,3,0,7,12,11,9,0,6,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step149842 : Forces 14 118 14 [1,4,10,0,3,13,7,12,11,9,0,6,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step149843 : Forces 14 118 14 [1,4,10,0,3,0,7,12,11,9,13,6,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step111664 : Forces 14 118 13 [1,4,10,0,3,0,7,12,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step149840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149841⟩, True.intro⟩, step149842⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111665 : Forces 14 118 13 [1,4,10,0,3,0,7,0,11,9,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step64723 : Forces 14 118 12 [1,4,10,0,3,0,7,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step111661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111662⟩, True.intro⟩, step111663⟩, True.intro⟩, step111664⟩, True.intro⟩, True.intro⟩, step111665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64724 : Forces 14 118 12 [1,4,10,0,3,0,7,0,0,9,11,6,2] [] Required := by
  refine priced 9998 [(351,p 0xdae520e44831478a41852082902),(175,p 0xdae520e44831468a41852082902),(351,p 0xbaa4a0e44831468a41852082902),(877,p 0xaa6420e3c73142908)] ?_
  decide +kernel

theorem step33851 : Forces 14 118 11 [1,4,10,0,3,0,7,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step64719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step64720⟩, True.intro⟩, step64721⟩, True.intro⟩, step64722⟩, step64723⟩, True.intro⟩, step64724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33852 : Forces 14 118 11 [1,4,0,10,3,0,7,0,0,9,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8daa520e44831439882c518828c2),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step33853 : Forces 14 118 11 [1,4,0,0,3,10,7,0,0,9,0,6,2] [] Required := by
  refine priced 10000 [(476,p 0x6cd5a8db65a0e29061482913c718838c2),(953,p 0x1b2d6a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step64725 : Forces 14 118 12 [1,4,0,0,3,0,7,10,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step111666 : Forces 14 118 13 [1,4,11,0,3,0,7,10,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step111667 : Forces 14 118 13 [1,4,11,12,3,0,7,10,0,9,0,6,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step111668 : Forces 14 118 13 [1,4,11,0,3,12,7,10,0,9,0,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step149844 : Forces 14 118 14 [1,4,11,0,3,0,7,10,12,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step149845 : Forces 14 118 14 [1,4,11,13,3,0,7,10,12,9,0,6,2] [] Required := by
  refine collision 1 5 7 10 31 ?_
  decide +kernel

theorem step149846 : Forces 14 118 14 [1,4,11,0,3,13,7,10,12,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step149847 : Forces 14 118 14 [1,4,11,0,3,0,7,10,12,9,13,6,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step111669 : Forces 14 118 13 [1,4,11,0,3,0,7,10,12,9,0,6,2] [] Required := by
  refine splitGap ?_ step149844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149845⟩, True.intro⟩, step149846⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149848 : Forces 14 118 14 [1,4,11,0,3,0,7,10,0,9,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c831478c41852082902),(2,p 0x54a4a04a4e44731468841842082102),(2,p 0x264a503c63142108)] ?_
  decide +kernel

theorem step149849 : Forces 14 118 14 [1,4,11,13,3,0,7,10,0,9,12,6,2] [] Required := by
  refine collision 0 4 9 13 29 ?_
  decide +kernel

theorem step149850 : Forces 14 118 14 [1,4,11,0,3,13,7,10,0,9,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step149851 : Forces 14 118 14 [1,4,11,0,3,0,7,10,13,9,12,6,2] [] Required := by
  refine priced 10003 [(1053,p 0x4c831468a41852082902),(526,p 0x3c63142108)] ?_
  decide +kernel

theorem step111670 : Forces 14 118 13 [1,4,11,0,3,0,7,10,0,9,12,6,2] [] Required := by
  refine splitGap ?_ step149848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149849⟩, True.intro⟩, step149850⟩, True.intro⟩, True.intro⟩, step149851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64726 : Forces 14 118 12 [1,4,11,0,3,0,7,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step111666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111667⟩, True.intro⟩, step111668⟩, True.intro⟩, True.intro⟩, step111669⟩, True.intro⟩, step111670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64727 : Forces 14 118 12 [1,4,0,11,3,0,7,10,0,9,0,6,2] [] Required := by
  refine priced 49 [(2,p 0x366ad46cb4a0524e4c8314418834518828c2),(2,p 0x366ad46cb4a0524e4c8314398834518828c2),(1,p 0x366ad454a4a04a4e44731439882c518828c2)] ?_
  decide +kernel

theorem step111671 : Forces 14 118 13 [1,4,0,0,3,11,7,10,0,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step111672 : Forces 14 118 13 [1,4,12,0,3,11,7,10,0,9,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step111673 : Forces 14 118 13 [1,4,0,12,3,11,7,10,0,9,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step111674 : Forces 14 118 13 [1,4,0,0,3,11,7,10,12,9,0,6,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step111675 : Forces 14 118 13 [1,4,0,0,3,11,7,10,0,9,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step64728 : Forces 14 118 12 [1,4,0,0,3,11,7,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step111671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111672⟩, step111673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111674⟩, True.intro⟩, step111675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64729 : Forces 14 118 12 [1,4,0,0,3,0,7,10,11,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0992628f2c518828c2)] ?_
  decide +kernel

theorem step64730 : Forces 14 118 12 [1,4,0,0,3,0,7,10,0,9,11,6,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step33854 : Forces 14 118 11 [1,4,0,0,3,0,7,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step64725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64726⟩, step64727⟩, True.intro⟩, step64728⟩, True.intro⟩, True.intro⟩, step64729⟩, True.intro⟩, step64730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64731 : Forces 14 118 12 [1,4,0,0,3,0,7,0,10,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step111676 : Forces 14 118 13 [1,4,11,0,3,0,7,0,10,9,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step111677 : Forces 14 118 13 [1,4,11,12,3,0,7,0,10,9,0,6,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step111678 : Forces 14 118 13 [1,4,11,0,3,12,7,0,10,9,0,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step111679 : Forces 14 118 13 [1,4,11,0,3,0,7,12,10,9,0,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step111680 : Forces 14 118 13 [1,4,11,0,3,0,7,0,10,9,12,6,2] [] Required := by
  refine priced 9998 [(833,p 0x2a520e44831468a41852082902),(417,p 0x26420e3c73142908),(417,p 0x26420e3c63142908),(416,p 0x22420e3c63142908)] ?_
  decide +kernel

theorem step64732 : Forces 14 118 12 [1,4,11,0,3,0,7,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step111676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111677⟩, True.intro⟩, step111678⟩, True.intro⟩, step111679⟩, True.intro⟩, True.intro⟩, step111680⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64733 : Forces 14 118 12 [1,4,0,11,3,0,7,0,10,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step64734 : Forces 14 118 12 [1,4,0,0,3,11,7,0,10,9,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x366ad435692a520e250612828f34518828c2),(1,p 0x6cb5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step64735 : Forces 14 118 12 [1,4,0,0,3,0,7,11,10,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0992628f2c518828c2)] ?_
  decide +kernel

theorem step64736 : Forces 14 118 12 [1,4,0,0,3,0,7,0,10,9,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step33855 : Forces 14 118 11 [1,4,0,0,3,0,7,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step64731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64732⟩, step64733⟩, True.intro⟩, step64734⟩, True.intro⟩, step64735⟩, True.intro⟩, True.intro⟩, step64736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33856 : Forces 14 118 11 [1,4,0,0,3,0,7,0,0,9,10,6,2] [] Required := by
  refine priced 10000 [(625,p 0x1b5ca41c890628f2c518828c2),(208,p 0x1754941c890628f2c518828c2),(834,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step18026 : Forces 14 118 10 [1,4,0,0,3,0,7,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step33850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33851⟩, step33852⟩, True.intro⟩, step33853⟩, True.intro⟩, step33854⟩, step33855⟩, True.intro⟩, step33856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33857 : Forces 14 118 11 [1,4,0,0,3,0,7,0,0,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c990628f34518828c2),(2,p 0x6d554941c88e628d24418820c2),(2,p 0x5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step33858 : Forces 14 118 11 [1,4,10,0,3,0,7,0,0,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step33859 : Forces 14 118 11 [1,4,0,10,3,0,7,0,0,0,9,6,2] [] Required := by
  refine priced 10000 [(741,p 0x36daa520e4c831441882c518828c2),(370,p 0x36baa4a0e44731439882c518828c2),(370,p 0x264210)] ?_
  decide +kernel

theorem step33860 : Forces 14 118 11 [1,4,0,0,3,10,7,0,0,0,9,6,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step33861 : Forces 14 118 11 [1,4,0,0,3,0,7,10,0,0,9,6,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step64737 : Forces 14 118 12 [1,4,0,0,3,0,7,0,10,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step64738 : Forces 14 118 12 [1,4,11,0,3,0,7,0,10,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step64739 : Forces 14 118 12 [1,4,0,11,3,0,7,0,10,0,9,6,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step64740 : Forces 14 118 12 [1,4,0,0,3,11,7,0,10,0,9,6,2] [] Required := by
  refine priced 10001 [(185,p 0x1b35492e520e250612828f34618830c2),(371,p 0x1b35492e520e250612828f34518828c2),(185,p 0x1b35492a4a0e250612828f34518828c2),(740,p 0x5ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step111681 : Forces 14 118 13 [1,4,0,0,3,0,7,11,10,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step111682 : Forces 14 118 13 [1,4,12,0,3,0,7,11,10,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step111683 : Forces 14 118 13 [1,4,0,12,3,0,7,11,10,0,9,6,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step111684 : Forces 14 118 13 [1,4,0,0,3,12,7,11,10,0,9,6,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step111685 : Forces 14 118 13 [1,4,0,0,3,0,7,11,10,12,9,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step64741 : Forces 14 118 12 [1,4,0,0,3,0,7,11,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step111681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111682⟩, step111683⟩, True.intro⟩, step111684⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111685⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64742 : Forces 14 118 12 [1,4,0,0,3,0,7,0,10,11,9,6,2] [] Required := by
  refine priced 10000 [(571,p 0x5ca41c990628f34518828c2),(286,p 0x5ca41c890628d2c518828c2),(572,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step33862 : Forces 14 118 11 [1,4,0,0,3,0,7,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step64737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64738⟩, step64739⟩, True.intro⟩, step64740⟩, True.intro⟩, step64741⟩, True.intro⟩, step64742⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33863 : Forces 14 118 11 [1,4,0,0,3,0,7,0,0,10,9,6,2] [] Required := by
  refine priced 10000 [(625,p 0x1b5ca41c890628f2c518828c2),(208,p 0x1754941c890628f2c518828c2),(834,p 0x154c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step18027 : Forces 14 118 10 [1,4,0,0,3,0,7,0,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step33857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33858⟩, step33859⟩, True.intro⟩, step33860⟩, True.intro⟩, step33861⟩, step33862⟩, step33863⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18028 : Forces 14 118 10 [1,4,0,0,3,0,0,7,0,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a990628f34518828c2),(2,p 0x1b6d529282688e628d24418820c2),(2,p 0x1b55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step33864 : Forces 14 118 11 [1,4,9,0,3,0,0,7,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c831478c41852082902),(2,p 0xdb6a94941344731468841842082102),(2,p 0xdaa99294113c63142108)] ?_
  decide +kernel

theorem step33865 : Forces 14 118 11 [1,4,9,10,3,0,0,7,0,0,0,6,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step33866 : Forces 14 118 11 [1,4,9,0,3,10,0,7,0,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step64743 : Forces 14 118 12 [1,4,9,0,3,0,10,7,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step64744 : Forces 14 118 12 [1,4,9,11,3,0,10,7,0,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step64745 : Forces 14 118 12 [1,4,9,0,3,11,10,7,0,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step111686 : Forces 14 118 13 [1,4,9,0,3,0,10,7,11,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step111687 : Forces 14 118 13 [1,4,9,12,3,0,10,7,11,0,0,6,2] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step111688 : Forces 14 118 13 [1,4,9,0,3,12,10,7,11,0,0,6,2] [] Required := by
  refine priced 9998 [(769,p 0x6db2d4914a40a51c78c41852082902),(769,p 0x1b54a5242908),(2308,p 0x2e5294)] ?_
  decide +kernel

theorem step177485 : Forces 14 118 16 [1,4,9,0,3,0,10,7,11,12,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step177486 : Forces 14 118 16 [1,4,9,15,3,0,10,7,11,12,0,6,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step177487 : Forces 14 118 16 [1,4,9,0,3,15,10,7,11,12,0,6,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step177488 : Forces 14 118 16 [1,4,9,0,3,0,10,7,11,12,15,6,2] [] Required := by
  refine collision 8 10 10 13 23 ?_
  decide +kernel

theorem step167822 : Forces 14 118 15 [1,4,9,0,3,0,10,7,11,12,0,6,2] [] Required := by
  refine splitGap ?_ step177485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177486⟩, True.intro⟩, step177487⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149852 : Forces 14 118 14 [1,4,9,0,3,0,10,7,11,12,0,6,2] [] Required := by
  refine advance 0 3 ?_ step167822
  decide +kernel

theorem step111689 : Forces 14 118 13 [1,4,9,0,3,0,10,7,11,12,0,6,2] [] Required := by
  refine advance 1 3 ?_ step149852
  decide +kernel

theorem step111690 : Forces 14 118 13 [1,4,9,0,3,0,10,7,11,0,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step64746 : Forces 14 118 12 [1,4,9,0,3,0,10,7,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step111686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111687⟩, True.intro⟩, step111688⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111689⟩, step111690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111691 : Forces 14 118 13 [1,4,9,0,3,0,10,7,0,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step111692 : Forces 14 118 13 [1,4,9,12,3,0,10,7,0,11,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step111693 : Forces 14 118 13 [1,4,9,0,3,12,10,7,0,11,0,6,2] [] Required := by
  refine priced 10001 [(313,p 0x1b356a365250292712930949478e41862083102),(624,p 0x6cd5a8a94940949c68a41852082902),(3438,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step177489 : Forces 14 118 16 [1,4,9,0,3,0,10,7,12,11,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step177490 : Forces 14 118 16 [1,4,9,15,3,0,10,7,12,11,0,6,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step183165 : Forces 14 118 17 [1,4,9,0,3,15,10,7,12,11,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183166 : Forces 14 118 17 [1,4,9,16,3,15,10,7,12,11,0,6,2] [] Required := by
  refine collision 0 4 7 10 30 ?_
  decide +kernel

theorem step183167 : Forces 14 118 17 [1,4,9,0,3,15,10,7,12,11,16,6,2] [] Required := by
  refine collision 4 8 9 13 35 ?_
  decide +kernel

theorem step177491 : Forces 14 118 16 [1,4,9,0,3,15,10,7,12,11,0,6,2] [] Required := by
  refine splitGap ?_ step183165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183166⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177492 : Forces 14 118 16 [1,4,9,0,3,0,10,7,12,11,15,6,2] [] Required := by
  refine collision 8 10 10 13 23 ?_
  decide +kernel

theorem step167823 : Forces 14 118 15 [1,4,9,0,3,0,10,7,12,11,0,6,2] [] Required := by
  refine splitGap ?_ step177489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177490⟩, True.intro⟩, step177491⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149853 : Forces 14 118 14 [1,4,9,0,3,0,10,7,12,11,0,6,2] [] Required := by
  refine advance 0 3 ?_ step167823
  decide +kernel

theorem step111694 : Forces 14 118 13 [1,4,9,0,3,0,10,7,12,11,0,6,2] [] Required := by
  refine advance 1 3 ?_ step149853
  decide +kernel

theorem step111695 : Forces 14 118 13 [1,4,9,0,3,0,10,7,0,11,12,6,2] [] Required := by
  refine priced 11 [(1,p 0x5ca4a04a4e44831468a41852082902),(2,p 0x264a503463142108),(1,p 0x4a52)] ?_
  decide +kernel

theorem step64747 : Forces 14 118 12 [1,4,9,0,3,0,10,7,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step111691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111692⟩, True.intro⟩, step111693⟩, True.intro⟩, True.intro⟩, step111694⟩, True.intro⟩, step111695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64748 : Forces 14 118 12 [1,4,9,0,3,0,10,7,0,0,11,6,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step33867 : Forces 14 118 11 [1,4,9,0,3,0,10,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step64743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step64744⟩, True.intro⟩, step64745⟩, True.intro⟩, True.intro⟩, step64746⟩, step64747⟩, step64748⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64749 : Forces 14 118 12 [1,4,9,0,3,0,0,7,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step64750 : Forces 14 118 12 [1,4,9,11,3,0,0,7,10,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step64751 : Forces 14 118 12 [1,4,9,0,3,11,0,7,10,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step111696 : Forces 14 118 13 [1,4,9,0,3,0,11,7,10,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step111697 : Forces 14 118 13 [1,4,9,12,3,0,11,7,10,0,0,6,2] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step111698 : Forces 14 118 13 [1,4,9,0,3,12,11,7,10,0,0,6,2] [] Required := by
  refine priced 9998 [(769,p 0x6db2d4914a40a51c78c41852082902),(769,p 0x1b54a5242908),(2308,p 0x2e5294)] ?_
  decide +kernel

theorem step177493 : Forces 14 118 16 [1,4,9,0,3,0,11,7,10,12,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step177494 : Forces 14 118 16 [1,4,9,15,3,0,11,7,10,12,0,6,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step177495 : Forces 14 118 16 [1,4,9,0,3,15,11,7,10,12,0,6,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step183168 : Forces 14 118 17 [1,4,9,0,3,0,11,7,10,12,15,6,2] [16] Required := by
  refine priced 58 [(4,p 0x4c831478c41852082902),(2,p 0x44731468841842082102),(2,p 0x3c63142108)] ?_
  decide +kernel

theorem step183169 : Forces 14 118 17 [1,4,9,16,3,0,11,7,10,12,15,6,2] [] Required := by
  refine collision 0 5 9 12 33 ?_
  decide +kernel

theorem step183170 : Forces 14 118 17 [1,4,9,0,3,16,11,7,10,12,15,6,2] [] Required := by
  refine collision 5 7 9 11 27 ?_
  decide +kernel

theorem step177496 : Forces 14 118 16 [1,4,9,0,3,0,11,7,10,12,15,6,2] [] Required := by
  refine splitGap ?_ step183168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183169⟩, True.intro⟩, step183170⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167824 : Forces 14 118 15 [1,4,9,0,3,0,11,7,10,12,0,6,2] [] Required := by
  refine splitGap ?_ step177493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177494⟩, True.intro⟩, step177495⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149854 : Forces 14 118 14 [1,4,9,0,3,0,11,7,10,12,0,6,2] [] Required := by
  refine advance 0 3 ?_ step167824
  decide +kernel

theorem step111699 : Forces 14 118 13 [1,4,9,0,3,0,11,7,10,12,0,6,2] [] Required := by
  refine advance 1 3 ?_ step149854
  decide +kernel

theorem step111700 : Forces 14 118 13 [1,4,9,0,3,0,11,7,10,0,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step64752 : Forces 14 118 12 [1,4,9,0,3,0,11,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step111696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111697⟩, True.intro⟩, step111698⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111699⟩, step111700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111701 : Forces 14 118 13 [1,4,9,0,3,0,0,7,10,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step111702 : Forces 14 118 13 [1,4,9,12,3,0,0,7,10,11,0,6,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step111703 : Forces 14 118 13 [1,4,9,0,3,12,0,7,10,11,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step177497 : Forces 14 118 16 [1,4,9,0,3,0,12,7,10,11,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step177498 : Forces 14 118 16 [1,4,9,15,3,0,12,7,10,11,0,6,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step183171 : Forces 14 118 17 [1,4,9,0,3,15,12,7,10,11,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183172 : Forces 14 118 17 [1,4,9,16,3,15,12,7,10,11,0,6,2] [] Required := by
  refine collision 2 5 7 10 28 ?_
  decide +kernel

theorem step183173 : Forces 14 118 17 [1,4,9,0,3,15,12,7,10,11,16,6,2] [] Required := by
  refine collision 5 7 9 11 27 ?_
  decide +kernel

theorem step177499 : Forces 14 118 16 [1,4,9,0,3,15,12,7,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step183171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183172⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183173⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step177500 : Forces 14 118 16 [1,4,9,0,3,0,12,7,10,11,15,6,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step167825 : Forces 14 118 15 [1,4,9,0,3,0,12,7,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step177497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177498⟩, True.intro⟩, step177499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177500⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149855 : Forces 14 118 14 [1,4,9,0,3,0,12,7,10,11,0,6,2] [] Required := by
  refine advance 0 3 ?_ step167825
  decide +kernel

theorem step111704 : Forces 14 118 13 [1,4,9,0,3,0,12,7,10,11,0,6,2] [] Required := by
  refine advance 1 3 ?_ step149855
  decide +kernel

theorem step111705 : Forces 14 118 13 [1,4,9,0,3,0,0,7,10,11,12,6,2] [] Required := by
  refine priced 9998 [(545,p 0x154c931478c41852082902),(364,p 0x1344831468a41852082902),(303,p 0x113c73142908),(121,p 0x113463142108)] ?_
  decide +kernel

theorem step64753 : Forces 14 118 12 [1,4,9,0,3,0,0,7,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step111701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111702⟩, True.intro⟩, step111703⟩, step111704⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64754 : Forces 14 118 12 [1,4,9,0,3,0,0,7,10,0,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step33868 : Forces 14 118 11 [1,4,9,0,3,0,0,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step64749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step64750⟩, True.intro⟩, step64751⟩, step64752⟩, True.intro⟩, True.intro⟩, step64753⟩, step64754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64755 : Forces 14 118 12 [1,4,9,0,3,0,0,7,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step64756 : Forces 14 118 12 [1,4,9,11,3,0,0,7,0,10,0,6,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step64757 : Forces 14 118 12 [1,4,9,0,3,11,0,7,0,10,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step111706 : Forces 14 118 13 [1,4,9,0,3,0,11,7,0,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step111707 : Forces 14 118 13 [1,4,9,12,3,0,11,7,0,10,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step111708 : Forces 14 118 13 [1,4,9,0,3,12,11,7,0,10,0,6,2] [] Required := by
  refine priced 10001 [(313,p 0x1b356a365250292712930949478e41862083102),(624,p 0x6cd5a8a94940949c68a41852082902),(3438,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step177501 : Forces 14 118 16 [1,4,9,0,3,0,11,7,12,10,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step177502 : Forces 14 118 16 [1,4,9,15,3,0,11,7,12,10,0,6,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step177503 : Forces 14 118 16 [1,4,9,0,3,15,11,7,12,10,0,6,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step183174 : Forces 14 118 17 [1,4,9,0,3,0,11,7,12,10,15,6,2] [16] Required := by
  refine priced 58 [(4,p 0x4c831478c41852082902),(2,p 0x44731468841842082102),(2,p 0x3c63142108)] ?_
  decide +kernel

theorem step183175 : Forces 14 118 17 [1,4,9,16,3,0,11,7,12,10,15,6,2] [] Required := by
  refine collision 0 5 9 13 33 ?_
  decide +kernel

theorem step183176 : Forces 14 118 17 [1,4,9,0,3,16,11,7,12,10,15,6,2] [] Required := by
  refine collision 4 8 8 11 37 ?_
  decide +kernel

theorem step177504 : Forces 14 118 16 [1,4,9,0,3,0,11,7,12,10,15,6,2] [] Required := by
  refine splitGap ?_ step183174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183175⟩, True.intro⟩, step183176⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167826 : Forces 14 118 15 [1,4,9,0,3,0,11,7,12,10,0,6,2] [] Required := by
  refine splitGap ?_ step177501 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177502⟩, True.intro⟩, step177503⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149856 : Forces 14 118 14 [1,4,9,0,3,0,11,7,12,10,0,6,2] [] Required := by
  refine advance 0 3 ?_ step167826
  decide +kernel

theorem step111709 : Forces 14 118 13 [1,4,9,0,3,0,11,7,12,10,0,6,2] [] Required := by
  refine advance 1 3 ?_ step149856
  decide +kernel

theorem step111710 : Forces 14 118 13 [1,4,9,0,3,0,11,7,0,10,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step64758 : Forces 14 118 12 [1,4,9,0,3,0,11,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step111706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111707⟩, True.intro⟩, step111708⟩, True.intro⟩, True.intro⟩, step111709⟩, True.intro⟩, step111710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111711 : Forces 14 118 13 [1,4,9,0,3,0,0,7,11,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step111712 : Forces 14 118 13 [1,4,9,12,3,0,0,7,11,10,0,6,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step111713 : Forces 14 118 13 [1,4,9,0,3,12,0,7,11,10,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab48d5a0a94730939478c41862083102),(1,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step177505 : Forces 14 118 16 [1,4,9,0,3,0,12,7,11,10,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step177506 : Forces 14 118 16 [1,4,9,15,3,0,12,7,11,10,0,6,2] [] Required := by
  refine collision 1 4 7 10 28 ?_
  decide +kernel

theorem step177507 : Forces 14 118 16 [1,4,9,0,3,15,12,7,11,10,0,6,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step177508 : Forces 14 118 16 [1,4,9,0,3,0,12,7,11,10,15,6,2] [] Required := by
  refine collision 8 10 10 12 21 ?_
  decide +kernel

theorem step167827 : Forces 14 118 15 [1,4,9,0,3,0,12,7,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step177505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step177506⟩, True.intro⟩, step177507⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step177508⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149857 : Forces 14 118 14 [1,4,9,0,3,0,12,7,11,10,0,6,2] [] Required := by
  refine advance 0 3 ?_ step167827
  decide +kernel

theorem step111714 : Forces 14 118 13 [1,4,9,0,3,0,12,7,11,10,0,6,2] [] Required := by
  refine advance 1 3 ?_ step149857
  decide +kernel

theorem step111715 : Forces 14 118 13 [1,4,9,0,3,0,0,7,11,10,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step64759 : Forces 14 118 12 [1,4,9,0,3,0,0,7,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step111711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111712⟩, True.intro⟩, step111713⟩, step111714⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64760 : Forces 14 118 12 [1,4,9,0,3,0,0,7,0,10,11,6,2] [] Required := by
  refine priced 9997 [(312,p 0xd96941544831468a41852082902),(625,p 0xb94941344831468a41852082902),(1563,p 0x99294113463142108)] ?_
  decide +kernel

theorem step33869 : Forces 14 118 11 [1,4,9,0,3,0,0,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step64755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step64756⟩, True.intro⟩, step64757⟩, step64758⟩, True.intro⟩, step64759⟩, True.intro⟩, step64760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33870 : Forces 14 118 11 [1,4,9,0,3,0,0,7,0,0,10,6,2] [] Required := by
  refine priced 9999 [(588,p 0x36b94941344831468a41852082902),(1177,p 0x2ea9294113463142908),(588,p 0x2e99294113463142908),(588,p 0x2a99294113463142108),(588,p 0xa9294913463142108)] ?_
  decide +kernel

theorem step18029 : Forces 14 118 10 [1,4,9,0,3,0,0,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step33864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step33865⟩, True.intro⟩, step33866⟩, step33867⟩, True.intro⟩, step33868⟩, step33869⟩, step33870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18030 : Forces 14 118 10 [1,4,0,9,3,0,0,7,0,0,0,6,2] [] Required := by
  refine priced 9999 [(690,p 0xdb6d9694154c8314418834518828c2),(344,p 0xdb6b94941344731431882c518828c2),(345,p 0x5ad625291e318c)] ?_
  decide +kernel

end Pure14L118
