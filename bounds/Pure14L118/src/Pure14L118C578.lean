import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33899 : Forces 14 118 11 [1,4,0,0,3,0,0,7,0,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a990628f34518828c2),(2,p 0x6d529282688e628d24418820c2),(2,p 0x55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step33900 : Forces 14 118 11 [1,4,10,0,3,0,0,7,0,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step33901 : Forces 14 118 11 [1,4,0,10,3,0,0,7,0,0,9,6,2] [] Required := by
  refine priced 9998 [(172,p 0x36d9a94154c9314418834618830c2),(173,p 0x36d9a94154c9314418834518828c2),(689,p 0x36c94941344831439882c518828c2),(345,p 0x94a439ce)] ?_
  decide +kernel

theorem step64827 : Forces 14 118 12 [1,4,0,0,3,10,0,7,0,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step64828 : Forces 14 118 12 [1,4,11,0,3,10,0,7,0,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step64829 : Forces 14 118 12 [1,4,0,11,3,10,0,7,0,0,9,6,2] [] Required := by
  refine priced 9997 [(833,p 0x1b6cb4a0a92730839441c834618830c2),(834,p 0x5494a439ce)] ?_
  decide +kernel

theorem step64830 : Forces 14 118 12 [1,4,0,0,3,10,11,7,0,0,9,6,2] [] Required := by
  refine priced 20 [(1,p 0x1b6cb4a0524e252612929134518828c2),(1,p 0x6d5252812938d24318818c2),(2,p 0x2e992940b1c318818c2)] ?_
  decide +kernel

theorem step64831 : Forces 14 118 12 [1,4,0,0,3,10,0,7,11,0,9,6,2] [] Required := by
  refine priced 9999 [(312,p 0x1b35491aa41524e612729134618830c2),(157,p 0x1b35491aa41524e612728f34618830c2),(156,p 0x1b35491aa41524e612728f34518828c2),(937,p 0xb52888e730b1c318818c2)] ?_
  decide +kernel

theorem step111785 : Forces 14 118 13 [1,4,0,0,3,10,0,7,0,11,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step111786 : Forces 14 118 13 [1,4,12,0,3,10,0,7,0,11,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step111787 : Forces 14 118 13 [1,4,0,12,3,10,0,7,0,11,9,6,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step111788 : Forces 14 118 13 [1,4,0,0,3,10,12,7,0,11,9,6,2] [] Required := by
  refine priced 4 [(1,p 0x15252812938d24318818c2)] ?_
  decide +kernel

theorem step111789 : Forces 14 118 13 [1,4,0,0,3,10,0,7,12,11,9,6,2] [] Required := by
  refine priced 10003 [(667,p 0x1524e612728f34618830c2),(666,p 0x111ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step64832 : Forces 14 118 12 [1,4,0,0,3,10,0,7,0,11,9,6,2] [] Required := by
  refine splitGap ?_ step111785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111786⟩, step111787⟩, True.intro⟩, True.intro⟩, step111788⟩, True.intro⟩, step111789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33902 : Forces 14 118 11 [1,4,0,0,3,10,0,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step64827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64828⟩, step64829⟩, True.intro⟩, True.intro⟩, step64830⟩, True.intro⟩, step64831⟩, step64832⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33903 : Forces 14 118 11 [1,4,0,0,3,0,10,7,0,0,9,6,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step33904 : Forces 14 118 11 [1,4,0,0,3,0,0,7,10,0,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step64833 : Forces 14 118 12 [1,4,0,0,3,0,0,7,0,10,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x1b2d282a990628f34518828c2),(2,p 0x1529282688e628d24418820c2),(2,p 0x1325282278c62891c318818c2)] ?_
  decide +kernel

theorem step64834 : Forces 14 118 12 [1,4,11,0,3,0,0,7,0,10,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step64835 : Forces 14 118 12 [1,4,0,11,3,0,0,7,0,10,9,6,2] [] Required := by
  refine priced 9 [(1,p 0xd96941344831441882c518828c2)] ?_
  decide +kernel

theorem step111790 : Forces 14 118 13 [1,4,0,0,3,11,0,7,0,10,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step111791 : Forces 14 118 13 [1,4,12,0,3,11,0,7,0,10,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step111792 : Forces 14 118 13 [1,4,0,12,3,11,0,7,0,10,9,6,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step111793 : Forces 14 118 13 [1,4,0,0,3,11,12,7,0,10,9,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step111794 : Forces 14 118 13 [1,4,0,0,3,11,0,7,12,10,9,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step64836 : Forces 14 118 12 [1,4,0,0,3,11,0,7,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step111790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111791⟩, step111792⟩, True.intro⟩, True.intro⟩, step111793⟩, True.intro⟩, step111794⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111795 : Forces 14 118 13 [1,4,0,0,3,0,11,7,0,10,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step111796 : Forces 14 118 13 [1,4,12,0,3,0,11,7,0,10,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step111797 : Forces 14 118 13 [1,4,0,12,3,0,11,7,0,10,9,6,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step111798 : Forces 14 118 13 [1,4,0,0,3,12,11,7,0,10,9,6,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step111799 : Forces 14 118 13 [1,4,0,0,3,0,11,7,12,10,9,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step64837 : Forces 14 118 12 [1,4,0,0,3,0,11,7,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step111795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111796⟩, step111797⟩, True.intro⟩, step111798⟩, True.intro⟩, True.intro⟩, step111799⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64838 : Forces 14 118 12 [1,4,0,0,3,0,0,7,11,10,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x2a990628f34518828c2),(2,p 0x2688e628d24418820c2),(2,p 0x2278c62891c318818c2)] ?_
  decide +kernel

theorem step33905 : Forces 14 118 11 [1,4,0,0,3,0,0,7,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step64833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64834⟩, step64835⟩, True.intro⟩, step64836⟩, step64837⟩, True.intro⟩, step64838⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18035 : Forces 14 118 10 [1,4,0,0,3,0,0,7,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step33899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33900⟩, step33901⟩, True.intro⟩, step33902⟩, step33903⟩, True.intro⟩, step33904⟩, step33905⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18036 : Forces 14 118 10 [1,4,0,0,3,0,0,0,7,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa990628f34518828c2),(2,p 0x1b6ca524aa688e628d24418820c2),(2,p 0x6ca5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step33906 : Forces 14 118 11 [1,4,9,0,3,0,0,0,7,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c831478c41852082902),(2,p 0xdb6529255344731468841842082102),(2,p 0x3652944d13c63142108)] ?_
  decide +kernel

theorem step33907 : Forces 14 118 11 [1,4,9,10,3,0,0,0,7,0,0,6,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step33908 : Forces 14 118 11 [1,4,9,0,3,10,0,0,7,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step64839 : Forces 14 118 12 [1,4,9,0,3,0,10,0,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step64840 : Forces 14 118 12 [1,4,9,11,3,0,10,0,7,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step64841 : Forces 14 118 12 [1,4,9,0,3,11,10,0,7,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step111800 : Forces 14 118 13 [1,4,9,0,3,0,10,11,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step111801 : Forces 14 118 13 [1,4,9,12,3,0,10,11,7,0,0,6,2] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step111802 : Forces 14 118 13 [1,4,9,0,3,12,10,11,7,0,0,6,2] [] Required := by
  refine priced 9998 [(769,p 0x6db2d4914a40a51c78c41852082902),(769,p 0x1b54a5242908),(2308,p 0x2e5294)] ?_
  decide +kernel

theorem step111803 : Forces 14 118 13 [1,4,9,0,3,0,10,11,7,12,0,6,2] [] Required := by
  refine priced 20 [(1,p 0xd9ab50d5a45ad04c931478c41852082902),(1,p 0xd9ab50d5a45ad04c831468a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step111804 : Forces 14 118 13 [1,4,9,0,3,0,10,11,7,0,12,6,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step64842 : Forces 14 118 12 [1,4,9,0,3,0,10,11,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step111800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111801⟩, True.intro⟩, step111802⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111803⟩, step111804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111805 : Forces 14 118 13 [1,4,9,0,3,0,10,0,7,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step111806 : Forces 14 118 13 [1,4,9,12,3,0,10,0,7,11,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step111807 : Forces 14 118 13 [1,4,9,0,3,12,10,0,7,11,0,6,2] [] Required := by
  refine priced 11 [(1,p 0x1b356a1ab497290712830841478c41852082902),(1,p 0xb5ac4210)] ?_
  decide +kernel

theorem step111808 : Forces 14 118 13 [1,4,9,0,3,0,10,12,7,11,0,6,2] [] Required := by
  refine priced 20 [(1,p 0xd9ab50d5a45ad04c931478c41852082902),(1,p 0xd9ab50d5a45ad04c831468a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step111809 : Forces 14 118 13 [1,4,9,0,3,0,10,0,7,11,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step64843 : Forces 14 118 12 [1,4,9,0,3,0,10,0,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step111805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111806⟩, True.intro⟩, step111807⟩, True.intro⟩, step111808⟩, True.intro⟩, True.intro⟩, step111809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111810 : Forces 14 118 13 [1,4,9,0,3,0,10,0,7,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step111811 : Forces 14 118 13 [1,4,9,12,3,0,10,0,7,0,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x366a925ca41c99062873103186),(2,p 0x1b29492a4a0e4473143188),(2,p 0x14a51321071e318a)] ?_
  decide +kernel

theorem step111812 : Forces 14 118 13 [1,4,9,0,3,12,10,0,7,0,11,6,2] [] Required := by
  refine priced 9998 [(769,p 0xd9aa495250712830941478c41862083102),(3077,p 0xa5284210)] ?_
  decide +kernel

theorem step111813 : Forces 14 118 13 [1,4,9,0,3,0,10,12,7,0,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step111814 : Forces 14 118 13 [1,4,9,0,3,0,10,0,7,12,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step64844 : Forces 14 118 12 [1,4,9,0,3,0,10,0,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step111810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111811⟩, True.intro⟩, step111812⟩, True.intro⟩, step111813⟩, True.intro⟩, step111814⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33909 : Forces 14 118 11 [1,4,9,0,3,0,10,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step64839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step64840⟩, True.intro⟩, step64841⟩, True.intro⟩, step64842⟩, True.intro⟩, step64843⟩, step64844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64845 : Forces 14 118 12 [1,4,9,0,3,0,0,10,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step64846 : Forces 14 118 12 [1,4,9,11,3,0,0,10,7,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step64847 : Forces 14 118 12 [1,4,9,0,3,11,0,10,7,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step111815 : Forces 14 118 13 [1,4,9,0,3,0,11,10,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step111816 : Forces 14 118 13 [1,4,9,12,3,0,11,10,7,0,0,6,2] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step111817 : Forces 14 118 13 [1,4,9,0,3,12,11,10,7,0,0,6,2] [] Required := by
  refine priced 9998 [(769,p 0x6db2d4914a40a51c78c41852082902),(769,p 0x1b54a5242908),(2308,p 0x2e5294)] ?_
  decide +kernel

theorem step111818 : Forces 14 118 13 [1,4,9,0,3,0,11,10,7,12,0,6,2] [] Required := by
  refine priced 20 [(1,p 0xd9ab50d5a45ad04c931478c41852082902),(1,p 0xd9ab50d5a45ad04c831468a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step111819 : Forces 14 118 13 [1,4,9,0,3,0,11,10,7,0,12,6,2] [] Required := by
  refine priced 2 [(1,p 0x2a52923463142908)] ?_
  decide +kernel

theorem step64848 : Forces 14 118 12 [1,4,9,0,3,0,11,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step111815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111816⟩, True.intro⟩, step111817⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111818⟩, step111819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64849 : Forces 14 118 12 [1,4,9,0,3,0,0,10,7,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c931468c41852082902)] ?_
  decide +kernel

theorem step64850 : Forces 14 118 12 [1,4,9,0,3,0,0,10,7,0,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step33910 : Forces 14 118 11 [1,4,9,0,3,0,0,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step64845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step64846⟩, True.intro⟩, step64847⟩, step64848⟩, True.intro⟩, True.intro⟩, step64849⟩, step64850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33911 : Forces 14 118 11 [1,4,9,0,3,0,0,0,7,10,0,6,2] [] Required := by
  refine priced 9998 [(238,p 0x6cd5a86ad25d54c931478c41852082902),(476,p 0x6cd5a86ad25d54c831478c41852082902),(238,p 0x6cd5a86ad25d544831468a41852082902),(477,p 0x2d6b2279a318a)] ?_
  decide +kernel

theorem step33912 : Forces 14 118 11 [1,4,9,0,3,0,0,0,7,0,10,6,2] [] Required := by
  refine priced 2 [(1,p 0x2a52924cf3463142908)] ?_
  decide +kernel

theorem step18037 : Forces 14 118 10 [1,4,9,0,3,0,0,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step33906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step33907⟩, True.intro⟩, step33908⟩, step33909⟩, step33910⟩, True.intro⟩, step33911⟩, step33912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18038 : Forces 14 118 10 [1,4,0,9,3,0,0,0,7,0,0,6,2] [] Required := by
  refine priced 80 [(1,p 0xdb66a925d54c9314418834618830c2),(5,p 0xdb66a925d54c8314398834518828c2),(2,p 0xdb65a9255344831439882c518828c2),(2,p 0x2d6b2239ce)] ?_
  decide +kernel

theorem step18039 : Forces 14 118 10 [1,4,0,0,3,9,0,0,7,0,0,6,2] [] Required := by
  refine priced 9999 [(357,p 0xdb66a926d524e612728f34618830c2),(357,p 0xdb66a925d524e612728f34518828c2),(715,p 0xdaa52924cf1ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step33913 : Forces 14 118 11 [1,4,0,0,3,0,9,0,7,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step64851 : Forces 14 118 12 [1,4,10,0,3,0,9,0,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step64852 : Forces 14 118 12 [1,4,10,11,3,0,9,0,7,0,0,6,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step64853 : Forces 14 118 12 [1,4,10,0,3,11,9,0,7,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step111820 : Forces 14 118 13 [1,4,10,0,3,0,9,11,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step111821 : Forces 14 118 13 [1,4,10,12,3,0,9,11,7,0,0,6,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step111822 : Forces 14 118 13 [1,4,10,0,3,12,9,11,7,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step111823 : Forces 14 118 13 [1,4,10,0,3,0,9,11,7,12,0,6,2] [] Required := by
  refine priced 20 [(1,p 0xd9ab50d5a45ad04c931478c41852082902),(1,p 0xd9ab50d5a45ad04c931468a41852082902)] ?_
  decide +kernel

theorem step111824 : Forces 14 118 13 [1,4,10,0,3,0,9,11,7,0,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step64854 : Forces 14 118 12 [1,4,10,0,3,0,9,11,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step111820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111821⟩, True.intro⟩, step111822⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111823⟩, step111824⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111825 : Forces 14 118 13 [1,4,10,0,3,0,9,0,7,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step111826 : Forces 14 118 13 [1,4,10,12,3,0,9,0,7,11,0,6,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step111827 : Forces 14 118 13 [1,4,10,0,3,12,9,0,7,11,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step111828 : Forces 14 118 13 [1,4,10,0,3,0,9,12,7,11,0,6,2] [] Required := by
  refine priced 20 [(1,p 0xd9ab50d5a45ad04c931478c41852082902),(1,p 0xd9ab50d5a45ad04c831468a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step111829 : Forces 14 118 13 [1,4,10,0,3,0,9,0,7,11,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step64855 : Forces 14 118 12 [1,4,10,0,3,0,9,0,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step111825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111826⟩, True.intro⟩, step111827⟩, True.intro⟩, step111828⟩, True.intro⟩, True.intro⟩, step111829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111830 : Forces 14 118 13 [1,4,10,0,3,0,9,0,7,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step111831 : Forces 14 118 13 [1,4,10,12,3,0,9,0,7,0,11,6,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step111832 : Forces 14 118 13 [1,4,10,0,3,12,9,0,7,0,11,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step111833 : Forces 14 118 13 [1,4,10,0,3,0,9,12,7,0,11,6,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step111834 : Forces 14 118 13 [1,4,10,0,3,0,9,0,7,12,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step64856 : Forces 14 118 12 [1,4,10,0,3,0,9,0,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step111830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111831⟩, True.intro⟩, step111832⟩, True.intro⟩, step111833⟩, True.intro⟩, step111834⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33914 : Forces 14 118 11 [1,4,10,0,3,0,9,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step64851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step64852⟩, True.intro⟩, step64853⟩, True.intro⟩, step64854⟩, True.intro⟩, step64855⟩, step64856⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33915 : Forces 14 118 11 [1,4,0,10,3,0,9,0,7,0,0,6,2] [] Required := by
  refine priced 80 [(1,p 0x6db35492e520e4c9314418834618830c2),(5,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db2d492a4a0e44831439882c518828c2)] ?_
  decide +kernel

theorem step33916 : Forces 14 118 11 [1,4,0,0,3,10,9,0,7,0,0,6,2] [] Required := by
  refine priced 10002 [(244,p 0x6db35492e520e250612828f34618830c2),(244,p 0x6db35492e520e250612828f34518828c2),(244,p 0x6db35492a520e250612828f34518828c2),(366,p 0x1b64a524990838b1c318818c2),(365,p 0x1b54a524990838b1c318818c2)] ?_
  decide +kernel

theorem step64857 : Forces 14 118 12 [1,4,0,0,3,0,9,10,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step111835 : Forces 14 118 13 [1,4,11,0,3,0,9,10,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step111836 : Forces 14 118 13 [1,4,11,12,3,0,9,10,7,0,0,6,2] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step111837 : Forces 14 118 13 [1,4,11,0,3,12,9,10,7,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step111838 : Forces 14 118 13 [1,4,11,0,3,0,9,10,7,12,0,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step149909 : Forces 14 118 14 [1,4,11,0,3,0,9,10,7,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c831478c41852082902),(2,p 0x6ca524529044731468841842082102),(2,p 0x52943c63142108)] ?_
  decide +kernel

theorem step149910 : Forces 14 118 14 [1,4,11,13,3,0,9,10,7,0,12,6,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step149911 : Forces 14 118 14 [1,4,11,0,3,13,9,10,7,0,12,6,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step149912 : Forces 14 118 14 [1,4,11,0,3,0,9,10,7,13,12,6,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step111839 : Forces 14 118 13 [1,4,11,0,3,0,9,10,7,0,12,6,2] [] Required := by
  refine splitGap ?_ step149909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step149910⟩, True.intro⟩, step149911⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149912⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64858 : Forces 14 118 12 [1,4,11,0,3,0,9,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step111835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111836⟩, True.intro⟩, step111837⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111838⟩, step111839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64859 : Forces 14 118 12 [1,4,0,11,3,0,9,10,7,0,0,6,2] [] Required := by
  refine priced 4999 [(86,p 0x36d9aa48b520528e4c9314418834518828c2),(259,p 0x36d9aa48b520528e4c8314398834518828c2),(172,p 0x1b6cb524529044831439882c518828c2)] ?_
  decide +kernel

theorem step64860 : Forces 14 118 12 [1,4,0,0,3,11,9,10,7,0,0,6,2] [] Required := by
  refine priced 5002 [(435,p 0xdb66a922d4814a38f34518828c2),(217,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step64861 : Forces 14 118 12 [1,4,0,0,3,0,9,10,7,11,0,6,2] [] Required := by
  refine priced 9998 [(159,p 0x366ad435691ab40b59ca94629134618830c2),(317,p 0x1b356a1ab48b5a0992628f34518828c2),(159,p 0x1b356a1ab48b5a0992628d2c518828c2),(317,p 0x1b356a1ab48b5a0990628d2c518828c2)] ?_
  decide +kernel

theorem step64862 : Forces 14 118 12 [1,4,0,0,3,0,9,10,7,0,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step33917 : Forces 14 118 11 [1,4,0,0,3,0,9,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step64857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64858⟩, step64859⟩, True.intro⟩, step64860⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64861⟩, step64862⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33918 : Forces 14 118 11 [1,4,0,0,3,0,9,0,7,10,0,6,2] [] Required := by
  refine priced 33 [(2,p 0x6cd5a86ad25ca41c992628f34518828c2),(1,p 0x6cd5a86ad254a41c890628d2c518828c2),(1,p 0x365ad44c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step64863 : Forces 14 118 12 [1,4,0,0,3,0,9,0,7,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step64864 : Forces 14 118 12 [1,4,11,0,3,0,9,0,7,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step64865 : Forces 14 118 12 [1,4,0,11,3,0,9,0,7,0,10,6,2] [] Required := by
  refine priced 10001 [(255,p 0x1b35492e520e4c9314398834618830c2),(637,p 0x1b35492e520e4c8314398834518828c2),(63,p 0x172949264a0e3c731431882c518828c2)] ?_
  decide +kernel

theorem step64866 : Forces 14 118 12 [1,4,0,0,3,11,9,0,7,0,10,6,2] [] Required := by
  refine priced 10001 [(185,p 0x1b35492e520e250612828f34618830c2),(371,p 0x1b35492e520e250612828f34518828c2),(185,p 0x1b35492a4a0e250612828f34518828c2),(740,p 0x5ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step64867 : Forces 14 118 12 [1,4,0,0,3,0,9,11,7,0,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step64868 : Forces 14 118 12 [1,4,0,0,3,0,9,0,7,11,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step33919 : Forces 14 118 11 [1,4,0,0,3,0,9,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step64863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64864⟩, step64865⟩, True.intro⟩, step64866⟩, True.intro⟩, step64867⟩, True.intro⟩, step64868⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18040 : Forces 14 118 10 [1,4,0,0,3,0,9,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step33913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33914⟩, step33915⟩, True.intro⟩, step33916⟩, True.intro⟩, step33917⟩, True.intro⟩, step33918⟩, step33919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33920 : Forces 14 118 11 [1,4,0,0,3,0,0,9,7,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a990628f34518828c2),(2,p 0xdb6529229482688e628d24418820c2),(2,p 0x1b294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step64869 : Forces 14 118 12 [1,4,10,0,3,0,0,9,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step64870 : Forces 14 118 12 [1,4,10,11,3,0,0,9,7,0,0,6,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step64871 : Forces 14 118 12 [1,4,10,0,3,11,0,9,7,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step111840 : Forces 14 118 13 [1,4,10,0,3,0,11,9,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step111841 : Forces 14 118 13 [1,4,10,12,3,0,11,9,7,0,0,6,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step111842 : Forces 14 118 13 [1,4,10,0,3,12,11,9,7,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step111843 : Forces 14 118 13 [1,4,10,0,3,0,11,9,7,12,0,6,2] [] Required := by
  refine priced 20 [(1,p 0xd9ab50d5a45ad04c931478c41852082902),(1,p 0xd9ab50d5a45ad04c831468a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step111844 : Forces 14 118 13 [1,4,10,0,3,0,11,9,7,0,12,6,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step64872 : Forces 14 118 12 [1,4,10,0,3,0,11,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step111840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step111841⟩, True.intro⟩, step111842⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111843⟩, step111844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64873 : Forces 14 118 12 [1,4,10,0,3,0,0,9,7,11,0,6,2] [] Required := by
  refine priced 9999 [(227,p 0x366ad435691ab41754a31478c41862083102),(228,p 0x366ad4356918b4154c931478c41852082902),(227,p 0x366ad4356916b4154c831478c41852082902),(227,p 0x366ad4356916b4154c831468a41852082902)] ?_
  decide +kernel

theorem step64874 : Forces 14 118 12 [1,4,10,0,3,0,0,9,7,0,11,6,2] [] Required := by
  refine priced 2 [(1,p 0xa94a4913463142908)] ?_
  decide +kernel

theorem step33921 : Forces 14 118 11 [1,4,10,0,3,0,0,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step64869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step64870⟩, True.intro⟩, step64871⟩, step64872⟩, True.intro⟩, True.intro⟩, step64873⟩, step64874⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33922 : Forces 14 118 11 [1,4,0,10,3,0,0,9,7,0,0,6,2] [] Required := by
  refine priced 10004 [(244,p 0x6db354918a4154c9314418834618830c2),(488,p 0x6db354916a4154c8314398834518828c2),(244,p 0x6db2d4914a41344731439882c518828c2),(487,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step33923 : Forces 14 118 11 [1,4,0,0,3,10,0,9,7,0,0,6,2] [] Required := by
  refine priced 10003 [(667,p 0x6db35491aa41524e612728f34618830c2),(666,p 0x36a94a4911ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step64875 : Forces 14 118 12 [1,4,0,0,3,0,10,9,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step64876 : Forces 14 118 12 [1,4,11,0,3,0,10,9,7,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step64877 : Forces 14 118 12 [1,4,0,11,3,0,10,9,7,0,0,6,2] [] Required := by
  refine priced 4999 [(86,p 0x36d9aa48b520528e4c9314418834518828c2),(259,p 0x36d9aa48b520528e4c8314398834518828c2),(172,p 0x1b6cb524529044831439882c518828c2)] ?_
  decide +kernel

theorem step64878 : Forces 14 118 12 [1,4,0,0,3,11,10,9,7,0,0,6,2] [] Required := by
  refine priced 5002 [(435,p 0xdb66a922d4814a38f34518828c2),(217,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step64879 : Forces 14 118 12 [1,4,0,0,3,0,10,9,7,11,0,6,2] [] Required := by
  refine priced 9998 [(159,p 0x366ad435691ab40b59ca94629134618830c2),(317,p 0x1b356a1ab48b5a0992628f34518828c2),(159,p 0x1b356a1ab48b5a0992628d2c518828c2),(317,p 0x1b356a1ab48b5a0990628d2c518828c2)] ?_
  decide +kernel

theorem step64880 : Forces 14 118 12 [1,4,0,0,3,0,10,9,7,0,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step33924 : Forces 14 118 11 [1,4,0,0,3,0,10,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step64875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64876⟩, step64877⟩, True.intro⟩, step64878⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64879⟩, step64880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33925 : Forces 14 118 11 [1,4,0,0,3,0,0,9,7,10,0,6,2] [] Required := by
  refine priced 10001 [(395,p 0x6cd5a86ad235682aa92628f34618830c2),(526,p 0x6cd5a86ad22d682a990628d2c518828c2),(132,p 0x78c63091c318818c2),(131,p 0x3c631818c6)] ?_
  decide +kernel

theorem step33926 : Forces 14 118 11 [1,4,0,0,3,0,0,9,7,0,10,6,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step18041 : Forces 14 118 10 [1,4,0,0,3,0,0,9,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step33920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33921⟩, step33922⟩, True.intro⟩, step33923⟩, step33924⟩, True.intro⟩, True.intro⟩, step33925⟩, step33926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18042 : Forces 14 118 10 [1,4,0,0,3,0,0,0,7,9,0,6,2] [] Required := by
  refine priced 10000 [(308,p 0xd9ab50d5a4baa992628f34518828c2),(461,p 0xd9ab50d5a4baa990628f34518828c2),(154,p 0xd9ab50d5a4baa990628d2c518828c2),(77,p 0xd9ab50b5a49a278e628b1c318818c2),(231,p 0x2d6b2279a318a1c318818c2)] ?_
  decide +kernel

theorem step33927 : Forces 14 118 11 [1,4,0,0,3,0,0,0,7,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa990628f34518828c2),(2,p 0x6ca524aa688e628d24418820c2),(2,p 0xa5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step33928 : Forces 14 118 11 [1,4,10,0,3,0,0,0,7,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step33929 : Forces 14 118 11 [1,4,0,10,3,0,0,0,7,0,9,6,2] [] Required := by
  refine priced 80 [(1,p 0x366a925d54c9314418834618830c2),(5,p 0x366a925d54c8314398834518828c2),(2,p 0x365a9255344831439882c518828c2),(2,p 0x2239ce)] ?_
  decide +kernel

theorem step33930 : Forces 14 118 11 [1,4,0,0,3,10,0,0,7,0,9,6,2] [] Required := by
  refine priced 10003 [(333,p 0x366a926d524e612728f34618830c2),(334,p 0x366a925d524e612728f34618830c2),(666,p 0x2e52924d11ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step64881 : Forces 14 118 12 [1,4,0,0,3,0,10,0,7,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step64882 : Forces 14 118 12 [1,4,11,0,3,0,10,0,7,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step64883 : Forces 14 118 12 [1,4,0,11,3,0,10,0,7,0,9,6,2] [] Required := by
  refine priced 41 [(1,p 0x1b35492e520e4c9314398834618830c2),(2,p 0x1b35492e520e4c8314398834518828c2),(1,p 0x1b31492a4a0e44831439882c518828c2)] ?_
  decide +kernel

theorem step64884 : Forces 14 118 12 [1,4,0,0,3,11,10,0,7,0,9,6,2] [] Required := by
  refine priced 10001 [(185,p 0x1b35492e520e250612828f34618830c2),(371,p 0x1b35492e520e250612828f34518828c2),(185,p 0x1b35492a4a0e250612828f34518828c2),(740,p 0x5ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step111845 : Forces 14 118 13 [1,4,0,0,3,0,10,11,7,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step111846 : Forces 14 118 13 [1,4,12,0,3,0,10,11,7,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step111847 : Forces 14 118 13 [1,4,0,12,3,0,10,11,7,0,9,6,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step111848 : Forces 14 118 13 [1,4,0,0,3,12,10,11,7,0,9,6,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step111849 : Forces 14 118 13 [1,4,0,0,3,0,10,11,7,12,9,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step64885 : Forces 14 118 12 [1,4,0,0,3,0,10,11,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step111845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111846⟩, step111847⟩, True.intro⟩, step111848⟩, True.intro⟩, True.intro⟩, True.intro⟩, step111849⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64886 : Forces 14 118 12 [1,4,0,0,3,0,10,0,7,11,9,6,2] [] Required := by
  refine priced 10000 [(571,p 0x5ca41c990628f34518828c2),(286,p 0x5ca41c890628d2c518828c2),(572,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step33931 : Forces 14 118 11 [1,4,0,0,3,0,10,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step64881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step64882⟩, step64883⟩, True.intro⟩, step64884⟩, True.intro⟩, step64885⟩, True.intro⟩, step64886⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33932 : Forces 14 118 11 [1,4,0,0,3,0,0,10,7,0,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step33933 : Forces 14 118 11 [1,4,0,0,3,0,0,0,7,10,9,6,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step18043 : Forces 14 118 10 [1,4,0,0,3,0,0,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step33927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33928⟩, step33929⟩, True.intro⟩, step33930⟩, step33931⟩, step33932⟩, True.intro⟩, step33933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8844 : Forces 14 118 9 [1,4,0,0,3,0,0,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step18036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step18037⟩, step18038⟩, True.intro⟩, step18039⟩, step18040⟩, step18041⟩, True.intro⟩, step18042⟩, step18043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3681 : Forces 14 118 8 [1,4,0,0,3,0,0,0,7,0,0,6,2] [] Required := by
  refine advance 11 13 ?_ step8844
  decide +kernel

theorem step18044 : Forces 14 118 10 [1,4,0,0,3,0,0,0,0,7,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa990628f34518828c2),(2,p 0x1b356a2aaa688e628d24418820c2),(2,p 0x356b269a278c62891c318818c2)] ?_
  decide +kernel

theorem step18045 : Forces 14 118 10 [1,4,9,0,3,0,0,0,0,7,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab51955544831468a41852082902),(1,p 0xb5ac9a279a318a)] ?_
  decide +kernel

theorem step18046 : Forces 14 118 10 [1,4,0,9,3,0,0,0,0,7,0,6,2] [] Required := by
  refine priced 10003 [(526,p 0xd9ab51b5d54c8314418834518828c2),(527,p 0xd9ab51b55344831439882c518828c2)] ?_
  decide +kernel

end Pure14L118
