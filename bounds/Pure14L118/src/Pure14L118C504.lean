import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32778 : Forces 14 118 11 [1,3,0,0,9,0,0,6,0,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a990628f34518828c2),(2,p 0x6d529282688e628d24418820c2),(2,p 0x55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step32779 : Forces 14 118 11 [1,3,10,0,9,0,0,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step62190 : Forces 14 118 12 [1,3,0,10,9,0,0,6,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9694154c8314398834518828c2),(2,p 0x36a949413447314318824418820c2),(2,p 0x154c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step62191 : Forces 14 118 12 [1,3,11,10,9,0,0,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step107867 : Forces 14 118 13 [1,3,0,10,9,11,0,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step107868 : Forces 14 118 13 [1,3,12,10,9,11,0,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166833 : Forces 14 118 15 [1,3,0,10,9,11,12,6,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step166834 : Forces 14 118 15 [1,3,14,10,9,11,12,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step166835 : Forces 14 118 15 [1,3,0,10,9,11,12,6,14,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step166836 : Forces 14 118 15 [1,3,0,10,9,11,12,6,0,14,8,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step147278 : Forces 14 118 14 [1,3,0,10,9,11,12,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step166833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166834⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166835⟩, step166836⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107869 : Forces 14 118 13 [1,3,0,10,9,11,12,6,0,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147278
  decide +kernel

theorem step166837 : Forces 14 118 15 [1,3,0,10,9,11,0,6,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step166838 : Forces 14 118 15 [1,3,14,10,9,11,0,6,12,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step166839 : Forces 14 118 15 [1,3,0,10,9,11,14,6,12,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step182762 : Forces 14 118 17 [1,3,0,10,9,11,0,6,12,14,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step182763 : Forces 14 118 17 [1,3,16,10,9,11,0,6,12,14,8,5,2] [] Required := by
  refine collision 1 4 9 13 29 ?_
  decide +kernel

theorem step182764 : Forces 14 118 17 [1,3,0,10,9,11,16,6,12,14,8,5,2] [] Required := by
  refine collision 5 7 9 12 27 ?_
  decide +kernel

theorem step176918 : Forces 14 118 16 [1,3,0,10,9,11,0,6,12,14,8,5,2] [] Required := by
  refine splitGap ?_ step182762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182763⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182764⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166840 : Forces 14 118 15 [1,3,0,10,9,11,0,6,12,14,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176918
  decide +kernel

theorem step147279 : Forces 14 118 14 [1,3,0,10,9,11,0,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step166837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166838⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166839⟩, True.intro⟩, True.intro⟩, step166840⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107870 : Forces 14 118 13 [1,3,0,10,9,11,0,6,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147279
  decide +kernel

theorem step107871 : Forces 14 118 13 [1,3,0,10,9,11,0,6,0,12,8,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step62192 : Forces 14 118 12 [1,3,0,10,9,11,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step107867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107868⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107869⟩, True.intro⟩, step107870⟩, step107871⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107872 : Forces 14 118 13 [1,3,0,10,9,0,11,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step107873 : Forces 14 118 13 [1,3,12,10,9,0,11,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166841 : Forces 14 118 15 [1,3,0,10,9,12,11,6,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step166842 : Forces 14 118 15 [1,3,14,10,9,12,11,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step166843 : Forces 14 118 15 [1,3,0,10,9,12,11,6,14,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step166844 : Forces 14 118 15 [1,3,0,10,9,12,11,6,0,14,8,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step147280 : Forces 14 118 14 [1,3,0,10,9,12,11,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step166841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166842⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166843⟩, step166844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107874 : Forces 14 118 13 [1,3,0,10,9,12,11,6,0,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147280
  decide +kernel

theorem step166845 : Forces 14 118 15 [1,3,0,10,9,0,11,6,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step166846 : Forces 14 118 15 [1,3,14,10,9,0,11,6,12,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step182765 : Forces 14 118 17 [1,3,0,10,9,14,11,6,12,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182766 : Forces 14 118 17 [1,3,16,10,9,14,11,6,12,0,8,5,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step182767 : Forces 14 118 17 [1,3,0,10,9,14,11,6,12,16,8,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step176919 : Forces 14 118 16 [1,3,0,10,9,14,11,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step182765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182766⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182767⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166847 : Forces 14 118 15 [1,3,0,10,9,14,11,6,12,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176919
  decide +kernel

theorem step166848 : Forces 14 118 15 [1,3,0,10,9,0,11,6,12,14,8,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step147281 : Forces 14 118 14 [1,3,0,10,9,0,11,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step166845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166846⟩, True.intro⟩, True.intro⟩, step166847⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107875 : Forces 14 118 13 [1,3,0,10,9,0,11,6,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147281
  decide +kernel

theorem step166849 : Forces 14 118 15 [1,3,0,10,9,0,11,6,0,12,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step166850 : Forces 14 118 15 [1,3,14,10,9,0,11,6,0,12,8,5,2] [] Required := by
  refine collision 1 4 9 13 27 ?_
  decide +kernel

theorem step166851 : Forces 14 118 15 [1,3,0,10,9,14,11,6,0,12,8,5,2] [] Required := by
  refine collision 5 7 9 12 25 ?_
  decide +kernel

theorem step166852 : Forces 14 118 15 [1,3,0,10,9,0,11,6,14,12,8,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step147282 : Forces 14 118 14 [1,3,0,10,9,0,11,6,0,12,8,5,2] [] Required := by
  refine splitGap ?_ step166849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166850⟩, True.intro⟩, True.intro⟩, step166851⟩, True.intro⟩, True.intro⟩, step166852⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107876 : Forces 14 118 13 [1,3,0,10,9,0,11,6,0,12,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147282
  decide +kernel

theorem step62193 : Forces 14 118 12 [1,3,0,10,9,0,11,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step107872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107873⟩, True.intro⟩, True.intro⟩, step107874⟩, True.intro⟩, True.intro⟩, step107875⟩, step107876⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107877 : Forces 14 118 13 [1,3,0,10,9,0,0,6,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step107878 : Forces 14 118 13 [1,3,12,10,9,0,0,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166853 : Forces 14 118 15 [1,3,0,10,9,12,0,6,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step166854 : Forces 14 118 15 [1,3,14,10,9,12,0,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step166855 : Forces 14 118 15 [1,3,0,10,9,12,14,6,11,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step166856 : Forces 14 118 15 [1,3,0,10,9,12,0,6,11,14,8,5,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step147283 : Forces 14 118 14 [1,3,0,10,9,12,0,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step166853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166854⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166855⟩, True.intro⟩, True.intro⟩, step166856⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107879 : Forces 14 118 13 [1,3,0,10,9,12,0,6,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147283
  decide +kernel

theorem step166857 : Forces 14 118 15 [1,3,0,10,9,0,12,6,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step166858 : Forces 14 118 15 [1,3,14,10,9,0,12,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step182768 : Forces 14 118 17 [1,3,0,10,9,14,12,6,11,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182769 : Forces 14 118 17 [1,3,16,10,9,14,12,6,11,0,8,5,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step182770 : Forces 14 118 17 [1,3,0,10,9,14,12,6,11,16,8,5,2] [] Required := by
  refine collision 6 9 9 12 29 ?_
  decide +kernel

theorem step176920 : Forces 14 118 16 [1,3,0,10,9,14,12,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step182768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182770⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166859 : Forces 14 118 15 [1,3,0,10,9,14,12,6,11,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176920
  decide +kernel

theorem step166860 : Forces 14 118 15 [1,3,0,10,9,0,12,6,11,14,8,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step147284 : Forces 14 118 14 [1,3,0,10,9,0,12,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step166857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166858⟩, True.intro⟩, True.intro⟩, step166859⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166860⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107880 : Forces 14 118 13 [1,3,0,10,9,0,12,6,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147284
  decide +kernel

theorem step107881 : Forces 14 118 13 [1,3,0,10,9,0,0,6,11,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x154c8314398834518828c2),(2,p 0x13447314318824418820c2),(2,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step62194 : Forces 14 118 12 [1,3,0,10,9,0,0,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step107877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107878⟩, True.intro⟩, True.intro⟩, step107879⟩, step107880⟩, True.intro⟩, True.intro⟩, step107881⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62195 : Forces 14 118 12 [1,3,0,10,9,0,0,6,0,11,8,5,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step32780 : Forces 14 118 11 [1,3,0,10,9,0,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step62190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62191⟩, True.intro⟩, True.intro⟩, step62192⟩, step62193⟩, True.intro⟩, step62194⟩, step62195⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62196 : Forces 14 118 12 [1,3,0,0,9,10,0,6,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e610728f34518828c2),(2,p 0x36a94941320e60e728d24418820c2),(2,p 0x154c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step62197 : Forces 14 118 12 [1,3,11,0,9,10,0,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step107882 : Forces 14 118 13 [1,3,0,11,9,10,0,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step107883 : Forces 14 118 13 [1,3,12,11,9,10,0,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166861 : Forces 14 118 15 [1,3,0,11,9,10,12,6,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step166862 : Forces 14 118 15 [1,3,14,11,9,10,12,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step166863 : Forces 14 118 15 [1,3,0,11,9,10,12,6,14,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step166864 : Forces 14 118 15 [1,3,0,11,9,10,12,6,0,14,8,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step147285 : Forces 14 118 14 [1,3,0,11,9,10,12,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step166861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166862⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166863⟩, step166864⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107884 : Forces 14 118 13 [1,3,0,11,9,10,12,6,0,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147285
  decide +kernel

theorem step166865 : Forces 14 118 15 [1,3,0,11,9,10,0,6,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step166866 : Forces 14 118 15 [1,3,14,11,9,10,0,6,12,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step166867 : Forces 14 118 15 [1,3,0,11,9,10,14,6,12,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step182771 : Forces 14 118 17 [1,3,0,11,9,10,0,6,12,14,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step182772 : Forces 14 118 17 [1,3,16,11,9,10,0,6,12,14,8,5,2] [] Required := by
  refine collision 2 4 9 12 27 ?_
  decide +kernel

theorem step182773 : Forces 14 118 17 [1,3,0,11,9,10,16,6,12,14,8,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step176921 : Forces 14 118 16 [1,3,0,11,9,10,0,6,12,14,8,5,2] [] Required := by
  refine splitGap ?_ step182771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182772⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182773⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166868 : Forces 14 118 15 [1,3,0,11,9,10,0,6,12,14,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176921
  decide +kernel

theorem step147286 : Forces 14 118 14 [1,3,0,11,9,10,0,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step166865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166866⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166867⟩, True.intro⟩, True.intro⟩, step166868⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107885 : Forces 14 118 13 [1,3,0,11,9,10,0,6,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147286
  decide +kernel

theorem step107886 : Forces 14 118 13 [1,3,0,11,9,10,0,6,0,12,8,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step62198 : Forces 14 118 12 [1,3,0,11,9,10,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step107882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107883⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107884⟩, True.intro⟩, step107885⟩, step107886⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107887 : Forces 14 118 13 [1,3,0,0,9,10,11,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb65a50292712930f34518828c2),(2,p 0x6d5292812938d24418820c2),(2,p 0x2a99294091c318818c2)] ?_
  decide +kernel

theorem step107888 : Forces 14 118 13 [1,3,12,0,9,10,11,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step107889 : Forces 14 118 13 [1,3,0,12,9,10,11,6,0,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step166869 : Forces 14 118 15 [1,3,0,0,9,10,11,6,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step166870 : Forces 14 118 15 [1,3,14,0,9,10,11,6,12,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step182774 : Forces 14 118 17 [1,3,0,14,9,10,11,6,12,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182775 : Forces 14 118 17 [1,3,16,14,9,10,11,6,12,0,8,5,2] [] Required := by
  refine collision 2 5 5 9 39 ?_
  decide +kernel

theorem step182776 : Forces 14 118 17 [1,3,0,14,9,10,11,6,12,16,8,5,2] [] Required := by
  refine collision 6 9 9 12 29 ?_
  decide +kernel

theorem step176922 : Forces 14 118 16 [1,3,0,14,9,10,11,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step182774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182775⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182776⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166871 : Forces 14 118 15 [1,3,0,14,9,10,11,6,12,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176922
  decide +kernel

theorem step166872 : Forces 14 118 15 [1,3,0,0,9,10,11,6,12,14,8,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step147287 : Forces 14 118 14 [1,3,0,0,9,10,11,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step166869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166870⟩, step166871⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166872⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107890 : Forces 14 118 13 [1,3,0,0,9,10,11,6,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147287
  decide +kernel

theorem step107891 : Forces 14 118 13 [1,3,0,0,9,10,11,6,0,12,8,5,2] [] Required := by
  refine collision 5 8 9 13 27 ?_
  decide +kernel

theorem step62199 : Forces 14 118 12 [1,3,0,0,9,10,11,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step107887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107888⟩, step107889⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107890⟩, step107891⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107892 : Forces 14 118 13 [1,3,0,0,9,10,0,6,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step107893 : Forces 14 118 13 [1,3,12,0,9,10,0,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166873 : Forces 14 118 15 [1,3,0,12,9,10,0,6,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step166874 : Forces 14 118 15 [1,3,14,12,9,10,0,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step166875 : Forces 14 118 15 [1,3,0,12,9,10,14,6,11,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step166876 : Forces 14 118 15 [1,3,0,12,9,10,0,6,11,14,8,5,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step147288 : Forces 14 118 14 [1,3,0,12,9,10,0,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step166873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166874⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166875⟩, True.intro⟩, True.intro⟩, step166876⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107894 : Forces 14 118 13 [1,3,0,12,9,10,0,6,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147288
  decide +kernel

theorem step166877 : Forces 14 118 15 [1,3,0,0,9,10,12,6,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step166878 : Forces 14 118 15 [1,3,14,0,9,10,12,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step182777 : Forces 14 118 17 [1,3,0,14,9,10,12,6,11,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182778 : Forces 14 118 17 [1,3,16,14,9,10,12,6,11,0,8,5,2] [] Required := by
  refine collision 2 5 5 9 39 ?_
  decide +kernel

theorem step182779 : Forces 14 118 17 [1,3,0,14,9,10,12,6,11,16,8,5,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step176923 : Forces 14 118 16 [1,3,0,14,9,10,12,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step182777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182778⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182779⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166879 : Forces 14 118 15 [1,3,0,14,9,10,12,6,11,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176923
  decide +kernel

theorem step166880 : Forces 14 118 15 [1,3,0,0,9,10,12,6,11,14,8,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step147289 : Forces 14 118 14 [1,3,0,0,9,10,12,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step166877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166878⟩, step166879⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166880⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107895 : Forces 14 118 13 [1,3,0,0,9,10,12,6,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147289
  decide +kernel

theorem step107896 : Forces 14 118 13 [1,3,0,0,9,10,0,6,11,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step62200 : Forces 14 118 12 [1,3,0,0,9,10,0,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step107892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107893⟩, step107894⟩, True.intro⟩, True.intro⟩, step107895⟩, True.intro⟩, True.intro⟩, step107896⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62201 : Forces 14 118 12 [1,3,0,0,9,10,0,6,0,11,8,5,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step32781 : Forces 14 118 11 [1,3,0,0,9,10,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step62196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62197⟩, step62198⟩, True.intro⟩, True.intro⟩, step62199⟩, True.intro⟩, step62200⟩, step62201⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62202 : Forces 14 118 12 [1,3,0,0,9,0,10,6,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step62203 : Forces 14 118 12 [1,3,11,0,9,0,10,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step107897 : Forces 14 118 13 [1,3,0,11,9,0,10,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step107898 : Forces 14 118 13 [1,3,12,11,9,0,10,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166881 : Forces 14 118 15 [1,3,0,11,9,12,10,6,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step166882 : Forces 14 118 15 [1,3,14,11,9,12,10,6,0,0,8,5,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step166883 : Forces 14 118 15 [1,3,0,11,9,12,10,6,14,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step166884 : Forces 14 118 15 [1,3,0,11,9,12,10,6,0,14,8,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step147290 : Forces 14 118 14 [1,3,0,11,9,12,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step166881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166882⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166883⟩, step166884⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107899 : Forces 14 118 13 [1,3,0,11,9,12,10,6,0,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147290
  decide +kernel

theorem step166885 : Forces 14 118 15 [1,3,0,11,9,0,10,6,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step166886 : Forces 14 118 15 [1,3,14,11,9,0,10,6,12,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step185598 : Forces 14 118 18 [1,3,0,11,9,14,10,6,12,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185599 : Forces 14 118 18 [1,3,17,11,9,14,10,6,12,0,8,5,2] [] Required := by
  refine collision 2 4 6 9 28 ?_
  decide +kernel

theorem step185600 : Forces 14 118 18 [1,3,0,11,9,14,10,6,12,17,8,5,2] [] Required := by
  refine collision 5 8 9 12 30 ?_
  decide +kernel

theorem step182780 : Forces 14 118 17 [1,3,0,11,9,14,10,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step185598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185599⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185600⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176924 : Forces 14 118 16 [1,3,0,11,9,14,10,6,12,0,8,5,2] [] Required := by
  refine advance 6 8 ?_ step182780
  decide +kernel

theorem step166887 : Forces 14 118 15 [1,3,0,11,9,14,10,6,12,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176924
  decide +kernel

theorem step166888 : Forces 14 118 15 [1,3,0,11,9,0,10,6,12,14,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step147291 : Forces 14 118 14 [1,3,0,11,9,0,10,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step166885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166886⟩, True.intro⟩, True.intro⟩, step166887⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166888⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107900 : Forces 14 118 13 [1,3,0,11,9,0,10,6,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147291
  decide +kernel

theorem step107901 : Forces 14 118 13 [1,3,0,11,9,0,10,6,0,12,8,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step62204 : Forces 14 118 12 [1,3,0,11,9,0,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step107897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107898⟩, True.intro⟩, True.intro⟩, step107899⟩, True.intro⟩, True.intro⟩, step107900⟩, step107901⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62205 : Forces 14 118 12 [1,3,0,0,9,11,10,6,0,0,8,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x2e992940b1c318818c2),(3334,p 0x5494a42108)] ?_
  decide +kernel

theorem step62206 : Forces 14 118 12 [1,3,0,0,9,0,10,6,11,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x529418c61218c6)] ?_
  decide +kernel

theorem step62207 : Forces 14 118 12 [1,3,0,0,9,0,10,6,0,11,8,5,2] [] Required := by
  refine priced 3 [(1,p 0x5494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step32782 : Forces 14 118 11 [1,3,0,0,9,0,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step62202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62203⟩, step62204⟩, True.intro⟩, step62205⟩, True.intro⟩, True.intro⟩, step62206⟩, step62207⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62208 : Forces 14 118 12 [1,3,0,0,9,0,0,6,10,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a990628f34518828c2),(2,p 0x36529229482688e628d24418820c2),(2,p 0x294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step62209 : Forces 14 118 12 [1,3,11,0,9,0,0,6,10,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step107902 : Forces 14 118 13 [1,3,0,11,9,0,0,6,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step107903 : Forces 14 118 13 [1,3,12,11,9,0,0,6,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166889 : Forces 14 118 15 [1,3,0,11,9,12,0,6,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step166890 : Forces 14 118 15 [1,3,14,11,9,12,0,6,10,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step166891 : Forces 14 118 15 [1,3,0,11,9,12,14,6,10,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step166892 : Forces 14 118 15 [1,3,0,11,9,12,0,6,10,14,8,5,2] [] Required := by
  refine collision 3 6 8 11 32 ?_
  decide +kernel

theorem step147292 : Forces 14 118 14 [1,3,0,11,9,12,0,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step166889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166890⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166891⟩, True.intro⟩, True.intro⟩, step166892⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107904 : Forces 14 118 13 [1,3,0,11,9,12,0,6,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147292
  decide +kernel

theorem step166893 : Forces 14 118 15 [1,3,0,11,9,0,12,6,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step166894 : Forces 14 118 15 [1,3,14,11,9,0,12,6,10,0,8,5,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step185601 : Forces 14 118 18 [1,3,0,11,9,14,12,6,10,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185602 : Forces 14 118 18 [1,3,17,11,9,14,12,6,10,0,8,5,2] [] Required := by
  refine collision 2 4 6 9 28 ?_
  decide +kernel

theorem step185603 : Forces 14 118 18 [1,3,0,11,9,14,12,6,10,17,8,5,2] [] Required := by
  refine collision 5 8 9 13 32 ?_
  decide +kernel

theorem step182781 : Forces 14 118 17 [1,3,0,11,9,14,12,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step185601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185602⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185603⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176925 : Forces 14 118 16 [1,3,0,11,9,14,12,6,10,0,8,5,2] [] Required := by
  refine advance 7 9 ?_ step182781
  decide +kernel

theorem step166895 : Forces 14 118 15 [1,3,0,11,9,14,12,6,10,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176925
  decide +kernel

theorem step166896 : Forces 14 118 15 [1,3,0,11,9,0,12,6,10,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step147293 : Forces 14 118 14 [1,3,0,11,9,0,12,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step166893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166894⟩, True.intro⟩, True.intro⟩, step166895⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166896⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107905 : Forces 14 118 13 [1,3,0,11,9,0,12,6,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147293
  decide +kernel

theorem step107906 : Forces 14 118 13 [1,3,0,11,9,0,0,6,10,12,8,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step62210 : Forces 14 118 12 [1,3,0,11,9,0,0,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step107902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107903⟩, True.intro⟩, True.intro⟩, step107904⟩, step107905⟩, True.intro⟩, True.intro⟩, step107906⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107907 : Forces 14 118 13 [1,3,0,0,9,11,0,6,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step107908 : Forces 14 118 13 [1,3,12,0,9,11,0,6,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166897 : Forces 14 118 15 [1,3,0,12,9,11,0,6,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step166898 : Forces 14 118 15 [1,3,14,12,9,11,0,6,10,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0xa52839ce)] ?_
  decide +kernel

theorem step166899 : Forces 14 118 15 [1,3,0,12,9,11,14,6,10,0,8,5,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step166900 : Forces 14 118 15 [1,3,0,12,9,11,0,6,10,14,8,5,2] [] Required := by
  refine collision 3 6 8 11 32 ?_
  decide +kernel

theorem step147294 : Forces 14 118 14 [1,3,0,12,9,11,0,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step166897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166898⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166899⟩, True.intro⟩, True.intro⟩, step166900⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107909 : Forces 14 118 13 [1,3,0,12,9,11,0,6,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147294
  decide +kernel

theorem step166901 : Forces 14 118 15 [1,3,0,0,9,11,12,6,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step166902 : Forces 14 118 15 [1,3,14,0,9,11,12,6,10,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step166903 : Forces 14 118 15 [1,3,0,14,9,11,12,6,10,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step166904 : Forces 14 118 15 [1,3,0,0,9,11,12,6,10,14,8,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step147295 : Forces 14 118 14 [1,3,0,0,9,11,12,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step166901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166902⟩, step166903⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166904⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107910 : Forces 14 118 13 [1,3,0,0,9,11,12,6,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147295
  decide +kernel

theorem step107911 : Forces 14 118 13 [1,3,0,0,9,11,0,6,10,12,8,5,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step62211 : Forces 14 118 12 [1,3,0,0,9,11,0,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step107907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107908⟩, step107909⟩, True.intro⟩, True.intro⟩, step107910⟩, True.intro⟩, True.intro⟩, step107911⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62212 : Forces 14 118 12 [1,3,0,0,9,0,11,6,10,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x529418c61218c6)] ?_
  decide +kernel

theorem step62213 : Forces 14 118 12 [1,3,0,0,9,0,0,6,10,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a990628f34518828c2),(2,p 0x2688e628d24418820c2),(2,p 0x2278c62891c318818c2)] ?_
  decide +kernel

theorem step32783 : Forces 14 118 11 [1,3,0,0,9,0,0,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step62208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62209⟩, step62210⟩, True.intro⟩, step62211⟩, step62212⟩, True.intro⟩, True.intro⟩, step62213⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32784 : Forces 14 118 11 [1,3,0,0,9,0,0,6,0,10,8,5,2] [] Required := by
  refine priced 3 [(1,p 0x1525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step17531 : Forces 14 118 10 [1,3,0,0,9,0,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step32778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32779⟩, step32780⟩, True.intro⟩, step32781⟩, step32782⟩, True.intro⟩, step32783⟩, step32784⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
