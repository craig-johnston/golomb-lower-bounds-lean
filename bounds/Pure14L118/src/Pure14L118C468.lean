import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32379 : Forces 14 118 11 [1,3,0,0,9,0,6,8,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step32380 : Forces 14 118 11 [1,3,10,0,9,0,6,8,0,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step60744 : Forces 14 118 12 [1,3,0,10,9,0,6,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step60745 : Forces 14 118 12 [1,3,11,10,9,0,6,8,0,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step104842 : Forces 14 118 13 [1,3,0,10,9,11,6,8,0,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step104843 : Forces 14 118 13 [1,3,12,10,9,11,6,8,0,0,0,5,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step104844 : Forces 14 118 13 [1,3,0,10,9,11,6,8,12,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step144784 : Forces 14 118 14 [1,3,0,10,9,11,6,8,0,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step144785 : Forces 14 118 14 [1,3,13,10,9,11,6,8,0,12,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step144786 : Forces 14 118 14 [1,3,0,10,9,11,6,8,13,12,0,5,2] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step144787 : Forces 14 118 14 [1,3,0,10,9,11,6,8,0,12,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step104845 : Forces 14 118 13 [1,3,0,10,9,11,6,8,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step144784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144785⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144786⟩, True.intro⟩, step144787⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104846 : Forces 14 118 13 [1,3,0,10,9,11,6,8,0,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step60746 : Forces 14 118 12 [1,3,0,10,9,11,6,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step104842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104843⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104844⟩, step104845⟩, step104846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60747 : Forces 14 118 12 [1,3,0,10,9,0,6,8,11,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step104847 : Forces 14 118 13 [1,3,0,10,9,0,6,8,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step104848 : Forces 14 118 13 [1,3,12,10,9,0,6,8,0,11,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step144788 : Forces 14 118 14 [1,3,0,10,9,12,6,8,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step144789 : Forces 14 118 14 [1,3,13,10,9,12,6,8,0,11,0,5,2] [] Required := by
  refine collision 1 4 5 8 26 ?_
  decide +kernel

theorem step144790 : Forces 14 118 14 [1,3,0,10,9,12,6,8,13,11,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step144791 : Forces 14 118 14 [1,3,0,10,9,12,6,8,0,11,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step104849 : Forces 14 118 13 [1,3,0,10,9,12,6,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step144788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144790⟩, True.intro⟩, step144791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144792 : Forces 14 118 14 [1,3,0,10,9,0,6,8,12,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step144793 : Forces 14 118 14 [1,3,13,10,9,0,6,8,12,11,0,5,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step144794 : Forces 14 118 14 [1,3,0,10,9,13,6,8,12,11,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step144795 : Forces 14 118 14 [1,3,0,10,9,0,6,8,12,11,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step104850 : Forces 14 118 13 [1,3,0,10,9,0,6,8,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step144792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144793⟩, True.intro⟩, True.intro⟩, step144794⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144795⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104851 : Forces 14 118 13 [1,3,0,10,9,0,6,8,0,11,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step60748 : Forces 14 118 12 [1,3,0,10,9,0,6,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step104847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104848⟩, True.intro⟩, True.intro⟩, step104849⟩, True.intro⟩, True.intro⟩, step104850⟩, True.intro⟩, step104851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104852 : Forces 14 118 13 [1,3,0,10,9,0,6,8,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step104853 : Forces 14 118 13 [1,3,12,10,9,0,6,8,0,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step104854 : Forces 14 118 13 [1,3,0,10,9,12,6,8,0,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step144796 : Forces 14 118 14 [1,3,0,10,9,0,6,8,12,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step144797 : Forces 14 118 14 [1,3,13,10,9,0,6,8,12,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step144798 : Forces 14 118 14 [1,3,0,10,9,13,6,8,12,0,11,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step144799 : Forces 14 118 14 [1,3,0,10,9,0,6,8,12,13,11,5,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step104855 : Forces 14 118 13 [1,3,0,10,9,0,6,8,12,0,11,5,2] [] Required := by
  refine splitGap ?_ step144796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144797⟩, True.intro⟩, True.intro⟩, step144798⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144799⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144800 : Forces 14 118 14 [1,3,0,10,9,0,6,8,0,12,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step144801 : Forces 14 118 14 [1,3,13,10,9,0,6,8,0,12,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step144802 : Forces 14 118 14 [1,3,0,10,9,13,6,8,0,12,11,5,2] [] Required := by
  refine collision 4 7 9 12 28 ?_
  decide +kernel

theorem step144803 : Forces 14 118 14 [1,3,0,10,9,0,6,8,13,12,11,5,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step104856 : Forces 14 118 13 [1,3,0,10,9,0,6,8,0,12,11,5,2] [] Required := by
  refine splitGap ?_ step144800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144801⟩, True.intro⟩, True.intro⟩, step144802⟩, True.intro⟩, True.intro⟩, step144803⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60749 : Forces 14 118 12 [1,3,0,10,9,0,6,8,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step104852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104853⟩, True.intro⟩, True.intro⟩, step104854⟩, True.intro⟩, True.intro⟩, step104855⟩, step104856⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32381 : Forces 14 118 11 [1,3,0,10,9,0,6,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step60744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60745⟩, True.intro⟩, True.intro⟩, step60746⟩, True.intro⟩, True.intro⟩, step60747⟩, step60748⟩, step60749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60750 : Forces 14 118 12 [1,3,0,0,9,10,6,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36db65a50292712930f34518828c2),(2,p 0x1b6d5292812938d24418820c2),(2,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step60751 : Forces 14 118 12 [1,3,11,0,9,10,6,8,0,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step104857 : Forces 14 118 13 [1,3,0,11,9,10,6,8,0,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step104858 : Forces 14 118 13 [1,3,12,11,9,10,6,8,0,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step104859 : Forces 14 118 13 [1,3,0,11,9,10,6,8,12,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step144804 : Forces 14 118 14 [1,3,0,11,9,10,6,8,0,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step144805 : Forces 14 118 14 [1,3,13,11,9,10,6,8,0,12,0,5,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step144806 : Forces 14 118 14 [1,3,0,11,9,10,6,8,13,12,0,5,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step144807 : Forces 14 118 14 [1,3,0,11,9,10,6,8,0,12,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step104860 : Forces 14 118 13 [1,3,0,11,9,10,6,8,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step144804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144805⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144806⟩, True.intro⟩, step144807⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104861 : Forces 14 118 13 [1,3,0,11,9,10,6,8,0,0,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step60752 : Forces 14 118 12 [1,3,0,11,9,10,6,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step104857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104858⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104859⟩, step104860⟩, step104861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60753 : Forces 14 118 12 [1,3,0,0,9,10,6,8,11,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step104862 : Forces 14 118 13 [1,3,0,0,9,10,6,8,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step104863 : Forces 14 118 13 [1,3,12,0,9,10,6,8,0,11,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step144808 : Forces 14 118 14 [1,3,0,12,9,10,6,8,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step144809 : Forces 14 118 14 [1,3,13,12,9,10,6,8,0,11,0,5,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step144810 : Forces 14 118 14 [1,3,0,12,9,10,6,8,13,11,0,5,2] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step144811 : Forces 14 118 14 [1,3,0,12,9,10,6,8,0,11,13,5,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step104864 : Forces 14 118 13 [1,3,0,12,9,10,6,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step144808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144809⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144810⟩, True.intro⟩, step144811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144812 : Forces 14 118 14 [1,3,0,0,9,10,6,8,12,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step144813 : Forces 14 118 14 [1,3,13,0,9,10,6,8,12,11,0,5,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step144814 : Forces 14 118 14 [1,3,0,13,9,10,6,8,12,11,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step144815 : Forces 14 118 14 [1,3,0,0,9,10,6,8,12,11,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step104865 : Forces 14 118 13 [1,3,0,0,9,10,6,8,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step144812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144813⟩, step144814⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144815⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104866 : Forces 14 118 13 [1,3,0,0,9,10,6,8,0,11,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step60754 : Forces 14 118 12 [1,3,0,0,9,10,6,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step104862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104863⟩, step104864⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104865⟩, True.intro⟩, step104866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60755 : Forces 14 118 12 [1,3,0,0,9,10,6,8,0,0,11,5,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step32382 : Forces 14 118 11 [1,3,0,0,9,10,6,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step60750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60751⟩, step60752⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60753⟩, step60754⟩, step60755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60756 : Forces 14 118 12 [1,3,0,0,9,0,6,8,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step60757 : Forces 14 118 12 [1,3,11,0,9,0,6,8,10,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step104867 : Forces 14 118 13 [1,3,0,11,9,0,6,8,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step104868 : Forces 14 118 13 [1,3,12,11,9,0,6,8,10,0,0,5,2] [] Required := by
  refine priced 10000 [(333,p 0x36d96a48a520528e4c83143988),(667,p 0x36d96a48a520528e4473143188),(1000,p 0x6d529491e318a)] ?_
  decide +kernel

theorem step104869 : Forces 14 118 13 [1,3,0,11,9,12,6,8,10,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step144816 : Forces 14 118 14 [1,3,0,11,9,0,6,8,10,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step144817 : Forces 14 118 14 [1,3,13,11,9,0,6,8,10,12,0,5,2] [] Required := by
  refine collision 1 5 6 10 36 ?_
  decide +kernel

theorem step144818 : Forces 14 118 14 [1,3,0,11,9,13,6,8,10,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step144819 : Forces 14 118 14 [1,3,0,11,9,0,6,8,10,12,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step104870 : Forces 14 118 13 [1,3,0,11,9,0,6,8,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step144816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144817⟩, True.intro⟩, True.intro⟩, step144818⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144820 : Forces 14 118 14 [1,3,0,11,9,0,6,8,10,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step144821 : Forces 14 118 14 [1,3,13,11,9,0,6,8,10,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step144822 : Forces 14 118 14 [1,3,0,11,9,13,6,8,10,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step144823 : Forces 14 118 14 [1,3,0,11,9,0,6,8,10,13,12,5,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step104871 : Forces 14 118 13 [1,3,0,11,9,0,6,8,10,0,12,5,2] [] Required := by
  refine splitGap ?_ step144820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144821⟩, True.intro⟩, True.intro⟩, step144822⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144823⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60758 : Forces 14 118 12 [1,3,0,11,9,0,6,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step104867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104868⟩, True.intro⟩, True.intro⟩, step104869⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104870⟩, step104871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104872 : Forces 14 118 13 [1,3,0,0,9,11,6,8,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step104873 : Forces 14 118 13 [1,3,12,0,9,11,6,8,10,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ca5282108)] ?_
  decide +kernel

theorem step144824 : Forces 14 118 14 [1,3,0,12,9,11,6,8,10,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step144825 : Forces 14 118 14 [1,3,13,12,9,11,6,8,10,0,0,5,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step144826 : Forces 14 118 14 [1,3,0,12,9,11,6,8,10,13,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step144827 : Forces 14 118 14 [1,3,0,12,9,11,6,8,10,0,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step104874 : Forces 14 118 13 [1,3,0,12,9,11,6,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step144824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144825⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144826⟩, step144827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144828 : Forces 14 118 14 [1,3,0,0,9,11,6,8,10,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step144829 : Forces 14 118 14 [1,3,13,0,9,11,6,8,10,12,0,5,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step144830 : Forces 14 118 14 [1,3,0,13,9,11,6,8,10,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step144831 : Forces 14 118 14 [1,3,0,0,9,11,6,8,10,12,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step104875 : Forces 14 118 13 [1,3,0,0,9,11,6,8,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step144828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144829⟩, step144830⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104876 : Forces 14 118 13 [1,3,0,0,9,11,6,8,10,0,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step60759 : Forces 14 118 12 [1,3,0,0,9,11,6,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step104872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104873⟩, step104874⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104875⟩, step104876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104877 : Forces 14 118 13 [1,3,0,0,9,0,6,8,10,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step144832 : Forces 14 118 14 [1,3,12,0,9,0,6,8,10,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step144833 : Forces 14 118 14 [1,3,12,13,9,0,6,8,10,11,0,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step185546 : Forces 14 118 18 [1,3,12,0,9,13,6,8,10,11,0,5,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185547 : Forces 14 118 18 [1,3,12,17,9,13,6,8,10,11,0,5,2] [] Required := by
  refine collision 2 4 7 10 29 ?_
  decide +kernel

theorem step185548 : Forces 14 118 18 [1,3,12,0,9,13,6,8,10,11,17,5,2] [] Required := by
  refine collision 6 9 10 13 24 ?_
  decide +kernel

theorem step182501 : Forces 14 118 17 [1,3,12,0,9,13,6,8,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step185546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185547⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176573 : Forces 14 118 16 [1,3,12,0,9,13,6,8,10,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step182501
  decide +kernel

theorem step166304 : Forces 14 118 15 [1,3,12,0,9,13,6,8,10,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step176573
  decide +kernel

theorem step144834 : Forces 14 118 14 [1,3,12,0,9,13,6,8,10,11,0,5,2] [] Required := by
  refine advance 6 8 ?_ step166304
  decide +kernel

theorem step144835 : Forces 14 118 14 [1,3,12,0,9,0,6,8,10,11,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step104878 : Forces 14 118 13 [1,3,12,0,9,0,6,8,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step144832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144833⟩, True.intro⟩, step144834⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104879 : Forces 14 118 13 [1,3,0,12,9,0,6,8,10,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step104880 : Forces 14 118 13 [1,3,0,0,9,12,6,8,10,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step104881 : Forces 14 118 13 [1,3,0,0,9,0,6,8,10,11,12,5,2] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step60760 : Forces 14 118 12 [1,3,0,0,9,0,6,8,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step104877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104878⟩, step104879⟩, True.intro⟩, step104880⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60761 : Forces 14 118 12 [1,3,0,0,9,0,6,8,10,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step32383 : Forces 14 118 11 [1,3,0,0,9,0,6,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step60756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60757⟩, step60758⟩, True.intro⟩, step60759⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60760⟩, step60761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60762 : Forces 14 118 12 [1,3,0,0,9,0,6,8,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step60763 : Forces 14 118 12 [1,3,11,0,9,0,6,8,0,10,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step104882 : Forces 14 118 13 [1,3,0,11,9,0,6,8,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step104883 : Forces 14 118 13 [1,3,12,11,9,0,6,8,0,10,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step144836 : Forces 14 118 14 [1,3,0,11,9,12,6,8,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step144837 : Forces 14 118 14 [1,3,13,11,9,12,6,8,0,10,0,5,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step144838 : Forces 14 118 14 [1,3,0,11,9,12,6,8,13,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step144839 : Forces 14 118 14 [1,3,0,11,9,12,6,8,0,10,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step104884 : Forces 14 118 13 [1,3,0,11,9,12,6,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step144836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144837⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144838⟩, True.intro⟩, step144839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104885 : Forces 14 118 13 [1,3,0,11,9,0,6,8,12,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step144840 : Forces 14 118 14 [1,3,0,11,9,0,6,8,0,10,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step144841 : Forces 14 118 14 [1,3,13,11,9,0,6,8,0,10,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step144842 : Forces 14 118 14 [1,3,0,11,9,13,6,8,0,10,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step144843 : Forces 14 118 14 [1,3,0,11,9,0,6,8,13,10,12,5,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step104886 : Forces 14 118 13 [1,3,0,11,9,0,6,8,0,10,12,5,2] [] Required := by
  refine splitGap ?_ step144840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144841⟩, True.intro⟩, True.intro⟩, step144842⟩, True.intro⟩, True.intro⟩, step144843⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60764 : Forces 14 118 12 [1,3,0,11,9,0,6,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step104882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104883⟩, True.intro⟩, True.intro⟩, step104884⟩, True.intro⟩, True.intro⟩, step104885⟩, True.intro⟩, step104886⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104887 : Forces 14 118 13 [1,3,0,0,9,11,6,8,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step144844 : Forces 14 118 14 [1,3,12,0,9,11,6,8,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step144845 : Forces 14 118 14 [1,3,12,13,9,11,6,8,0,10,0,5,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step186562 : Forces 14 118 19 [1,3,12,0,9,11,6,8,13,10,0,5,2] [18] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186563 : Forces 14 118 19 [1,3,12,18,9,11,6,8,13,10,0,5,2] [] Required := by
  refine collision 3 5 6 9 27 ?_
  decide +kernel

theorem step186564 : Forces 14 118 19 [1,3,12,0,9,11,6,8,13,10,18,5,2] [] Required := by
  refine collision 5 8 10 13 25 ?_
  decide +kernel

theorem step185549 : Forces 14 118 18 [1,3,12,0,9,11,6,8,13,10,0,5,2] [] Required := by
  refine splitGap ?_ step186562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186563⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step182502 : Forces 14 118 17 [1,3,12,0,9,11,6,8,13,10,0,5,2] [] Required := by
  refine advance 5 7 ?_ step185549
  decide +kernel

theorem step176574 : Forces 14 118 16 [1,3,12,0,9,11,6,8,13,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step182502
  decide +kernel

theorem step166305 : Forces 14 118 15 [1,3,12,0,9,11,6,8,13,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step176574
  decide +kernel

theorem step144846 : Forces 14 118 14 [1,3,12,0,9,11,6,8,13,10,0,5,2] [] Required := by
  refine advance 6 8 ?_ step166305
  decide +kernel

theorem step144847 : Forces 14 118 14 [1,3,12,0,9,11,6,8,0,10,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step104888 : Forces 14 118 13 [1,3,12,0,9,11,6,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step144844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144845⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144846⟩, True.intro⟩, step144847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144848 : Forces 14 118 14 [1,3,0,12,9,11,6,8,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step144849 : Forces 14 118 14 [1,3,13,12,9,11,6,8,0,10,0,5,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step144850 : Forces 14 118 14 [1,3,0,12,9,11,6,8,13,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step144851 : Forces 14 118 14 [1,3,0,12,9,11,6,8,0,10,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step104889 : Forces 14 118 13 [1,3,0,12,9,11,6,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step144848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144849⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144850⟩, True.intro⟩, step144851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104890 : Forces 14 118 13 [1,3,0,0,9,11,6,8,12,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step104891 : Forces 14 118 13 [1,3,0,0,9,11,6,8,0,10,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step60765 : Forces 14 118 12 [1,3,0,0,9,11,6,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step104887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104888⟩, step104889⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104890⟩, True.intro⟩, step104891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104892 : Forces 14 118 13 [1,3,0,0,9,0,6,8,11,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step144852 : Forces 14 118 14 [1,3,12,0,9,0,6,8,11,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step144853 : Forces 14 118 14 [1,3,12,13,9,0,6,8,11,10,0,5,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step144854 : Forces 14 118 14 [1,3,12,0,9,13,6,8,11,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step144855 : Forces 14 118 14 [1,3,12,0,9,0,6,8,11,10,13,5,2] [] Required := by
  refine priced 10003 [(1053,p 0x4c831468a41852082902),(526,p 0x3c63142108)] ?_
  decide +kernel

theorem step104893 : Forces 14 118 13 [1,3,12,0,9,0,6,8,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step144852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step144853⟩, True.intro⟩, step144854⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104894 : Forces 14 118 13 [1,3,0,12,9,0,6,8,11,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step104895 : Forces 14 118 13 [1,3,0,0,9,12,6,8,11,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step104896 : Forces 14 118 13 [1,3,0,0,9,0,6,8,11,10,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step60766 : Forces 14 118 12 [1,3,0,0,9,0,6,8,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step104892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104893⟩, step104894⟩, True.intro⟩, step104895⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104896⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104897 : Forces 14 118 13 [1,3,0,0,9,0,6,8,0,10,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step104898 : Forces 14 118 13 [1,3,12,0,9,0,6,8,0,10,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step104899 : Forces 14 118 13 [1,3,0,12,9,0,6,8,0,10,11,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step104900 : Forces 14 118 13 [1,3,0,0,9,12,6,8,0,10,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step104901 : Forces 14 118 13 [1,3,0,0,9,0,6,8,12,10,11,5,2] [] Required := by
  refine collision 6 9 9 12 26 ?_
  decide +kernel

theorem step60767 : Forces 14 118 12 [1,3,0,0,9,0,6,8,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step104897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104898⟩, step104899⟩, True.intro⟩, step104900⟩, True.intro⟩, True.intro⟩, step104901⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32384 : Forces 14 118 11 [1,3,0,0,9,0,6,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step60762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60763⟩, step60764⟩, True.intro⟩, step60765⟩, True.intro⟩, True.intro⟩, step60766⟩, True.intro⟩, step60767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60768 : Forces 14 118 12 [1,3,0,0,9,0,6,8,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step60769 : Forces 14 118 12 [1,3,11,0,9,0,6,8,0,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step104902 : Forces 14 118 13 [1,3,0,11,9,0,6,8,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step104903 : Forces 14 118 13 [1,3,12,11,9,0,6,8,0,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step144856 : Forces 14 118 14 [1,3,0,11,9,12,6,8,0,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step144857 : Forces 14 118 14 [1,3,13,11,9,12,6,8,0,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step144858 : Forces 14 118 14 [1,3,0,11,9,12,6,8,13,0,10,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step182503 : Forces 14 118 17 [1,3,0,11,9,12,6,8,0,13,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step182504 : Forces 14 118 17 [1,3,16,11,9,12,6,8,0,13,10,5,2] [] Required := by
  refine collision 1 4 9 13 30 ?_
  decide +kernel

theorem step182505 : Forces 14 118 17 [1,3,0,11,9,12,6,8,16,13,10,5,2] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step176575 : Forces 14 118 16 [1,3,0,11,9,12,6,8,0,13,10,5,2] [] Required := by
  refine splitGap ?_ step182503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182504⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182505⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166306 : Forces 14 118 15 [1,3,0,11,9,12,6,8,0,13,10,5,2] [] Required := by
  refine advance 10 12 ?_ step176575
  decide +kernel

theorem step144859 : Forces 14 118 14 [1,3,0,11,9,12,6,8,0,13,10,5,2] [] Required := by
  refine advance 6 8 ?_ step166306
  decide +kernel

theorem step104904 : Forces 14 118 13 [1,3,0,11,9,12,6,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step144856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144857⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144858⟩, step144859⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104905 : Forces 14 118 13 [1,3,0,11,9,0,6,8,12,0,10,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step144860 : Forces 14 118 14 [1,3,0,11,9,0,6,8,0,12,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step144861 : Forces 14 118 14 [1,3,13,11,9,0,6,8,0,12,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step144862 : Forces 14 118 14 [1,3,0,11,9,13,6,8,0,12,10,5,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step144863 : Forces 14 118 14 [1,3,0,11,9,0,6,8,13,12,10,5,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step104906 : Forces 14 118 13 [1,3,0,11,9,0,6,8,0,12,10,5,2] [] Required := by
  refine splitGap ?_ step144860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144861⟩, True.intro⟩, True.intro⟩, step144862⟩, True.intro⟩, True.intro⟩, step144863⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60770 : Forces 14 118 12 [1,3,0,11,9,0,6,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step104902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104903⟩, True.intro⟩, True.intro⟩, step104904⟩, True.intro⟩, True.intro⟩, step104905⟩, step104906⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60771 : Forces 14 118 12 [1,3,0,0,9,11,6,8,0,0,10,5,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step104907 : Forces 14 118 13 [1,3,0,0,9,0,6,8,11,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step104908 : Forces 14 118 13 [1,3,12,0,9,0,6,8,11,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step144864 : Forces 14 118 14 [1,3,0,12,9,0,6,8,11,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step144865 : Forces 14 118 14 [1,3,13,12,9,0,6,8,11,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step144866 : Forces 14 118 14 [1,3,0,12,9,13,6,8,11,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step144867 : Forces 14 118 14 [1,3,0,12,9,0,6,8,11,13,10,5,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step104909 : Forces 14 118 13 [1,3,0,12,9,0,6,8,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step144864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144865⟩, True.intro⟩, True.intro⟩, step144866⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144867⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104910 : Forces 14 118 13 [1,3,0,0,9,12,6,8,11,0,10,5,2] [] Required := by
  refine priced 3 [(1,p 0xb94a48b1c318818c2)] ?_
  decide +kernel

theorem step104911 : Forces 14 118 13 [1,3,0,0,9,0,6,8,11,12,10,5,2] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step60772 : Forces 14 118 12 [1,3,0,0,9,0,6,8,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step104907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104908⟩, step104909⟩, True.intro⟩, step104910⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104911⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104912 : Forces 14 118 13 [1,3,0,0,9,0,6,8,0,11,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step104913 : Forces 14 118 13 [1,3,12,0,9,0,6,8,0,11,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step104914 : Forces 14 118 13 [1,3,0,12,9,0,6,8,0,11,10,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step104915 : Forces 14 118 13 [1,3,0,0,9,12,6,8,0,11,10,5,2] [] Required := by
  refine collision 5 8 9 12 26 ?_
  decide +kernel

theorem step104916 : Forces 14 118 13 [1,3,0,0,9,0,6,8,12,11,10,5,2] [] Required := by
  refine collision 6 9 9 12 26 ?_
  decide +kernel

theorem step60773 : Forces 14 118 12 [1,3,0,0,9,0,6,8,0,11,10,5,2] [] Required := by
  refine splitGap ?_ step104912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104913⟩, step104914⟩, True.intro⟩, step104915⟩, True.intro⟩, True.intro⟩, step104916⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32385 : Forces 14 118 11 [1,3,0,0,9,0,6,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step60768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60769⟩, step60770⟩, True.intro⟩, step60771⟩, True.intro⟩, True.intro⟩, step60772⟩, step60773⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17451 : Forces 14 118 10 [1,3,0,0,9,0,6,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step32379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32380⟩, step32381⟩, True.intro⟩, step32382⟩, True.intro⟩, True.intro⟩, step32383⟩, step32384⟩, step32385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32386 : Forces 14 118 11 [1,3,0,0,0,9,6,8,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c44f34518828c2),(2,p 0x6db54a4a04a4e3cd24418820c2),(2,p 0x36aa64a503491c318818c2)] ?_
  decide +kernel

theorem step32387 : Forces 14 118 11 [1,3,10,0,0,9,6,8,0,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step60774 : Forces 14 118 12 [1,3,0,10,0,9,6,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step60775 : Forces 14 118 12 [1,3,11,10,0,9,6,8,0,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step60776 : Forces 14 118 12 [1,3,0,10,11,9,6,8,0,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0xdb6b94940949c4a4c2c418820c2),(1,p 0xdb6a94940949c4a4c24418820c2)] ?_
  decide +kernel

theorem step104917 : Forces 14 118 13 [1,3,0,10,0,9,6,8,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step104918 : Forces 14 118 13 [1,3,12,10,0,9,6,8,11,0,0,5,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step104919 : Forces 14 118 13 [1,3,0,10,12,9,6,8,11,0,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x1b6ca524529024418820c2)] ?_
  decide +kernel

theorem step104920 : Forces 14 118 13 [1,3,0,10,0,9,6,8,11,12,0,5,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step104921 : Forces 14 118 13 [1,3,0,10,0,9,6,8,11,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step60777 : Forces 14 118 12 [1,3,0,10,0,9,6,8,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step104917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104918⟩, True.intro⟩, step104919⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104920⟩, step104921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104922 : Forces 14 118 13 [1,3,0,10,0,9,6,8,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step104923 : Forces 14 118 13 [1,3,12,10,0,9,6,8,0,11,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step104924 : Forces 14 118 13 [1,3,0,10,12,9,6,8,0,11,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940949c4a4c24418820c2)] ?_
  decide +kernel

theorem step104925 : Forces 14 118 13 [1,3,0,10,0,9,6,8,12,11,0,5,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step104926 : Forces 14 118 13 [1,3,0,10,0,9,6,8,0,11,12,5,2] [] Required := by
  refine collision 5 8 9 11 23 ?_
  decide +kernel

theorem step60778 : Forces 14 118 12 [1,3,0,10,0,9,6,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step104922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104923⟩, True.intro⟩, step104924⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104925⟩, True.intro⟩, step104926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104927 : Forces 14 118 13 [1,3,0,10,0,9,6,8,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step104928 : Forces 14 118 13 [1,3,12,10,0,9,6,8,0,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step104929 : Forces 14 118 13 [1,3,0,10,12,9,6,8,0,0,11,5,2] [] Required := by
  refine priced 6 [(1,p 0x36a94940949c4a4c24418820c2)] ?_
  decide +kernel

theorem step144868 : Forces 14 118 14 [1,3,0,10,0,9,6,8,12,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step144869 : Forces 14 118 14 [1,3,13,10,0,9,6,8,12,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step144870 : Forces 14 118 14 [1,3,0,10,13,9,6,8,12,0,11,5,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step144871 : Forces 14 118 14 [1,3,0,10,0,9,6,8,12,13,11,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step104930 : Forces 14 118 13 [1,3,0,10,0,9,6,8,12,0,11,5,2] [] Required := by
  refine splitGap ?_ step144868 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144869⟩, True.intro⟩, step144870⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144871⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104931 : Forces 14 118 13 [1,3,0,10,0,9,6,8,0,12,11,5,2] [] Required := by
  refine collision 5 8 9 11 23 ?_
  decide +kernel

theorem step60779 : Forces 14 118 12 [1,3,0,10,0,9,6,8,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step104927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104928⟩, True.intro⟩, step104929⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104930⟩, step104931⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32388 : Forces 14 118 11 [1,3,0,10,0,9,6,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step60774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60775⟩, True.intro⟩, step60776⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60777⟩, step60778⟩, step60779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60780 : Forces 14 118 12 [1,3,0,0,10,9,6,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36db65a50292712930f34518828c2),(2,p 0x1b6d5292812938d24418820c2),(2,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step60781 : Forces 14 118 12 [1,3,11,0,10,9,6,8,0,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step60782 : Forces 14 118 12 [1,3,0,11,10,9,6,8,0,0,0,5,2] [] Required := by
  refine priced 13 [(1,p 0xdb6b94940949c4a4c2c418820c2),(1,p 0xdb6a94940949c4a4c24418820c2)] ?_
  decide +kernel

theorem step60783 : Forces 14 118 12 [1,3,0,0,10,9,6,8,11,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step104932 : Forces 14 118 13 [1,3,0,0,10,9,6,8,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step104933 : Forces 14 118 13 [1,3,12,0,10,9,6,8,0,11,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step104934 : Forces 14 118 13 [1,3,0,12,10,9,6,8,0,11,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8a94940949c4a4c24418820c2)] ?_
  decide +kernel

theorem step104935 : Forces 14 118 13 [1,3,0,0,10,9,6,8,12,11,0,5,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step104936 : Forces 14 118 13 [1,3,0,0,10,9,6,8,0,11,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step60784 : Forces 14 118 12 [1,3,0,0,10,9,6,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step104932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104933⟩, step104934⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104935⟩, True.intro⟩, step104936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60785 : Forces 14 118 12 [1,3,0,0,10,9,6,8,0,0,11,5,2] [] Required := by
  refine priced 10000 [(3333,p 0x2e992940b1c318818c2),(3334,p 0x5494a42108)] ?_
  decide +kernel

theorem step32389 : Forces 14 118 11 [1,3,0,0,10,9,6,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step60780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60781⟩, step60782⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60783⟩, step60784⟩, step60785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60786 : Forces 14 118 12 [1,3,0,0,0,9,6,8,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e44f34518828c2),(2,p 0x1b6ca52452903cd24418820c2),(2,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step60787 : Forces 14 118 12 [1,3,11,0,0,9,6,8,10,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step104937 : Forces 14 118 13 [1,3,0,11,0,9,6,8,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step104938 : Forces 14 118 13 [1,3,12,11,0,9,6,8,10,0,0,5,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step104939 : Forces 14 118 13 [1,3,0,11,12,9,6,8,10,0,0,5,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step104940 : Forces 14 118 13 [1,3,0,11,0,9,6,8,10,12,0,5,2] [] Required := by
  refine priced 25 [(1,p 0x366ad42d692239482c418820c2),(1,p 0x1b356a22394824418820c2),(2,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step144872 : Forces 14 118 14 [1,3,0,11,0,9,6,8,10,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step144873 : Forces 14 118 14 [1,3,13,11,0,9,6,8,10,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step144874 : Forces 14 118 14 [1,3,0,11,13,9,6,8,10,0,12,5,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step144875 : Forces 14 118 14 [1,3,0,11,0,9,6,8,10,13,12,5,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step104941 : Forces 14 118 13 [1,3,0,11,0,9,6,8,10,0,12,5,2] [] Required := by
  refine splitGap ?_ step144872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144873⟩, True.intro⟩, step144874⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144875⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60788 : Forces 14 118 12 [1,3,0,11,0,9,6,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step104937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104938⟩, True.intro⟩, step104939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104940⟩, step104941⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60789 : Forces 14 118 12 [1,3,0,0,11,9,6,8,10,0,0,5,2] [] Required := by
  refine priced 5003 [(165,p 0x36d9aa48d5206a8e2d4614a2933c718838c2),(55,p 0x1b6cd5245a90294714a3113c618830c2),(604,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step60790 : Forces 14 118 12 [1,3,0,0,0,9,6,8,10,11,0,5,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a85ad244d24418820c2),(834,p 0x3662d444d24418820c2)] ?_
  decide +kernel

theorem step60791 : Forces 14 118 12 [1,3,0,0,0,9,6,8,10,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step32390 : Forces 14 118 11 [1,3,0,0,0,9,6,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step60786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60787⟩, step60788⟩, step60789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60790⟩, step60791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60792 : Forces 14 118 12 [1,3,0,0,0,9,6,8,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c44f34518828c2),(2,p 0x366ad454a4a04a4e3cd24418820c2),(2,p 0x356b264a503491c318818c2)] ?_
  decide +kernel

theorem step60793 : Forces 14 118 12 [1,3,11,0,0,9,6,8,0,10,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step104942 : Forces 14 118 13 [1,3,0,11,0,9,6,8,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step104943 : Forces 14 118 13 [1,3,12,11,0,9,6,8,0,10,0,5,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step104944 : Forces 14 118 13 [1,3,0,11,12,9,6,8,0,10,0,5,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step104945 : Forces 14 118 13 [1,3,0,11,0,9,6,8,12,10,0,5,2] [] Required := by
  refine priced 25 [(1,p 0x366ad42d692239482c418820c2),(1,p 0x1b356a22394824418820c2),(2,p 0x1b356a1e314824418820c2)] ?_
  decide +kernel

theorem step104946 : Forces 14 118 13 [1,3,0,11,0,9,6,8,0,10,12,5,2] [] Required := by
  refine priced 10003 [(556,p 0x5ca4a0524e252622394824418820c2),(555,p 0x2a5250252722314824418820c2),(556,p 0x2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step60794 : Forces 14 118 12 [1,3,0,11,0,9,6,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step104942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104943⟩, True.intro⟩, step104944⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104945⟩, True.intro⟩, step104946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104947 : Forces 14 118 13 [1,3,0,0,11,9,6,8,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step104948 : Forces 14 118 13 [1,3,12,0,11,9,6,8,0,10,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step104949 : Forces 14 118 13 [1,3,0,12,11,9,6,8,0,10,0,5,2] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step104950 : Forces 14 118 13 [1,3,0,0,11,9,6,8,12,10,0,5,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step104951 : Forces 14 118 13 [1,3,0,0,11,9,6,8,0,10,12,5,2] [] Required := by
  refine priced 4 [(1,p 0x15252812938d24318818c2)] ?_
  decide +kernel

theorem step60795 : Forces 14 118 12 [1,3,0,0,11,9,6,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step104947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104948⟩, step104949⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104950⟩, True.intro⟩, step104951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60796 : Forces 14 118 12 [1,3,0,0,0,9,6,8,11,10,0,5,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a85ad244d24418820c2),(834,p 0x3662d444d24418820c2)] ?_
  decide +kernel

theorem step60797 : Forces 14 118 12 [1,3,0,0,0,9,6,8,0,10,11,5,2] [] Required := by
  refine priced 10000 [(667,p 0xb94940949c4a4c44d24418820c2),(666,p 0x54a4a04a4e3cd24418820c2),(667,p 0x2a4a503cb1c318818c2)] ?_
  decide +kernel

theorem step32391 : Forces 14 118 11 [1,3,0,0,0,9,6,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step60792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60793⟩, step60794⟩, step60795⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60796⟩, True.intro⟩, step60797⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32392 : Forces 14 118 11 [1,3,0,0,0,9,6,8,0,0,10,5,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step17452 : Forces 14 118 10 [1,3,0,0,0,9,6,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step32386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32387⟩, step32388⟩, step32389⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32390⟩, step32391⟩, step32392⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
