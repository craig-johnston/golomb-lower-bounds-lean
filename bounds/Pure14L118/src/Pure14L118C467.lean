import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32372 : Forces 14 118 11 [1,3,0,9,0,0,6,8,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step32373 : Forces 14 118 11 [1,3,10,9,0,0,6,8,0,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step60714 : Forces 14 118 12 [1,3,0,9,10,0,6,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step60715 : Forces 14 118 12 [1,3,11,9,10,0,6,8,0,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step104762 : Forces 14 118 13 [1,3,0,9,10,11,6,8,0,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step104763 : Forces 14 118 13 [1,3,12,9,10,11,6,8,0,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step144680 : Forces 14 118 14 [1,3,0,9,10,11,6,8,12,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step144681 : Forces 14 118 14 [1,3,13,9,10,11,6,8,12,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step144682 : Forces 14 118 14 [1,3,0,9,10,11,6,8,12,13,0,5,2] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step144683 : Forces 14 118 14 [1,3,0,9,10,11,6,8,12,0,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step104764 : Forces 14 118 13 [1,3,0,9,10,11,6,8,12,0,0,5,2] [] Required := by
  refine splitGap ?_ step144680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144681⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144682⟩, step144683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144684 : Forces 14 118 14 [1,3,0,9,10,11,6,8,0,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step144685 : Forces 14 118 14 [1,3,13,9,10,11,6,8,0,12,0,5,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step144686 : Forces 14 118 14 [1,3,0,9,10,11,6,8,13,12,0,5,2] [] Required := by
  refine collision 5 8 8 10 25 ?_
  decide +kernel

theorem step144687 : Forces 14 118 14 [1,3,0,9,10,11,6,8,0,12,13,5,2] [] Required := by
  refine collision 3 6 9 12 30 ?_
  decide +kernel

theorem step104765 : Forces 14 118 13 [1,3,0,9,10,11,6,8,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step144684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144685⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144686⟩, True.intro⟩, step144687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104766 : Forces 14 118 13 [1,3,0,9,10,11,6,8,0,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step60716 : Forces 14 118 12 [1,3,0,9,10,11,6,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step104762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104763⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104764⟩, step104765⟩, step104766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60717 : Forces 14 118 12 [1,3,0,9,10,0,6,8,11,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step104767 : Forces 14 118 13 [1,3,0,9,10,0,6,8,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step104768 : Forces 14 118 13 [1,3,12,9,10,0,6,8,0,11,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step144688 : Forces 14 118 14 [1,3,0,9,10,12,6,8,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step144689 : Forces 14 118 14 [1,3,13,9,10,12,6,8,0,11,0,5,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step144690 : Forces 14 118 14 [1,3,0,9,10,12,6,8,13,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad22c518828c2)] ?_
  decide +kernel

theorem step144691 : Forces 14 118 14 [1,3,0,9,10,12,6,8,0,11,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step104769 : Forces 14 118 13 [1,3,0,9,10,12,6,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step144688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144689⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144690⟩, True.intro⟩, step144691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144692 : Forces 14 118 14 [1,3,0,9,10,0,6,8,12,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step144693 : Forces 14 118 14 [1,3,13,9,10,0,6,8,12,11,0,5,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step144694 : Forces 14 118 14 [1,3,0,9,10,13,6,8,12,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step144695 : Forces 14 118 14 [1,3,0,9,10,0,6,8,12,11,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step104770 : Forces 14 118 13 [1,3,0,9,10,0,6,8,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step144692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144693⟩, True.intro⟩, True.intro⟩, step144694⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104771 : Forces 14 118 13 [1,3,0,9,10,0,6,8,0,11,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step60718 : Forces 14 118 12 [1,3,0,9,10,0,6,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step104767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104768⟩, True.intro⟩, True.intro⟩, step104769⟩, True.intro⟩, True.intro⟩, step104770⟩, True.intro⟩, step104771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104772 : Forces 14 118 13 [1,3,0,9,10,0,6,8,0,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step104773 : Forces 14 118 13 [1,3,12,9,10,0,6,8,0,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step104774 : Forces 14 118 13 [1,3,0,9,10,12,6,8,0,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step144696 : Forces 14 118 14 [1,3,0,9,10,0,6,8,12,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step144697 : Forces 14 118 14 [1,3,13,9,10,0,6,8,12,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step144698 : Forces 14 118 14 [1,3,0,9,10,13,6,8,12,0,11,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step144699 : Forces 14 118 14 [1,3,0,9,10,0,6,8,12,13,11,5,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step104775 : Forces 14 118 13 [1,3,0,9,10,0,6,8,12,0,11,5,2] [] Required := by
  refine splitGap ?_ step144696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144697⟩, True.intro⟩, True.intro⟩, step144698⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144699⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144700 : Forces 14 118 14 [1,3,0,9,10,0,6,8,0,12,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step144701 : Forces 14 118 14 [1,3,13,9,10,0,6,8,0,12,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step144702 : Forces 14 118 14 [1,3,0,9,10,13,6,8,0,12,11,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step144703 : Forces 14 118 14 [1,3,0,9,10,0,6,8,13,12,11,5,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step104776 : Forces 14 118 13 [1,3,0,9,10,0,6,8,0,12,11,5,2] [] Required := by
  refine splitGap ?_ step144700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144701⟩, True.intro⟩, True.intro⟩, step144702⟩, True.intro⟩, True.intro⟩, step144703⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60719 : Forces 14 118 12 [1,3,0,9,10,0,6,8,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step104772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104773⟩, True.intro⟩, True.intro⟩, step104774⟩, True.intro⟩, True.intro⟩, step104775⟩, step104776⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32374 : Forces 14 118 11 [1,3,0,9,10,0,6,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step60714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60715⟩, True.intro⟩, True.intro⟩, step60716⟩, True.intro⟩, True.intro⟩, step60717⟩, step60718⟩, step60719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60720 : Forces 14 118 12 [1,3,0,9,0,10,6,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e252622394834518828c2),(2,p 0x36daa525025271e314824418820c2),(2,p 0x6d54c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step60721 : Forces 14 118 12 [1,3,11,9,0,10,6,8,0,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step104777 : Forces 14 118 13 [1,3,0,9,11,10,6,8,0,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step104778 : Forces 14 118 13 [1,3,12,9,11,10,6,8,0,0,0,5,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step104779 : Forces 14 118 13 [1,3,0,9,11,10,6,8,12,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step144704 : Forces 14 118 14 [1,3,0,9,11,10,6,8,0,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step144705 : Forces 14 118 14 [1,3,13,9,11,10,6,8,0,12,0,5,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step144706 : Forces 14 118 14 [1,3,0,9,11,10,6,8,13,12,0,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step144707 : Forces 14 118 14 [1,3,0,9,11,10,6,8,0,12,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step104780 : Forces 14 118 13 [1,3,0,9,11,10,6,8,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step144704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144706⟩, True.intro⟩, step144707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144708 : Forces 14 118 14 [1,3,0,9,11,10,6,8,0,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step144709 : Forces 14 118 14 [1,3,13,9,11,10,6,8,0,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step144710 : Forces 14 118 14 [1,3,0,9,11,10,6,8,13,0,12,5,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step144711 : Forces 14 118 14 [1,3,0,9,11,10,6,8,0,13,12,5,2] [] Required := by
  refine collision 3 6 9 12 30 ?_
  decide +kernel

theorem step104781 : Forces 14 118 13 [1,3,0,9,11,10,6,8,0,0,12,5,2] [] Required := by
  refine splitGap ?_ step144708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144709⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144710⟩, step144711⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60722 : Forces 14 118 12 [1,3,0,9,11,10,6,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step104777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104778⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104779⟩, step104780⟩, step104781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104782 : Forces 14 118 13 [1,3,0,9,0,10,6,8,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step104783 : Forces 14 118 13 [1,3,12,9,0,10,6,8,11,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step144712 : Forces 14 118 14 [1,3,0,9,12,10,6,8,11,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step144713 : Forces 14 118 14 [1,3,13,9,12,10,6,8,11,0,0,5,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step144714 : Forces 14 118 14 [1,3,0,9,12,10,6,8,11,13,0,5,2] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step176569 : Forces 14 118 16 [1,3,0,9,12,10,6,8,11,0,13,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step176570 : Forces 14 118 16 [1,3,15,9,12,10,6,8,11,0,13,5,2] [] Required := by
  refine collision 1 3 10 12 18 ?_
  decide +kernel

theorem step176571 : Forces 14 118 16 [1,3,0,9,12,10,6,8,11,15,13,5,2] [] Required := by
  refine collision 5 9 9 13 35 ?_
  decide +kernel

theorem step166302 : Forces 14 118 15 [1,3,0,9,12,10,6,8,11,0,13,5,2] [] Required := by
  refine splitGap ?_ step176569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176570⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176571⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144715 : Forces 14 118 14 [1,3,0,9,12,10,6,8,11,0,13,5,2] [] Required := by
  refine advance 6 8 ?_ step166302
  decide +kernel

theorem step104784 : Forces 14 118 13 [1,3,0,9,12,10,6,8,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step144712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144713⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144714⟩, step144715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144716 : Forces 14 118 14 [1,3,0,9,0,10,6,8,11,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step144717 : Forces 14 118 14 [1,3,13,9,0,10,6,8,11,12,0,5,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step144718 : Forces 14 118 14 [1,3,0,9,13,10,6,8,11,12,0,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step144719 : Forces 14 118 14 [1,3,0,9,0,10,6,8,11,12,13,5,2] [] Required := by
  refine collision 6 9 9 11 25 ?_
  decide +kernel

theorem step104785 : Forces 14 118 13 [1,3,0,9,0,10,6,8,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step144716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144717⟩, True.intro⟩, step144718⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104786 : Forces 14 118 13 [1,3,0,9,0,10,6,8,11,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step60723 : Forces 14 118 12 [1,3,0,9,0,10,6,8,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step104782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104783⟩, True.intro⟩, step104784⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104785⟩, step104786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104787 : Forces 14 118 13 [1,3,0,9,0,10,6,8,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step104788 : Forces 14 118 13 [1,3,12,9,0,10,6,8,0,11,0,5,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step144720 : Forces 14 118 14 [1,3,0,9,12,10,6,8,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step144721 : Forces 14 118 14 [1,3,13,9,12,10,6,8,0,11,0,5,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step144722 : Forces 14 118 14 [1,3,0,9,12,10,6,8,13,11,0,5,2] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step144723 : Forces 14 118 14 [1,3,0,9,12,10,6,8,0,11,13,5,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step104789 : Forces 14 118 13 [1,3,0,9,12,10,6,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step144720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144721⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144722⟩, True.intro⟩, step144723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144724 : Forces 14 118 14 [1,3,0,9,0,10,6,8,12,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step144725 : Forces 14 118 14 [1,3,13,9,0,10,6,8,12,11,0,5,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step144726 : Forces 14 118 14 [1,3,0,9,13,10,6,8,12,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step144727 : Forces 14 118 14 [1,3,0,9,0,10,6,8,12,11,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step104790 : Forces 14 118 13 [1,3,0,9,0,10,6,8,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step144724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144725⟩, True.intro⟩, step144726⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144728 : Forces 14 118 14 [1,3,0,9,0,10,6,8,0,11,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step144729 : Forces 14 118 14 [1,3,13,9,0,10,6,8,0,11,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step144730 : Forces 14 118 14 [1,3,0,9,13,10,6,8,0,11,12,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step144731 : Forces 14 118 14 [1,3,0,9,0,10,6,8,13,11,12,5,2] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step104791 : Forces 14 118 13 [1,3,0,9,0,10,6,8,0,11,12,5,2] [] Required := by
  refine splitGap ?_ step144728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144729⟩, True.intro⟩, step144730⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60724 : Forces 14 118 12 [1,3,0,9,0,10,6,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step104787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104788⟩, True.intro⟩, step104789⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104790⟩, True.intro⟩, step104791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60725 : Forces 14 118 12 [1,3,0,9,0,10,6,8,0,0,11,5,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step32375 : Forces 14 118 11 [1,3,0,9,0,10,6,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step60720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60721⟩, True.intro⟩, step60722⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60723⟩, step60724⟩, step60725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60726 : Forces 14 118 12 [1,3,0,9,0,0,6,8,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step60727 : Forces 14 118 12 [1,3,11,9,0,0,6,8,10,0,0,5,2] [] Required := by
  refine collision 0 4 6 9 24 ?_
  decide +kernel

theorem step104792 : Forces 14 118 13 [1,3,0,9,11,0,6,8,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step104793 : Forces 14 118 13 [1,3,12,9,11,0,6,8,10,0,0,5,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step104794 : Forces 14 118 13 [1,3,0,9,11,12,6,8,10,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step144732 : Forces 14 118 14 [1,3,0,9,11,0,6,8,10,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step144733 : Forces 14 118 14 [1,3,13,9,11,0,6,8,10,12,0,5,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step144734 : Forces 14 118 14 [1,3,0,9,11,13,6,8,10,12,0,5,2] [] Required := by
  refine collision 4 7 7 10 30 ?_
  decide +kernel

theorem step144735 : Forces 14 118 14 [1,3,0,9,11,0,6,8,10,12,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step104795 : Forces 14 118 13 [1,3,0,9,11,0,6,8,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step144732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144733⟩, True.intro⟩, True.intro⟩, step144734⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144736 : Forces 14 118 14 [1,3,0,9,11,0,6,8,10,0,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step144737 : Forces 14 118 14 [1,3,13,9,11,0,6,8,10,0,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step144738 : Forces 14 118 14 [1,3,0,9,11,13,6,8,10,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step144739 : Forces 14 118 14 [1,3,0,9,11,0,6,8,10,13,12,5,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step104796 : Forces 14 118 13 [1,3,0,9,11,0,6,8,10,0,12,5,2] [] Required := by
  refine splitGap ?_ step144736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144737⟩, True.intro⟩, True.intro⟩, step144738⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60728 : Forces 14 118 12 [1,3,0,9,11,0,6,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step104792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104793⟩, True.intro⟩, True.intro⟩, step104794⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104795⟩, step104796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104797 : Forces 14 118 13 [1,3,0,9,0,11,6,8,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step104798 : Forces 14 118 13 [1,3,12,9,0,11,6,8,10,0,0,5,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step144740 : Forces 14 118 14 [1,3,0,9,12,11,6,8,10,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step144741 : Forces 14 118 14 [1,3,13,9,12,11,6,8,10,0,0,5,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step144742 : Forces 14 118 14 [1,3,0,9,12,11,6,8,10,13,0,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step144743 : Forces 14 118 14 [1,3,0,9,12,11,6,8,10,0,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step104799 : Forces 14 118 13 [1,3,0,9,12,11,6,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step144740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144741⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144742⟩, step144743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144744 : Forces 14 118 14 [1,3,0,9,0,11,6,8,10,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step144745 : Forces 14 118 14 [1,3,13,9,0,11,6,8,10,12,0,5,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step144746 : Forces 14 118 14 [1,3,0,9,13,11,6,8,10,12,0,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step144747 : Forces 14 118 14 [1,3,0,9,0,11,6,8,10,12,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step104800 : Forces 14 118 13 [1,3,0,9,0,11,6,8,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step144744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144745⟩, True.intro⟩, step144746⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104801 : Forces 14 118 13 [1,3,0,9,0,11,6,8,10,0,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step60729 : Forces 14 118 12 [1,3,0,9,0,11,6,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step104797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104798⟩, True.intro⟩, step104799⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104800⟩, step104801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104802 : Forces 14 118 13 [1,3,0,9,0,0,6,8,10,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step104803 : Forces 14 118 13 [1,3,12,9,0,0,6,8,10,11,0,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step104804 : Forces 14 118 13 [1,3,0,9,12,0,6,8,10,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step104805 : Forces 14 118 13 [1,3,0,9,0,12,6,8,10,11,0,5,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step104806 : Forces 14 118 13 [1,3,0,9,0,0,6,8,10,11,12,5,2] [] Required := by
  refine priced 10002 [(638,p 0x9a239482c518828c2),(426,p 0x99e39482c418820c2),(213,p 0x89a294824418820c2)] ?_
  decide +kernel

theorem step60730 : Forces 14 118 12 [1,3,0,9,0,0,6,8,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step104802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104803⟩, True.intro⟩, step104804⟩, step104805⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60731 : Forces 14 118 12 [1,3,0,9,0,0,6,8,10,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step32376 : Forces 14 118 11 [1,3,0,9,0,0,6,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step60726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60727⟩, True.intro⟩, step60728⟩, step60729⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60730⟩, step60731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60732 : Forces 14 118 12 [1,3,0,9,0,0,6,8,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step60733 : Forces 14 118 12 [1,3,11,9,0,0,6,8,0,10,0,5,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step104807 : Forces 14 118 13 [1,3,0,9,11,0,6,8,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step104808 : Forces 14 118 13 [1,3,12,9,11,0,6,8,0,10,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step144748 : Forces 14 118 14 [1,3,0,9,11,12,6,8,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step144749 : Forces 14 118 14 [1,3,13,9,11,12,6,8,0,10,0,5,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step144750 : Forces 14 118 14 [1,3,0,9,11,12,6,8,13,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step144751 : Forces 14 118 14 [1,3,0,9,11,12,6,8,0,10,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step104809 : Forces 14 118 13 [1,3,0,9,11,12,6,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step144748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144749⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144750⟩, True.intro⟩, step144751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104810 : Forces 14 118 13 [1,3,0,9,11,0,6,8,12,10,0,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step144752 : Forces 14 118 14 [1,3,0,9,11,0,6,8,0,10,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step144753 : Forces 14 118 14 [1,3,13,9,11,0,6,8,0,10,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step144754 : Forces 14 118 14 [1,3,0,9,11,13,6,8,0,10,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step144755 : Forces 14 118 14 [1,3,0,9,11,0,6,8,13,10,12,5,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step104811 : Forces 14 118 13 [1,3,0,9,11,0,6,8,0,10,12,5,2] [] Required := by
  refine splitGap ?_ step144752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144753⟩, True.intro⟩, True.intro⟩, step144754⟩, True.intro⟩, True.intro⟩, step144755⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60734 : Forces 14 118 12 [1,3,0,9,11,0,6,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step104807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104808⟩, True.intro⟩, True.intro⟩, step104809⟩, True.intro⟩, True.intro⟩, step104810⟩, True.intro⟩, step104811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104812 : Forces 14 118 13 [1,3,0,9,0,11,6,8,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step104813 : Forces 14 118 13 [1,3,12,9,0,11,6,8,0,10,0,5,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step144756 : Forces 14 118 14 [1,3,0,9,12,11,6,8,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step144757 : Forces 14 118 14 [1,3,13,9,12,11,6,8,0,10,0,5,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step144758 : Forces 14 118 14 [1,3,0,9,12,11,6,8,13,10,0,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step144759 : Forces 14 118 14 [1,3,0,9,12,11,6,8,0,10,13,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step104814 : Forces 14 118 13 [1,3,0,9,12,11,6,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step144756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144757⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144758⟩, True.intro⟩, step144759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144760 : Forces 14 118 14 [1,3,0,9,0,11,6,8,12,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step144761 : Forces 14 118 14 [1,3,13,9,0,11,6,8,12,10,0,5,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step144762 : Forces 14 118 14 [1,3,0,9,13,11,6,8,12,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 22 ?_
  decide +kernel

theorem step144763 : Forces 14 118 14 [1,3,0,9,0,11,6,8,12,10,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step104815 : Forces 14 118 13 [1,3,0,9,0,11,6,8,12,10,0,5,2] [] Required := by
  refine splitGap ?_ step144760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144761⟩, True.intro⟩, step144762⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104816 : Forces 14 118 13 [1,3,0,9,0,11,6,8,0,10,12,5,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step60735 : Forces 14 118 12 [1,3,0,9,0,11,6,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step104812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104813⟩, True.intro⟩, step104814⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104815⟩, True.intro⟩, step104816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104817 : Forces 14 118 13 [1,3,0,9,0,0,6,8,11,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a09a2394834518828c2),(2,p 0x6cd5a889e314824418820c2),(2,p 0x356b1e314a1c318818c2)] ?_
  decide +kernel

theorem step104818 : Forces 14 118 13 [1,3,12,9,0,0,6,8,11,10,0,5,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step104819 : Forces 14 118 13 [1,3,0,9,12,0,6,8,11,10,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step144764 : Forces 14 118 14 [1,3,0,9,0,12,6,8,11,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step144765 : Forces 14 118 14 [1,3,13,9,0,12,6,8,11,10,0,5,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step144766 : Forces 14 118 14 [1,3,0,9,13,12,6,8,11,10,0,5,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step144767 : Forces 14 118 14 [1,3,0,9,0,12,6,8,11,10,13,5,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step104820 : Forces 14 118 13 [1,3,0,9,0,12,6,8,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step144764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144765⟩, True.intro⟩, step144766⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104821 : Forces 14 118 13 [1,3,0,9,0,0,6,8,11,10,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step60736 : Forces 14 118 12 [1,3,0,9,0,0,6,8,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step104817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104818⟩, True.intro⟩, step104819⟩, step104820⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104821⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104822 : Forces 14 118 13 [1,3,0,9,0,0,6,8,0,10,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step104823 : Forces 14 118 13 [1,3,12,9,0,0,6,8,0,10,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step104824 : Forces 14 118 13 [1,3,0,9,12,0,6,8,0,10,11,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step104825 : Forces 14 118 13 [1,3,0,9,0,12,6,8,0,10,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step104826 : Forces 14 118 13 [1,3,0,9,0,0,6,8,12,10,11,5,2] [] Required := by
  refine collision 6 9 9 12 26 ?_
  decide +kernel

theorem step60737 : Forces 14 118 12 [1,3,0,9,0,0,6,8,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step104822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104823⟩, True.intro⟩, step104824⟩, step104825⟩, True.intro⟩, True.intro⟩, step104826⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32377 : Forces 14 118 11 [1,3,0,9,0,0,6,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step60732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60733⟩, True.intro⟩, step60734⟩, step60735⟩, True.intro⟩, True.intro⟩, step60736⟩, True.intro⟩, step60737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60738 : Forces 14 118 12 [1,3,0,9,0,0,6,8,0,0,10,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step60739 : Forces 14 118 12 [1,3,11,9,0,0,6,8,0,0,10,5,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step104827 : Forces 14 118 13 [1,3,0,9,11,0,6,8,0,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step104828 : Forces 14 118 13 [1,3,12,9,11,0,6,8,0,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step144768 : Forces 14 118 14 [1,3,0,9,11,12,6,8,0,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step144769 : Forces 14 118 14 [1,3,13,9,11,12,6,8,0,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step182498 : Forces 14 118 17 [1,3,0,9,11,12,6,8,13,0,10,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182499 : Forces 14 118 17 [1,3,16,9,11,12,6,8,13,0,10,5,2] [] Required := by
  refine collision 1 5 5 9 39 ?_
  decide +kernel

theorem step182500 : Forces 14 118 17 [1,3,0,9,11,12,6,8,13,16,10,5,2] [] Required := by
  refine collision 5 8 9 11 26 ?_
  decide +kernel

theorem step176572 : Forces 14 118 16 [1,3,0,9,11,12,6,8,13,0,10,5,2] [] Required := by
  refine splitGap ?_ step182498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182500⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166303 : Forces 14 118 15 [1,3,0,9,11,12,6,8,13,0,10,5,2] [] Required := by
  refine advance 10 12 ?_ step176572
  decide +kernel

theorem step144770 : Forces 14 118 14 [1,3,0,9,11,12,6,8,13,0,10,5,2] [] Required := by
  refine advance 6 8 ?_ step166303
  decide +kernel

theorem step144771 : Forces 14 118 14 [1,3,0,9,11,12,6,8,0,13,10,5,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step104829 : Forces 14 118 13 [1,3,0,9,11,12,6,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step144768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144770⟩, step144771⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104830 : Forces 14 118 13 [1,3,0,9,11,0,6,8,12,0,10,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step144772 : Forces 14 118 14 [1,3,0,9,11,0,6,8,0,12,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step144773 : Forces 14 118 14 [1,3,13,9,11,0,6,8,0,12,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step144774 : Forces 14 118 14 [1,3,0,9,11,13,6,8,0,12,10,5,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step144775 : Forces 14 118 14 [1,3,0,9,11,0,6,8,13,12,10,5,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step104831 : Forces 14 118 13 [1,3,0,9,11,0,6,8,0,12,10,5,2] [] Required := by
  refine splitGap ?_ step144772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144773⟩, True.intro⟩, True.intro⟩, step144774⟩, True.intro⟩, True.intro⟩, step144775⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60740 : Forces 14 118 12 [1,3,0,9,11,0,6,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step104827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104828⟩, True.intro⟩, True.intro⟩, step104829⟩, True.intro⟩, True.intro⟩, step104830⟩, step104831⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60741 : Forces 14 118 12 [1,3,0,9,0,11,6,8,0,0,10,5,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step104832 : Forces 14 118 13 [1,3,0,9,0,0,6,8,11,0,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step104833 : Forces 14 118 13 [1,3,12,9,0,0,6,8,11,0,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step144776 : Forces 14 118 14 [1,3,0,9,12,0,6,8,11,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step144777 : Forces 14 118 14 [1,3,13,9,12,0,6,8,11,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step144778 : Forces 14 118 14 [1,3,0,9,12,13,6,8,11,0,10,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step144779 : Forces 14 118 14 [1,3,0,9,12,0,6,8,11,13,10,5,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step104834 : Forces 14 118 13 [1,3,0,9,12,0,6,8,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step144776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144777⟩, True.intro⟩, True.intro⟩, step144778⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144779⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step144780 : Forces 14 118 14 [1,3,0,9,0,12,6,8,11,0,10,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step144781 : Forces 14 118 14 [1,3,13,9,0,12,6,8,11,0,10,5,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step144782 : Forces 14 118 14 [1,3,0,9,13,12,6,8,11,0,10,5,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step144783 : Forces 14 118 14 [1,3,0,9,0,12,6,8,11,13,10,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step104835 : Forces 14 118 13 [1,3,0,9,0,12,6,8,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step144780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144781⟩, True.intro⟩, step144782⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144783⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104836 : Forces 14 118 13 [1,3,0,9,0,0,6,8,11,12,10,5,2] [] Required := by
  refine priced 10002 [(638,p 0x9a239482c518828c2),(426,p 0x99e39482c418820c2),(213,p 0x89a294824418820c2)] ?_
  decide +kernel

theorem step60742 : Forces 14 118 12 [1,3,0,9,0,0,6,8,11,0,10,5,2] [] Required := by
  refine splitGap ?_ step104832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104833⟩, True.intro⟩, step104834⟩, step104835⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104836⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104837 : Forces 14 118 13 [1,3,0,9,0,0,6,8,0,11,10,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step104838 : Forces 14 118 13 [1,3,12,9,0,0,6,8,0,11,10,5,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step104839 : Forces 14 118 13 [1,3,0,9,12,0,6,8,0,11,10,5,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step104840 : Forces 14 118 13 [1,3,0,9,0,12,6,8,0,11,10,5,2] [] Required := by
  refine collision 5 8 9 12 26 ?_
  decide +kernel

theorem step104841 : Forces 14 118 13 [1,3,0,9,0,0,6,8,12,11,10,5,2] [] Required := by
  refine collision 6 9 9 12 26 ?_
  decide +kernel

theorem step60743 : Forces 14 118 12 [1,3,0,9,0,0,6,8,0,11,10,5,2] [] Required := by
  refine splitGap ?_ step104837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104838⟩, True.intro⟩, step104839⟩, step104840⟩, True.intro⟩, True.intro⟩, step104841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32378 : Forces 14 118 11 [1,3,0,9,0,0,6,8,0,0,10,5,2] [] Required := by
  refine splitGap ?_ step60738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60739⟩, True.intro⟩, step60740⟩, step60741⟩, True.intro⟩, True.intro⟩, step60742⟩, step60743⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17450 : Forces 14 118 10 [1,3,0,9,0,0,6,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step32372 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32373⟩, True.intro⟩, step32374⟩, step32375⟩, True.intro⟩, True.intro⟩, step32376⟩, step32377⟩, step32378⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
