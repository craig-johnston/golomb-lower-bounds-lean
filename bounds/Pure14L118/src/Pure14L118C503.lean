import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32771 : Forces 14 118 11 [1,3,0,9,0,0,0,6,0,0,8,5,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a9a2394834518828c2),(2,p 0x6d529282689e314824418820c2),(2,p 0x154c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step32772 : Forces 14 118 11 [1,3,10,9,0,0,0,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step62160 : Forces 14 118 12 [1,3,0,9,10,0,0,6,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d9694154c8314398834518828c2),(2,p 0x36a949413447314318824418820c2),(2,p 0x154c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step62161 : Forces 14 118 12 [1,3,11,9,10,0,0,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step107802 : Forces 14 118 13 [1,3,0,9,10,11,0,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step107803 : Forces 14 118 13 [1,3,12,9,10,11,0,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166745 : Forces 14 118 15 [1,3,0,9,10,11,12,6,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step166746 : Forces 14 118 15 [1,3,14,9,10,11,12,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step182734 : Forces 14 118 17 [1,3,0,9,10,11,12,6,14,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182735 : Forces 14 118 17 [1,3,16,9,10,11,12,6,14,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step182736 : Forces 14 118 17 [1,3,0,9,10,11,12,6,14,16,8,5,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step176906 : Forces 14 118 16 [1,3,0,9,10,11,12,6,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step182734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182735⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182736⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166747 : Forces 14 118 15 [1,3,0,9,10,11,12,6,14,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176906
  decide +kernel

theorem step166748 : Forces 14 118 15 [1,3,0,9,10,11,12,6,0,14,8,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step147256 : Forces 14 118 14 [1,3,0,9,10,11,12,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step166745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166746⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166747⟩, step166748⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107804 : Forces 14 118 13 [1,3,0,9,10,11,12,6,0,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147256
  decide +kernel

theorem step166749 : Forces 14 118 15 [1,3,0,9,10,11,0,6,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step166750 : Forces 14 118 15 [1,3,14,9,10,11,0,6,12,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step182737 : Forces 14 118 17 [1,3,0,9,10,11,14,6,12,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182738 : Forces 14 118 17 [1,3,16,9,10,11,14,6,12,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step182739 : Forces 14 118 17 [1,3,0,9,10,11,14,6,12,16,8,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step176907 : Forces 14 118 16 [1,3,0,9,10,11,14,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step182737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182738⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166751 : Forces 14 118 15 [1,3,0,9,10,11,14,6,12,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176907
  decide +kernel

theorem step182740 : Forces 14 118 17 [1,3,0,9,10,11,0,6,12,14,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step182741 : Forces 14 118 17 [1,3,16,9,10,11,0,6,12,14,8,5,2] [] Required := by
  refine collision 0 4 9 13 29 ?_
  decide +kernel

theorem step182742 : Forces 14 118 17 [1,3,0,9,10,11,16,6,12,14,8,5,2] [] Required := by
  refine collision 5 7 9 12 27 ?_
  decide +kernel

theorem step176908 : Forces 14 118 16 [1,3,0,9,10,11,0,6,12,14,8,5,2] [] Required := by
  refine splitGap ?_ step182740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182741⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182742⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166752 : Forces 14 118 15 [1,3,0,9,10,11,0,6,12,14,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176908
  decide +kernel

theorem step147257 : Forces 14 118 14 [1,3,0,9,10,11,0,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step166749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166750⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166751⟩, True.intro⟩, True.intro⟩, step166752⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107805 : Forces 14 118 13 [1,3,0,9,10,11,0,6,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147257
  decide +kernel

theorem step166753 : Forces 14 118 15 [1,3,0,9,10,11,0,6,0,12,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step166754 : Forces 14 118 15 [1,3,14,9,10,11,0,6,0,12,8,5,2] [] Required := by
  refine collision 0 4 9 13 27 ?_
  decide +kernel

theorem step166755 : Forces 14 118 15 [1,3,0,9,10,11,14,6,0,12,8,5,2] [] Required := by
  refine collision 5 7 9 12 25 ?_
  decide +kernel

theorem step166756 : Forces 14 118 15 [1,3,0,9,10,11,0,6,14,12,8,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step147258 : Forces 14 118 14 [1,3,0,9,10,11,0,6,0,12,8,5,2] [] Required := by
  refine splitGap ?_ step166753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166754⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166755⟩, True.intro⟩, step166756⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107806 : Forces 14 118 13 [1,3,0,9,10,11,0,6,0,12,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147258
  decide +kernel

theorem step62162 : Forces 14 118 12 [1,3,0,9,10,11,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step107802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107803⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107804⟩, True.intro⟩, step107805⟩, step107806⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107807 : Forces 14 118 13 [1,3,0,9,10,0,11,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step107808 : Forces 14 118 13 [1,3,12,9,10,0,11,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166757 : Forces 14 118 15 [1,3,0,9,10,12,11,6,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step166758 : Forces 14 118 15 [1,3,14,9,10,12,11,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step166759 : Forces 14 118 15 [1,3,0,9,10,12,11,6,14,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step166760 : Forces 14 118 15 [1,3,0,9,10,12,11,6,0,14,8,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step147259 : Forces 14 118 14 [1,3,0,9,10,12,11,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step166757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166758⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166759⟩, step166760⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107809 : Forces 14 118 13 [1,3,0,9,10,12,11,6,0,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147259
  decide +kernel

theorem step166761 : Forces 14 118 15 [1,3,0,9,10,0,11,6,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step166762 : Forces 14 118 15 [1,3,14,9,10,0,11,6,12,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step182743 : Forces 14 118 17 [1,3,0,9,10,14,11,6,12,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182744 : Forces 14 118 17 [1,3,16,9,10,14,11,6,12,0,8,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step182745 : Forces 14 118 17 [1,3,0,9,10,14,11,6,12,16,8,5,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step176909 : Forces 14 118 16 [1,3,0,9,10,14,11,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step182743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182744⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182745⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166763 : Forces 14 118 15 [1,3,0,9,10,14,11,6,12,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176909
  decide +kernel

theorem step166764 : Forces 14 118 15 [1,3,0,9,10,0,11,6,12,14,8,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step147260 : Forces 14 118 14 [1,3,0,9,10,0,11,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step166761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166762⟩, True.intro⟩, True.intro⟩, step166763⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166764⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107810 : Forces 14 118 13 [1,3,0,9,10,0,11,6,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147260
  decide +kernel

theorem step166765 : Forces 14 118 15 [1,3,0,9,10,0,11,6,0,12,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step166766 : Forces 14 118 15 [1,3,14,9,10,0,11,6,0,12,8,5,2] [] Required := by
  refine collision 0 4 9 13 27 ?_
  decide +kernel

theorem step166767 : Forces 14 118 15 [1,3,0,9,10,14,11,6,0,12,8,5,2] [] Required := by
  refine collision 5 7 9 12 25 ?_
  decide +kernel

theorem step166768 : Forces 14 118 15 [1,3,0,9,10,0,11,6,14,12,8,5,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step147261 : Forces 14 118 14 [1,3,0,9,10,0,11,6,0,12,8,5,2] [] Required := by
  refine splitGap ?_ step166765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166766⟩, True.intro⟩, True.intro⟩, step166767⟩, True.intro⟩, True.intro⟩, step166768⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107811 : Forces 14 118 13 [1,3,0,9,10,0,11,6,0,12,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147261
  decide +kernel

theorem step62163 : Forces 14 118 12 [1,3,0,9,10,0,11,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step107807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107808⟩, True.intro⟩, True.intro⟩, step107809⟩, True.intro⟩, True.intro⟩, step107810⟩, step107811⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107812 : Forces 14 118 13 [1,3,0,9,10,0,0,6,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step107813 : Forces 14 118 13 [1,3,12,9,10,0,0,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166769 : Forces 14 118 15 [1,3,0,9,10,12,0,6,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step166770 : Forces 14 118 15 [1,3,14,9,10,12,0,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step166771 : Forces 14 118 15 [1,3,0,9,10,12,14,6,11,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step166772 : Forces 14 118 15 [1,3,0,9,10,12,0,6,11,14,8,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step147262 : Forces 14 118 14 [1,3,0,9,10,12,0,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step166769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166770⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166771⟩, True.intro⟩, True.intro⟩, step166772⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107814 : Forces 14 118 13 [1,3,0,9,10,12,0,6,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147262
  decide +kernel

theorem step166773 : Forces 14 118 15 [1,3,0,9,10,0,12,6,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step166774 : Forces 14 118 15 [1,3,14,9,10,0,12,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step182746 : Forces 14 118 17 [1,3,0,9,10,14,12,6,11,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182747 : Forces 14 118 17 [1,3,16,9,10,14,12,6,11,0,8,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step182748 : Forces 14 118 17 [1,3,0,9,10,14,12,6,11,16,8,5,2] [] Required := by
  refine collision 6 9 9 12 29 ?_
  decide +kernel

theorem step176910 : Forces 14 118 16 [1,3,0,9,10,14,12,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step182746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182747⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182748⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166775 : Forces 14 118 15 [1,3,0,9,10,14,12,6,11,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176910
  decide +kernel

theorem step166776 : Forces 14 118 15 [1,3,0,9,10,0,12,6,11,14,8,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step147263 : Forces 14 118 14 [1,3,0,9,10,0,12,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step166773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166774⟩, True.intro⟩, True.intro⟩, step166775⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166776⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107815 : Forces 14 118 13 [1,3,0,9,10,0,12,6,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147263
  decide +kernel

theorem step107816 : Forces 14 118 13 [1,3,0,9,10,0,0,6,11,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x154c8314398834518828c2),(2,p 0x13447314318824418820c2),(2,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step62164 : Forces 14 118 12 [1,3,0,9,10,0,0,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step107812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107813⟩, True.intro⟩, True.intro⟩, step107814⟩, step107815⟩, True.intro⟩, True.intro⟩, step107816⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62165 : Forces 14 118 12 [1,3,0,9,10,0,0,6,0,11,8,5,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step32773 : Forces 14 118 11 [1,3,0,9,10,0,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step62160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62161⟩, True.intro⟩, True.intro⟩, step62162⟩, step62163⟩, True.intro⟩, step62164⟩, step62165⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62166 : Forces 14 118 12 [1,3,0,9,0,10,0,6,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step62167 : Forces 14 118 12 [1,3,11,9,0,10,0,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step107817 : Forces 14 118 13 [1,3,0,9,11,10,0,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0a92730839439c834518828c2),(2,p 0xdaa52504c839839ca24418820c2),(2,p 0x55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step107818 : Forces 14 118 13 [1,3,12,9,11,10,0,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166777 : Forces 14 118 15 [1,3,0,9,11,10,12,6,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step166778 : Forces 14 118 15 [1,3,14,9,11,10,12,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step166779 : Forces 14 118 15 [1,3,0,9,11,10,12,6,14,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step166780 : Forces 14 118 15 [1,3,0,9,11,10,12,6,0,14,8,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step147264 : Forces 14 118 14 [1,3,0,9,11,10,12,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step166777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166778⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166779⟩, step166780⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107819 : Forces 14 118 13 [1,3,0,9,11,10,12,6,0,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147264
  decide +kernel

theorem step166781 : Forces 14 118 15 [1,3,0,9,11,10,0,6,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step166782 : Forces 14 118 15 [1,3,14,9,11,10,0,6,12,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step166783 : Forces 14 118 15 [1,3,0,9,11,10,14,6,12,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step182749 : Forces 14 118 17 [1,3,0,9,11,10,0,6,12,14,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step182750 : Forces 14 118 17 [1,3,16,9,11,10,0,6,12,14,8,5,2] [] Required := by
  refine collision 0 4 9 13 29 ?_
  decide +kernel

theorem step182751 : Forces 14 118 17 [1,3,0,9,11,10,16,6,12,14,8,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step176911 : Forces 14 118 16 [1,3,0,9,11,10,0,6,12,14,8,5,2] [] Required := by
  refine splitGap ?_ step182749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182750⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182751⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166784 : Forces 14 118 15 [1,3,0,9,11,10,0,6,12,14,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176911
  decide +kernel

theorem step147265 : Forces 14 118 14 [1,3,0,9,11,10,0,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step166781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166782⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166783⟩, True.intro⟩, True.intro⟩, step166784⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107820 : Forces 14 118 13 [1,3,0,9,11,10,0,6,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147265
  decide +kernel

theorem step107821 : Forces 14 118 13 [1,3,0,9,11,10,0,6,0,12,8,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step62168 : Forces 14 118 12 [1,3,0,9,11,10,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step107817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107818⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107819⟩, True.intro⟩, step107820⟩, step107821⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107822 : Forces 14 118 13 [1,3,0,9,0,10,11,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step107823 : Forces 14 118 13 [1,3,12,9,0,10,11,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step107824 : Forces 14 118 13 [1,3,0,9,12,10,11,6,0,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step166785 : Forces 14 118 15 [1,3,0,9,0,10,11,6,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step166786 : Forces 14 118 15 [1,3,14,9,0,10,11,6,12,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step182752 : Forces 14 118 17 [1,3,0,9,14,10,11,6,12,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182753 : Forces 14 118 17 [1,3,16,9,14,10,11,6,12,0,8,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step182754 : Forces 14 118 17 [1,3,0,9,14,10,11,6,12,16,8,5,2] [] Required := by
  refine collision 6 9 9 12 29 ?_
  decide +kernel

theorem step176912 : Forces 14 118 16 [1,3,0,9,14,10,11,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step182752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182753⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182754⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166787 : Forces 14 118 15 [1,3,0,9,14,10,11,6,12,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176912
  decide +kernel

theorem step166788 : Forces 14 118 15 [1,3,0,9,0,10,11,6,12,14,8,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step147266 : Forces 14 118 14 [1,3,0,9,0,10,11,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step166785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166786⟩, True.intro⟩, step166787⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166788⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107825 : Forces 14 118 13 [1,3,0,9,0,10,11,6,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147266
  decide +kernel

theorem step107826 : Forces 14 118 13 [1,3,0,9,0,10,11,6,0,12,8,5,2] [] Required := by
  refine collision 5 8 9 13 27 ?_
  decide +kernel

theorem step62169 : Forces 14 118 12 [1,3,0,9,0,10,11,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step107822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107823⟩, True.intro⟩, step107824⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107825⟩, step107826⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107827 : Forces 14 118 13 [1,3,0,9,0,10,0,6,11,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step107828 : Forces 14 118 13 [1,3,12,9,0,10,0,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166789 : Forces 14 118 15 [1,3,0,9,12,10,0,6,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step166790 : Forces 14 118 15 [1,3,14,9,12,10,0,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step166791 : Forces 14 118 15 [1,3,0,9,12,10,14,6,11,0,8,5,2] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step166792 : Forces 14 118 15 [1,3,0,9,12,10,0,6,11,14,8,5,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step147267 : Forces 14 118 14 [1,3,0,9,12,10,0,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step166789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166790⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166791⟩, True.intro⟩, True.intro⟩, step166792⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107829 : Forces 14 118 13 [1,3,0,9,12,10,0,6,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147267
  decide +kernel

theorem step166793 : Forces 14 118 15 [1,3,0,9,0,10,12,6,11,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step166794 : Forces 14 118 15 [1,3,14,9,0,10,12,6,11,0,8,5,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step182755 : Forces 14 118 17 [1,3,0,9,14,10,12,6,11,0,8,5,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step182756 : Forces 14 118 17 [1,3,16,9,14,10,12,6,11,0,8,5,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step182757 : Forces 14 118 17 [1,3,0,9,14,10,12,6,11,16,8,5,2] [] Required := by
  refine collision 6 9 9 12 29 ?_
  decide +kernel

theorem step176913 : Forces 14 118 16 [1,3,0,9,14,10,12,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step182755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step182756⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182757⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166795 : Forces 14 118 15 [1,3,0,9,14,10,12,6,11,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176913
  decide +kernel

theorem step166796 : Forces 14 118 15 [1,3,0,9,0,10,12,6,11,14,8,5,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step147268 : Forces 14 118 14 [1,3,0,9,0,10,12,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step166793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166794⟩, True.intro⟩, step166795⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166796⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107830 : Forces 14 118 13 [1,3,0,9,0,10,12,6,11,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147268
  decide +kernel

theorem step107831 : Forces 14 118 13 [1,3,0,9,0,10,0,6,11,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step62170 : Forces 14 118 12 [1,3,0,9,0,10,0,6,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step107827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107828⟩, True.intro⟩, step107829⟩, True.intro⟩, step107830⟩, True.intro⟩, True.intro⟩, step107831⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107832 : Forces 14 118 13 [1,3,0,9,0,10,0,6,0,11,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e622394834518828c2),(2,p 0xa94941320e61e314824418820c2),(2,p 0x264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step107833 : Forces 14 118 13 [1,3,12,9,0,10,0,6,0,11,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166797 : Forces 14 118 15 [1,3,0,9,12,10,0,6,0,11,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step166798 : Forces 14 118 15 [1,3,14,9,12,10,0,6,0,11,8,5,2] [] Required := by
  refine collision 1 4 9 13 26 ?_
  decide +kernel

theorem step166799 : Forces 14 118 15 [1,3,0,9,12,10,14,6,0,11,8,5,2] [] Required := by
  refine collision 5 7 9 12 24 ?_
  decide +kernel

theorem step166800 : Forces 14 118 15 [1,3,0,9,12,10,0,6,14,11,8,5,2] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step147269 : Forces 14 118 14 [1,3,0,9,12,10,0,6,0,11,8,5,2] [] Required := by
  refine splitGap ?_ step166797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166798⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166799⟩, True.intro⟩, step166800⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107834 : Forces 14 118 13 [1,3,0,9,12,10,0,6,0,11,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147269
  decide +kernel

theorem step107835 : Forces 14 118 13 [1,3,0,9,0,10,12,6,0,11,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x2e525025271e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step107836 : Forces 14 118 13 [1,3,0,9,0,10,0,6,12,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step62171 : Forces 14 118 12 [1,3,0,9,0,10,0,6,0,11,8,5,2] [] Required := by
  refine splitGap ?_ step107832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107833⟩, True.intro⟩, step107834⟩, True.intro⟩, step107835⟩, True.intro⟩, step107836⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32774 : Forces 14 118 11 [1,3,0,9,0,10,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step62166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62167⟩, True.intro⟩, step62168⟩, True.intro⟩, step62169⟩, True.intro⟩, step62170⟩, step62171⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62172 : Forces 14 118 12 [1,3,0,9,0,0,10,6,0,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step62173 : Forces 14 118 12 [1,3,11,9,0,0,10,6,0,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step107837 : Forces 14 118 13 [1,3,0,9,11,0,10,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step107838 : Forces 14 118 13 [1,3,12,9,11,0,10,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166801 : Forces 14 118 15 [1,3,0,9,11,12,10,6,0,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step166802 : Forces 14 118 15 [1,3,14,9,11,12,10,6,0,0,8,5,2] [] Required := by
  refine collision 2 4 4 6 23 ?_
  decide +kernel

theorem step166803 : Forces 14 118 15 [1,3,0,9,11,12,10,6,14,0,8,5,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step166804 : Forces 14 118 15 [1,3,0,9,11,12,10,6,0,14,8,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step147270 : Forces 14 118 14 [1,3,0,9,11,12,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step166801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166802⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166803⟩, step166804⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107839 : Forces 14 118 13 [1,3,0,9,11,12,10,6,0,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147270
  decide +kernel

theorem step166805 : Forces 14 118 15 [1,3,0,9,11,0,10,6,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step166806 : Forces 14 118 15 [1,3,14,9,11,0,10,6,12,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step185586 : Forces 14 118 18 [1,3,0,9,11,14,10,6,12,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185587 : Forces 14 118 18 [1,3,17,9,11,14,10,6,12,0,8,5,2] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step185588 : Forces 14 118 18 [1,3,0,9,11,14,10,6,12,17,8,5,2] [] Required := by
  refine collision 5 8 9 12 30 ?_
  decide +kernel

theorem step182758 : Forces 14 118 17 [1,3,0,9,11,14,10,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step185586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185587⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185588⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176914 : Forces 14 118 16 [1,3,0,9,11,14,10,6,12,0,8,5,2] [] Required := by
  refine advance 6 8 ?_ step182758
  decide +kernel

theorem step166807 : Forces 14 118 15 [1,3,0,9,11,14,10,6,12,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176914
  decide +kernel

theorem step166808 : Forces 14 118 15 [1,3,0,9,11,0,10,6,12,14,8,5,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step147271 : Forces 14 118 14 [1,3,0,9,11,0,10,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step166805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166806⟩, True.intro⟩, True.intro⟩, step166807⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166808⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107840 : Forces 14 118 13 [1,3,0,9,11,0,10,6,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147271
  decide +kernel

theorem step107841 : Forces 14 118 13 [1,3,0,9,11,0,10,6,0,12,8,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step62174 : Forces 14 118 12 [1,3,0,9,11,0,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step107837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107838⟩, True.intro⟩, True.intro⟩, step107839⟩, True.intro⟩, True.intro⟩, step107840⟩, step107841⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107842 : Forces 14 118 13 [1,3,0,9,0,11,10,6,0,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e252622394834518828c2),(2,p 0xdaa525025271e314824418820c2),(2,p 0x154c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step107843 : Forces 14 118 13 [1,3,12,9,0,11,10,6,0,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step107844 : Forces 14 118 13 [1,3,0,9,12,11,10,6,0,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step166809 : Forces 14 118 15 [1,3,0,9,0,11,10,6,12,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step166810 : Forces 14 118 15 [1,3,14,9,0,11,10,6,12,0,8,5,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step185589 : Forces 14 118 18 [1,3,0,9,14,11,10,6,12,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185590 : Forces 14 118 18 [1,3,17,9,14,11,10,6,12,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step185591 : Forces 14 118 18 [1,3,0,9,14,11,10,6,12,17,8,5,2] [] Required := by
  refine collision 4 6 9 11 25 ?_
  decide +kernel

theorem step182759 : Forces 14 118 17 [1,3,0,9,14,11,10,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step185589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185590⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185591⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176915 : Forces 14 118 16 [1,3,0,9,14,11,10,6,12,0,8,5,2] [] Required := by
  refine advance 6 8 ?_ step182759
  decide +kernel

theorem step166811 : Forces 14 118 15 [1,3,0,9,14,11,10,6,12,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176915
  decide +kernel

theorem step166812 : Forces 14 118 15 [1,3,0,9,0,11,10,6,12,14,8,5,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step147272 : Forces 14 118 14 [1,3,0,9,0,11,10,6,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step166809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166810⟩, True.intro⟩, step166811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166812⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107845 : Forces 14 118 13 [1,3,0,9,0,11,10,6,12,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147272
  decide +kernel

theorem step107846 : Forces 14 118 13 [1,3,0,9,0,11,10,6,0,12,8,5,2] [] Required := by
  refine collision 5 8 9 13 27 ?_
  decide +kernel

theorem step62175 : Forces 14 118 12 [1,3,0,9,0,11,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step107842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107843⟩, True.intro⟩, step107844⟩, True.intro⟩, True.intro⟩, True.intro⟩, step107845⟩, step107846⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62176 : Forces 14 118 12 [1,3,0,9,0,0,10,6,11,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x529434529418c6)] ?_
  decide +kernel

theorem step107847 : Forces 14 118 13 [1,3,0,9,0,0,10,6,0,11,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step107848 : Forces 14 118 13 [1,3,12,9,0,0,10,6,0,11,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166813 : Forces 14 118 15 [1,3,0,9,12,0,10,6,0,11,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step166814 : Forces 14 118 15 [1,3,14,9,12,0,10,6,0,11,8,5,2] [] Required := by
  refine collision 1 4 9 13 26 ?_
  decide +kernel

theorem step166815 : Forces 14 118 15 [1,3,0,9,12,14,10,6,0,11,8,5,2] [] Required := by
  refine collision 4 6 9 13 26 ?_
  decide +kernel

theorem step166816 : Forces 14 118 15 [1,3,0,9,12,0,10,6,14,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step147273 : Forces 14 118 14 [1,3,0,9,12,0,10,6,0,11,8,5,2] [] Required := by
  refine splitGap ?_ step166813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166814⟩, True.intro⟩, True.intro⟩, step166815⟩, True.intro⟩, True.intro⟩, step166816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107849 : Forces 14 118 13 [1,3,0,9,12,0,10,6,0,11,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147273
  decide +kernel

theorem step107850 : Forces 14 118 13 [1,3,0,9,0,12,10,6,0,11,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x2e525025271e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step107851 : Forces 14 118 13 [1,3,0,9,0,0,10,6,12,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step62177 : Forces 14 118 12 [1,3,0,9,0,0,10,6,0,11,8,5,2] [] Required := by
  refine splitGap ?_ step107847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107848⟩, True.intro⟩, step107849⟩, step107850⟩, True.intro⟩, True.intro⟩, step107851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32775 : Forces 14 118 11 [1,3,0,9,0,0,10,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step62172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62173⟩, True.intro⟩, step62174⟩, step62175⟩, True.intro⟩, True.intro⟩, step62176⟩, step62177⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62178 : Forces 14 118 12 [1,3,0,9,0,0,0,6,10,0,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step62179 : Forces 14 118 12 [1,3,11,9,0,0,0,6,10,0,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step107852 : Forces 14 118 13 [1,3,0,9,11,0,0,6,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step107853 : Forces 14 118 13 [1,3,12,9,11,0,0,6,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166817 : Forces 14 118 15 [1,3,0,9,11,12,0,6,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step166818 : Forces 14 118 15 [1,3,14,9,11,12,0,6,10,0,8,5,2] [] Required := by
  refine collision 2 4 4 6 23 ?_
  decide +kernel

theorem step166819 : Forces 14 118 15 [1,3,0,9,11,12,14,6,10,0,8,5,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step166820 : Forces 14 118 15 [1,3,0,9,11,12,0,6,10,14,8,5,2] [] Required := by
  refine collision 3 6 8 11 32 ?_
  decide +kernel

theorem step147274 : Forces 14 118 14 [1,3,0,9,11,12,0,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step166817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166818⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166819⟩, True.intro⟩, True.intro⟩, step166820⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107854 : Forces 14 118 13 [1,3,0,9,11,12,0,6,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147274
  decide +kernel

theorem step166821 : Forces 14 118 15 [1,3,0,9,11,0,12,6,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step166822 : Forces 14 118 15 [1,3,14,9,11,0,12,6,10,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step185592 : Forces 14 118 18 [1,3,0,9,11,14,12,6,10,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185593 : Forces 14 118 18 [1,3,17,9,11,14,12,6,10,0,8,5,2] [] Required := by
  refine collision 2 4 5 7 26 ?_
  decide +kernel

theorem step185594 : Forces 14 118 18 [1,3,0,9,11,14,12,6,10,17,8,5,2] [] Required := by
  refine collision 5 8 9 13 32 ?_
  decide +kernel

theorem step182760 : Forces 14 118 17 [1,3,0,9,11,14,12,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step185592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185593⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185594⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176916 : Forces 14 118 16 [1,3,0,9,11,14,12,6,10,0,8,5,2] [] Required := by
  refine advance 7 9 ?_ step182760
  decide +kernel

theorem step166823 : Forces 14 118 15 [1,3,0,9,11,14,12,6,10,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176916
  decide +kernel

theorem step166824 : Forces 14 118 15 [1,3,0,9,11,0,12,6,10,14,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step147275 : Forces 14 118 14 [1,3,0,9,11,0,12,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step166821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166822⟩, True.intro⟩, True.intro⟩, step166823⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166824⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107855 : Forces 14 118 13 [1,3,0,9,11,0,12,6,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147275
  decide +kernel

theorem step107856 : Forces 14 118 13 [1,3,0,9,11,0,0,6,10,12,8,5,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step62180 : Forces 14 118 12 [1,3,0,9,11,0,0,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step107852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107853⟩, True.intro⟩, True.intro⟩, step107854⟩, step107855⟩, True.intro⟩, True.intro⟩, step107856⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107857 : Forces 14 118 13 [1,3,0,9,0,11,0,6,10,0,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step107858 : Forces 14 118 13 [1,3,12,9,0,11,0,6,10,0,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step166825 : Forces 14 118 15 [1,3,0,9,12,11,0,6,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step166826 : Forces 14 118 15 [1,3,14,9,12,11,0,6,10,0,8,5,2] [] Required := by
  refine collision 2 4 4 6 23 ?_
  decide +kernel

theorem step185595 : Forces 14 118 18 [1,3,0,9,12,11,14,6,10,0,8,5,2] [17] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step185596 : Forces 14 118 18 [1,3,17,9,12,11,14,6,10,0,8,5,2] [] Required := by
  refine collision 0 4 6 9 30 ?_
  decide +kernel

theorem step185597 : Forces 14 118 18 [1,3,0,9,12,11,14,6,10,17,8,5,2] [] Required := by
  refine collision 3 6 9 13 32 ?_
  decide +kernel

theorem step182761 : Forces 14 118 17 [1,3,0,9,12,11,14,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step185595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step185596⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185597⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176917 : Forces 14 118 16 [1,3,0,9,12,11,14,6,10,0,8,5,2] [] Required := by
  refine advance 7 9 ?_ step182761
  decide +kernel

theorem step166827 : Forces 14 118 15 [1,3,0,9,12,11,14,6,10,0,8,5,2] [] Required := by
  refine advance 10 13 ?_ step176917
  decide +kernel

theorem step166828 : Forces 14 118 15 [1,3,0,9,12,11,0,6,10,14,8,5,2] [] Required := by
  refine collision 3 6 8 11 32 ?_
  decide +kernel

theorem step147276 : Forces 14 118 14 [1,3,0,9,12,11,0,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step166825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166826⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166827⟩, True.intro⟩, True.intro⟩, step166828⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107859 : Forces 14 118 13 [1,3,0,9,12,11,0,6,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147276
  decide +kernel

theorem step166829 : Forces 14 118 15 [1,3,0,9,0,11,12,6,10,0,8,5,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step166830 : Forces 14 118 15 [1,3,14,9,0,11,12,6,10,0,8,5,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step166831 : Forces 14 118 15 [1,3,0,9,14,11,12,6,10,0,8,5,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step166832 : Forces 14 118 15 [1,3,0,9,0,11,12,6,10,14,8,5,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step147277 : Forces 14 118 14 [1,3,0,9,0,11,12,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step166829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166830⟩, True.intro⟩, step166831⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166832⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step107860 : Forces 14 118 13 [1,3,0,9,0,11,12,6,10,0,8,5,2] [] Required := by
  refine advance 10 12 ?_ step147277
  decide +kernel

theorem step107861 : Forces 14 118 13 [1,3,0,9,0,11,0,6,10,12,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step62181 : Forces 14 118 12 [1,3,0,9,0,11,0,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step107857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107858⟩, True.intro⟩, step107859⟩, True.intro⟩, step107860⟩, True.intro⟩, True.intro⟩, step107861⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62182 : Forces 14 118 12 [1,3,0,9,0,0,11,6,10,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x529434529418c6)] ?_
  decide +kernel

theorem step62183 : Forces 14 118 12 [1,3,0,9,0,0,0,6,10,11,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step32776 : Forces 14 118 11 [1,3,0,9,0,0,0,6,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step62178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62179⟩, True.intro⟩, step62180⟩, step62181⟩, step62182⟩, True.intro⟩, True.intro⟩, step62183⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62184 : Forces 14 118 12 [1,3,0,9,0,0,0,6,0,10,8,5,2] [11] Required := by
  refine priced 58 [(4,p 0x1b2d282a9a2394834518828c2),(2,p 0x1529282689e314824418820c2),(2,p 0x4c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step62185 : Forces 14 118 12 [1,3,11,9,0,0,0,6,0,10,8,5,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step107862 : Forces 14 118 13 [1,3,0,9,11,0,0,6,0,10,8,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9694154c8314398834518828c2),(2,p 0xa949413447314318824418820c2),(2,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step107863 : Forces 14 118 13 [1,3,12,9,11,0,0,6,0,10,8,5,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step107864 : Forces 14 118 13 [1,3,0,9,11,12,0,6,0,10,8,5,2] [] Required := by
  refine collision 4 6 9 12 23 ?_
  decide +kernel

theorem step107865 : Forces 14 118 13 [1,3,0,9,11,0,12,6,0,10,8,5,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step107866 : Forces 14 118 13 [1,3,0,9,11,0,0,6,12,10,8,5,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step62186 : Forces 14 118 12 [1,3,0,9,11,0,0,6,0,10,8,5,2] [] Required := by
  refine splitGap ?_ step107862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step107863⟩, True.intro⟩, True.intro⟩, step107864⟩, step107865⟩, True.intro⟩, step107866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62187 : Forces 14 118 12 [1,3,0,9,0,11,0,6,0,10,8,5,2] [] Required := by
  refine priced 6 [(1,p 0xb94941320e61e314824418820c2)] ?_
  decide +kernel

theorem step62188 : Forces 14 118 12 [1,3,0,9,0,0,11,6,0,10,8,5,2] [] Required := by
  refine priced 6 [(1,p 0xb94940949c89e314824418820c2)] ?_
  decide +kernel

theorem step62189 : Forces 14 118 12 [1,3,0,9,0,0,0,6,11,10,8,5,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step32777 : Forces 14 118 11 [1,3,0,9,0,0,0,6,0,10,8,5,2] [] Required := by
  refine splitGap ?_ step62184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62185⟩, True.intro⟩, step62186⟩, step62187⟩, step62188⟩, True.intro⟩, step62189⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17530 : Forces 14 118 10 [1,3,0,9,0,0,0,6,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step32771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32772⟩, True.intro⟩, step32773⟩, step32774⟩, step32775⟩, True.intro⟩, step32776⟩, step32777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
