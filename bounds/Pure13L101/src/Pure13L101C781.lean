import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31702 : Forces 13 101 9 [1,3,0,5,0,6,7,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e25062239482c518828c2),(1,p 0xcb2ca64a0e21061e314824418820c2),(1,p 0x6594d321071a29481c318818c2)] ?_
  decide +kernel

theorem step31703 : Forces 13 101 9 [1,3,8,5,0,6,7,0,0,0,0,2] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step31704 : Forces 13 101 9 [1,3,0,5,8,6,7,0,0,0,0,2] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step67126 : Forces 13 101 10 [1,3,0,5,0,6,7,8,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step67127 : Forces 13 101 10 [1,3,9,5,0,6,7,8,0,0,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step67128 : Forces 13 101 10 [1,3,0,5,9,6,7,8,0,0,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step122792 : Forces 13 101 11 [1,3,0,5,0,6,7,8,9,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0xcb2629231482239482c518828c2),(1,p 0x65931491e314824418820c2),(1,p 0x19314a1a29481c318818c2)] ?_
  decide +kernel

theorem step122793 : Forces 13 101 11 [1,3,10,5,0,6,7,8,9,0,0,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step122794 : Forces 13 101 11 [1,3,0,5,10,6,7,8,9,0,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step122795 : Forces 13 101 11 [1,3,0,5,0,6,7,8,9,10,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d231682239482c518828c2),(666,p 0x3262d431691e314824418820c2)] ?_
  decide +kernel

theorem step196381 : Forces 13 101 12 [1,3,0,5,0,6,7,8,9,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step196382 : Forces 13 101 12 [1,3,11,5,0,6,7,8,9,0,10,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step196383 : Forces 13 101 12 [1,3,0,5,11,6,7,8,9,0,10,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step196384 : Forces 13 101 12 [1,3,0,5,0,6,7,8,9,11,10,2] [] Required := by
  refine collision 5 8 9 11 21 ?_
  decide +kernel

theorem step122796 : Forces 13 101 11 [1,3,0,5,0,6,7,8,9,0,10,2] [] Required := by
  refine splitGap ?_ step196381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196382⟩, True.intro⟩, step196383⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67129 : Forces 13 101 10 [1,3,0,5,0,6,7,8,9,0,0,2] [] Required := by
  refine splitGap ?_ step122792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122793⟩, True.intro⟩, step122794⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122795⟩, step122796⟩, True.intro⟩
  decide +kernel

theorem step122797 : Forces 13 101 11 [1,3,0,5,0,6,7,8,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step122798 : Forces 13 101 11 [1,3,10,5,0,6,7,8,0,9,0,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step122799 : Forces 13 101 11 [1,3,0,5,10,6,7,8,0,9,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step122800 : Forces 13 101 11 [1,3,0,5,0,6,7,8,10,9,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d231682239482c518828c2),(666,p 0x3262d431691e314824418820c2)] ?_
  decide +kernel

theorem step122801 : Forces 13 101 11 [1,3,0,5,0,6,7,8,0,9,10,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step67130 : Forces 13 101 10 [1,3,0,5,0,6,7,8,0,9,0,2] [] Required := by
  refine splitGap ?_ step122797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122798⟩, True.intro⟩, step122799⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122800⟩, True.intro⟩, step122801⟩, True.intro⟩
  decide +kernel

theorem step122802 : Forces 13 101 11 [1,3,0,5,0,6,7,8,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step122803 : Forces 13 101 11 [1,3,10,5,0,6,7,8,0,0,9,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step122804 : Forces 13 101 11 [1,3,0,5,10,6,7,8,0,0,9,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step285626 : Forces 13 101 13 [1,3,0,5,0,6,7,8,10,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step285627 : Forces 13 101 13 [1,3,12,5,0,6,7,8,10,0,9,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step285628 : Forces 13 101 13 [1,3,0,5,12,6,7,8,10,0,9,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step285629 : Forces 13 101 13 [1,3,0,5,0,6,7,8,10,12,9,2] [] Required := by
  refine collision 5 8 9 11 21 ?_
  decide +kernel

theorem step196385 : Forces 13 101 12 [1,3,0,5,0,6,7,8,10,0,9,2] [] Required := by
  refine splitGap ?_ step285626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285627⟩, True.intro⟩, step285628⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122805 : Forces 13 101 11 [1,3,0,5,0,6,7,8,10,0,9,2] [] Required := by
  refine advance 10 12 ?_ step196385
  decide +kernel

theorem step122806 : Forces 13 101 11 [1,3,0,5,0,6,7,8,0,10,9,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step67131 : Forces 13 101 10 [1,3,0,5,0,6,7,8,0,0,9,2] [] Required := by
  refine splitGap ?_ step122802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122803⟩, True.intro⟩, step122804⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122805⟩, step122806⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31705 : Forces 13 101 9 [1,3,0,5,0,6,7,8,0,0,0,2] [] Required := by
  refine splitGap ?_ step67126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67127⟩, True.intro⟩, step67128⟩, True.intro⟩, True.intro⟩, True.intro⟩, step67129⟩, step67130⟩, step67131⟩, True.intro⟩
  decide +kernel

theorem step67132 : Forces 13 101 10 [1,3,0,5,0,6,7,0,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062239482c518828c2),(1,p 0x6593149264a0e21061e314824418820c2),(1,p 0xc98a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step67133 : Forces 13 101 10 [1,3,9,5,0,6,7,0,8,0,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step67134 : Forces 13 101 10 [1,3,0,5,9,6,7,0,8,0,0,2] [] Required := by
  refine priced 10006 [(541,p 0x32c98a4992d071483094144a083c718838c2),(270,p 0xcb262924c941c420c2c418820c2),(1892,p 0x2e5294)] ?_
  decide +kernel

theorem step122807 : Forces 13 101 11 [1,3,0,5,0,6,7,9,8,0,0,2] [10] Required := by
  refine priced 18 [(1,p 0xcb2629231482239482c518828c2),(1,p 0x65931491e314824418820c2),(1,p 0x19314a1a29481c318818c2)] ?_
  decide +kernel

theorem step122808 : Forces 13 101 11 [1,3,10,5,0,6,7,9,8,0,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step122809 : Forces 13 101 11 [1,3,0,5,10,6,7,9,8,0,0,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step122810 : Forces 13 101 11 [1,3,0,5,0,6,7,9,8,10,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d231682239482c518828c2),(666,p 0x3262d431691e314824418820c2)] ?_
  decide +kernel

theorem step196386 : Forces 13 101 12 [1,3,0,5,0,6,7,9,8,0,10,2] [11] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step196387 : Forces 13 101 12 [1,3,11,5,0,6,7,9,8,0,10,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step196388 : Forces 13 101 12 [1,3,0,5,11,6,7,9,8,0,10,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step196389 : Forces 13 101 12 [1,3,0,5,0,6,7,9,8,11,10,2] [] Required := by
  refine priced 9997 [(256,p 0x2649483c618830c2),(1026,p 0x1e314824418820c2),(513,p 0x529418c6)] ?_
  decide +kernel

theorem step122811 : Forces 13 101 11 [1,3,0,5,0,6,7,9,8,0,10,2] [] Required := by
  refine splitGap ?_ step196386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196387⟩, True.intro⟩, step196388⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67135 : Forces 13 101 10 [1,3,0,5,0,6,7,9,8,0,0,2] [] Required := by
  refine splitGap ?_ step122807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122808⟩, True.intro⟩, step122809⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122810⟩, step122811⟩, True.intro⟩
  decide +kernel

theorem step67136 : Forces 13 101 10 [1,3,0,5,0,6,7,0,8,9,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step122812 : Forces 13 101 11 [1,3,0,5,0,6,7,0,8,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step122813 : Forces 13 101 11 [1,3,10,5,0,6,7,0,8,0,9,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step285630 : Forces 13 101 13 [1,3,0,5,10,6,7,0,8,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step285631 : Forces 13 101 13 [1,3,12,5,10,6,7,0,8,0,9,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step285632 : Forces 13 101 13 [1,3,0,5,10,6,7,12,8,0,9,2] [] Required := by
  refine priced 10000 [(455,p 0xc98a48c520528e34618830c2),(454,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step285633 : Forces 13 101 13 [1,3,0,5,10,6,7,0,8,12,9,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step196390 : Forces 13 101 12 [1,3,0,5,10,6,7,0,8,0,9,2] [] Required := by
  refine splitGap ?_ step285630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285631⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285632⟩, True.intro⟩, step285633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122814 : Forces 13 101 11 [1,3,0,5,10,6,7,0,8,0,9,2] [] Required := by
  refine advance 10 12 ?_ step196390
  decide +kernel

theorem step285634 : Forces 13 101 13 [1,3,0,5,0,6,7,10,8,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step285635 : Forces 13 101 13 [1,3,12,5,0,6,7,10,8,0,9,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step285636 : Forces 13 101 13 [1,3,0,5,12,6,7,10,8,0,9,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step285637 : Forces 13 101 13 [1,3,0,5,0,6,7,10,8,12,9,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step196391 : Forces 13 101 12 [1,3,0,5,0,6,7,10,8,0,9,2] [] Required := by
  refine splitGap ?_ step285634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285635⟩, True.intro⟩, step285636⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122815 : Forces 13 101 11 [1,3,0,5,0,6,7,10,8,0,9,2] [] Required := by
  refine advance 10 12 ?_ step196391
  decide +kernel

theorem step285638 : Forces 13 101 13 [1,3,0,5,0,6,7,0,8,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step285639 : Forces 13 101 13 [1,3,12,5,0,6,7,0,8,10,9,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step285640 : Forces 13 101 13 [1,3,0,5,12,6,7,0,8,10,9,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step285641 : Forces 13 101 13 [1,3,0,5,0,6,7,12,8,10,9,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step196392 : Forces 13 101 12 [1,3,0,5,0,6,7,0,8,10,9,2] [] Required := by
  refine splitGap ?_ step285638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285639⟩, True.intro⟩, step285640⟩, True.intro⟩, True.intro⟩, step285641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122816 : Forces 13 101 11 [1,3,0,5,0,6,7,0,8,10,9,2] [] Required := by
  refine advance 10 12 ?_ step196392
  decide +kernel

theorem step67137 : Forces 13 101 10 [1,3,0,5,0,6,7,0,8,0,9,2] [] Required := by
  refine splitGap ?_ step122812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122813⟩, True.intro⟩, step122814⟩, True.intro⟩, True.intro⟩, step122815⟩, True.intro⟩, step122816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31706 : Forces 13 101 9 [1,3,0,5,0,6,7,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step67132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67133⟩, True.intro⟩, step67134⟩, True.intro⟩, True.intro⟩, step67135⟩, True.intro⟩, step67136⟩, step67137⟩, True.intro⟩
  decide +kernel

theorem step67138 : Forces 13 101 10 [1,3,0,5,0,6,7,0,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step67139 : Forces 13 101 10 [1,3,9,5,0,6,7,0,0,8,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step122817 : Forces 13 101 11 [1,3,0,5,9,6,7,0,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step122818 : Forces 13 101 11 [1,3,10,5,9,6,7,0,0,8,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step122819 : Forces 13 101 11 [1,3,0,5,9,6,7,10,0,8,0,2] [] Required := by
  refine priced 10005 [(190,p 0x19316a326250312718930a49452483c718838c2),(477,p 0xc98b519312814938a4984a4a3c718838c2)] ?_
  decide +kernel

theorem step122820 : Forces 13 101 11 [1,3,0,5,9,6,7,0,10,8,0,2] [] Required := by
  refine priced 10002 [(278,p 0x19316a18b499310714830a4144a083c718838c2),(833,p 0x64c5a862d254941c420c2c418820c2)] ?_
  decide +kernel

theorem step122821 : Forces 13 101 11 [1,3,0,5,9,6,7,0,0,8,10,2] [] Required := by
  refine collision 3 6 9 12 20 ?_
  decide +kernel

theorem step67140 : Forces 13 101 10 [1,3,0,5,9,6,7,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step122817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122818⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122819⟩, step122820⟩, True.intro⟩, step122821⟩, True.intro⟩
  decide +kernel

theorem step122822 : Forces 13 101 11 [1,3,0,5,0,6,7,9,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step122823 : Forces 13 101 11 [1,3,10,5,0,6,7,9,0,8,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step122824 : Forces 13 101 11 [1,3,0,5,10,6,7,9,0,8,0,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step122825 : Forces 13 101 11 [1,3,0,5,0,6,7,9,10,8,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d231682239482c518828c2),(666,p 0x3262d431691e314824418820c2)] ?_
  decide +kernel

theorem step196393 : Forces 13 101 12 [1,3,0,5,0,6,7,9,0,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step196394 : Forces 13 101 12 [1,3,11,5,0,6,7,9,0,8,10,2] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step196395 : Forces 13 101 12 [1,3,0,5,11,6,7,9,0,8,10,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step196396 : Forces 13 101 12 [1,3,0,5,0,6,7,9,11,8,10,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step122826 : Forces 13 101 11 [1,3,0,5,0,6,7,9,0,8,10,2] [] Required := by
  refine splitGap ?_ step196393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196394⟩, True.intro⟩, step196395⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196396⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67141 : Forces 13 101 10 [1,3,0,5,0,6,7,9,0,8,0,2] [] Required := by
  refine splitGap ?_ step122822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122823⟩, True.intro⟩, step122824⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122825⟩, True.intro⟩, step122826⟩, True.intro⟩
  decide +kernel

theorem step67142 : Forces 13 101 10 [1,3,0,5,0,6,7,0,9,8,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step122827 : Forces 13 101 11 [1,3,0,5,0,6,7,0,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step122828 : Forces 13 101 11 [1,3,10,5,0,6,7,0,0,8,9,2] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step285642 : Forces 13 101 13 [1,3,0,5,10,6,7,0,0,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step285643 : Forces 13 101 13 [1,3,12,5,10,6,7,0,0,8,9,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step285644 : Forces 13 101 13 [1,3,0,5,10,6,7,12,0,8,9,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step413032 : Forces 13 101 15 [1,3,0,5,10,6,7,0,12,8,9,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step413033 : Forces 13 101 15 [1,3,14,5,10,6,7,0,12,8,9,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step413034 : Forces 13 101 15 [1,3,0,5,10,6,7,14,12,8,9,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step366773 : Forces 13 101 14 [1,3,0,5,10,6,7,0,12,8,9,2] [] Required := by
  refine splitGap ?_ step413032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413033⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413034⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285645 : Forces 13 101 13 [1,3,0,5,10,6,7,0,12,8,9,2] [] Required := by
  refine advance 5 7 ?_ step366773
  decide +kernel

theorem step196397 : Forces 13 101 12 [1,3,0,5,10,6,7,0,0,8,9,2] [] Required := by
  refine splitGap ?_ step285642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285643⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285644⟩, step285645⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122829 : Forces 13 101 11 [1,3,0,5,10,6,7,0,0,8,9,2] [] Required := by
  refine advance 10 12 ?_ step196397
  decide +kernel

theorem step122830 : Forces 13 101 11 [1,3,0,5,0,6,7,10,0,8,9,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step285646 : Forces 13 101 13 [1,3,0,5,0,6,7,0,10,8,9,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step285647 : Forces 13 101 13 [1,3,12,5,0,6,7,0,10,8,9,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step285648 : Forces 13 101 13 [1,3,0,5,12,6,7,0,10,8,9,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step285649 : Forces 13 101 13 [1,3,0,5,0,6,7,12,10,8,9,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step196398 : Forces 13 101 12 [1,3,0,5,0,6,7,0,10,8,9,2] [] Required := by
  refine splitGap ?_ step285646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285647⟩, True.intro⟩, step285648⟩, True.intro⟩, True.intro⟩, step285649⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122831 : Forces 13 101 11 [1,3,0,5,0,6,7,0,10,8,9,2] [] Required := by
  refine advance 10 12 ?_ step196398
  decide +kernel

theorem step67143 : Forces 13 101 10 [1,3,0,5,0,6,7,0,0,8,9,2] [] Required := by
  refine splitGap ?_ step122827 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122828⟩, True.intro⟩, step122829⟩, True.intro⟩, True.intro⟩, step122830⟩, step122831⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31707 : Forces 13 101 9 [1,3,0,5,0,6,7,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step67138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67139⟩, True.intro⟩, step67140⟩, True.intro⟩, True.intro⟩, step67141⟩, step67142⟩, True.intro⟩, step67143⟩, True.intro⟩
  decide +kernel

theorem step67144 : Forces 13 101 10 [1,3,0,5,0,6,7,0,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step67145 : Forces 13 101 10 [1,3,9,5,0,6,7,0,0,0,8,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step196399 : Forces 13 101 12 [1,3,0,5,9,6,7,0,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step196400 : Forces 13 101 12 [1,3,11,5,9,6,7,0,0,0,8,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step196401 : Forces 13 101 12 [1,3,0,5,9,6,7,11,0,0,8,2] [] Required := by
  refine priced 16 [(1,p 0x32c94940949c4a4c34518828c2),(1,p 0xcaa4a5024418820c2),(5,p 0x2a4a52)] ?_
  decide +kernel

theorem step285650 : Forces 13 101 13 [1,3,0,5,9,6,7,0,11,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step285651 : Forces 13 101 13 [1,3,12,5,9,6,7,0,11,0,8,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step285652 : Forces 13 101 13 [1,3,0,5,9,6,7,12,11,0,8,2] [] Required := by
  refine priced 10002 [(256,p 0xc98a48c520528e34618830c2),(770,p 0x64c52452902c518828c2),(2051,p 0x5294)] ?_
  decide +kernel

theorem step285653 : Forces 13 101 13 [1,3,0,5,9,6,7,0,11,12,8,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step196402 : Forces 13 101 12 [1,3,0,5,9,6,7,0,11,0,8,2] [] Required := by
  refine splitGap ?_ step285650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285651⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285652⟩, True.intro⟩, step285653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285654 : Forces 13 101 13 [1,3,0,5,9,6,7,0,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step285655 : Forces 13 101 13 [1,3,12,5,9,6,7,0,0,11,8,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step285656 : Forces 13 101 13 [1,3,0,5,9,6,7,12,0,11,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step445835 : Forces 13 101 17 [1,3,0,5,9,6,7,0,12,11,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step445836 : Forces 13 101 17 [1,3,16,5,9,6,7,0,12,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step445837 : Forces 13 101 17 [1,3,0,5,9,6,7,16,12,11,8,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step436134 : Forces 13 101 16 [1,3,0,5,9,6,7,0,12,11,8,2] [] Required := by
  refine splitGap ?_ step445835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445836⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445837⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step413035 : Forces 13 101 15 [1,3,0,5,9,6,7,0,12,11,8,2] [] Required := by
  refine advance 4 6 ?_ step436134
  decide +kernel

theorem step366774 : Forces 13 101 14 [1,3,0,5,9,6,7,0,12,11,8,2] [] Required := by
  refine advance 3 5 ?_ step413035
  decide +kernel

theorem step285657 : Forces 13 101 13 [1,3,0,5,9,6,7,0,12,11,8,2] [] Required := by
  refine advance 5 7 ?_ step366774
  decide +kernel

theorem step196403 : Forces 13 101 12 [1,3,0,5,9,6,7,0,0,11,8,2] [] Required := by
  refine splitGap ?_ step285654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285655⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285656⟩, step285657⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122832 : Forces 13 101 11 [1,3,0,5,9,6,7,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step196399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196400⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196401⟩, step196402⟩, step196403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67146 : Forces 13 101 10 [1,3,0,5,9,6,7,0,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step122832
  decide +kernel

theorem step196404 : Forces 13 101 12 [1,3,0,5,0,6,7,9,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step196405 : Forces 13 101 12 [1,3,11,5,0,6,7,9,0,0,8,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step196406 : Forces 13 101 12 [1,3,0,5,11,6,7,9,0,0,8,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step285658 : Forces 13 101 13 [1,3,0,5,0,6,7,9,11,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step285659 : Forces 13 101 13 [1,3,12,5,0,6,7,9,11,0,8,2] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step285660 : Forces 13 101 13 [1,3,0,5,12,6,7,9,11,0,8,2] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c3c618830c2)] ?_
  decide +kernel

theorem step285661 : Forces 13 101 13 [1,3,0,5,0,6,7,9,11,12,8,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step196407 : Forces 13 101 12 [1,3,0,5,0,6,7,9,11,0,8,2] [] Required := by
  refine splitGap ?_ step285658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285659⟩, True.intro⟩, step285660⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285662 : Forces 13 101 13 [1,3,0,5,0,6,7,9,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step285663 : Forces 13 101 13 [1,3,12,5,0,6,7,9,0,11,8,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step413036 : Forces 13 101 15 [1,3,0,5,12,6,7,9,0,11,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413037 : Forces 13 101 15 [1,3,14,5,12,6,7,9,0,11,8,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step413038 : Forces 13 101 15 [1,3,0,5,12,6,7,9,14,11,8,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step366775 : Forces 13 101 14 [1,3,0,5,12,6,7,9,0,11,8,2] [] Required := by
  refine splitGap ?_ step413036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413037⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413038⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285664 : Forces 13 101 13 [1,3,0,5,12,6,7,9,0,11,8,2] [] Required := by
  refine advance 5 7 ?_ step366775
  decide +kernel

theorem step285665 : Forces 13 101 13 [1,3,0,5,0,6,7,9,12,11,8,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step196408 : Forces 13 101 12 [1,3,0,5,0,6,7,9,0,11,8,2] [] Required := by
  refine splitGap ?_ step285662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285663⟩, True.intro⟩, step285664⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285665⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122833 : Forces 13 101 11 [1,3,0,5,0,6,7,9,0,0,8,2] [] Required := by
  refine splitGap ?_ step196404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196405⟩, True.intro⟩, step196406⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196407⟩, step196408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67147 : Forces 13 101 10 [1,3,0,5,0,6,7,9,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step122833
  decide +kernel

theorem step196409 : Forces 13 101 12 [1,3,0,5,0,6,7,0,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step196410 : Forces 13 101 12 [1,3,11,5,0,6,7,0,9,0,8,2] [] Required := by
  refine priced 10 [(1,p 0x193149264a0e21061e3148),(1,p 0x192949264a0e21061e3148)] ?_
  decide +kernel

theorem step285666 : Forces 13 101 13 [1,3,0,5,11,6,7,0,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step285667 : Forces 13 101 13 [1,3,12,5,11,6,7,0,9,0,8,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step413039 : Forces 13 101 15 [1,3,0,5,11,6,7,12,9,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413040 : Forces 13 101 15 [1,3,14,5,11,6,7,12,9,0,8,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step413041 : Forces 13 101 15 [1,3,0,5,11,6,7,12,9,14,8,2] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step366776 : Forces 13 101 14 [1,3,0,5,11,6,7,12,9,0,8,2] [] Required := by
  refine splitGap ?_ step413039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413040⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285668 : Forces 13 101 13 [1,3,0,5,11,6,7,12,9,0,8,2] [] Required := by
  refine advance 5 7 ?_ step366776
  decide +kernel

theorem step285669 : Forces 13 101 13 [1,3,0,5,11,6,7,0,9,12,8,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step196411 : Forces 13 101 12 [1,3,0,5,11,6,7,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step285666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285667⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285668⟩, True.intro⟩, step285669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285670 : Forces 13 101 13 [1,3,0,5,0,6,7,11,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step285671 : Forces 13 101 13 [1,3,12,5,0,6,7,11,9,0,8,2] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step285672 : Forces 13 101 13 [1,3,0,5,12,6,7,11,9,0,8,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step285673 : Forces 13 101 13 [1,3,0,5,0,6,7,11,9,12,8,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step196412 : Forces 13 101 12 [1,3,0,5,0,6,7,11,9,0,8,2] [] Required := by
  refine splitGap ?_ step285670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285671⟩, True.intro⟩, step285672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285674 : Forces 13 101 13 [1,3,0,5,0,6,7,0,9,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step285675 : Forces 13 101 13 [1,3,12,5,0,6,7,0,9,11,8,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step285676 : Forces 13 101 13 [1,3,0,5,12,6,7,0,9,11,8,2] [] Required := by
  refine collision 3 7 8 12 30 ?_
  decide +kernel

theorem step285677 : Forces 13 101 13 [1,3,0,5,0,6,7,12,9,11,8,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step196413 : Forces 13 101 12 [1,3,0,5,0,6,7,0,9,11,8,2] [] Required := by
  refine splitGap ?_ step285674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285675⟩, True.intro⟩, step285676⟩, True.intro⟩, True.intro⟩, step285677⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122834 : Forces 13 101 11 [1,3,0,5,0,6,7,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step196409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196410⟩, True.intro⟩, step196411⟩, True.intro⟩, True.intro⟩, step196412⟩, True.intro⟩, step196413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67148 : Forces 13 101 10 [1,3,0,5,0,6,7,0,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step122834
  decide +kernel

theorem step196414 : Forces 13 101 12 [1,3,0,5,0,6,7,0,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step196415 : Forces 13 101 12 [1,3,11,5,0,6,7,0,0,9,8,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step196416 : Forces 13 101 12 [1,3,0,5,11,6,7,0,0,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step285678 : Forces 13 101 13 [1,3,0,5,0,6,7,11,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step285679 : Forces 13 101 13 [1,3,12,5,0,6,7,11,0,9,8,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step285680 : Forces 13 101 13 [1,3,0,5,12,6,7,11,0,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step413042 : Forces 13 101 15 [1,3,0,5,0,6,7,11,12,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step413043 : Forces 13 101 15 [1,3,14,5,0,6,7,11,12,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step413044 : Forces 13 101 15 [1,3,0,5,14,6,7,11,12,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step366777 : Forces 13 101 14 [1,3,0,5,0,6,7,11,12,9,8,2] [] Required := by
  refine splitGap ?_ step413042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413043⟩, True.intro⟩, step413044⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285681 : Forces 13 101 13 [1,3,0,5,0,6,7,11,12,9,8,2] [] Required := by
  refine advance 5 7 ?_ step366777
  decide +kernel

theorem step196417 : Forces 13 101 12 [1,3,0,5,0,6,7,11,0,9,8,2] [] Required := by
  refine splitGap ?_ step285678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285679⟩, True.intro⟩, step285680⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285681⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285682 : Forces 13 101 13 [1,3,0,5,0,6,7,0,11,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step285683 : Forces 13 101 13 [1,3,12,5,0,6,7,0,11,9,8,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step285684 : Forces 13 101 13 [1,3,0,5,12,6,7,0,11,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step285685 : Forces 13 101 13 [1,3,0,5,0,6,7,12,11,9,8,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step196418 : Forces 13 101 12 [1,3,0,5,0,6,7,0,11,9,8,2] [] Required := by
  refine splitGap ?_ step285682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285683⟩, True.intro⟩, step285684⟩, True.intro⟩, True.intro⟩, step285685⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122835 : Forces 13 101 11 [1,3,0,5,0,6,7,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step196414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196415⟩, True.intro⟩, step196416⟩, True.intro⟩, True.intro⟩, step196417⟩, step196418⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67149 : Forces 13 101 10 [1,3,0,5,0,6,7,0,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step122835
  decide +kernel

theorem step31708 : Forces 13 101 9 [1,3,0,5,0,6,7,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step67144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step67145⟩, True.intro⟩, step67146⟩, True.intro⟩, True.intro⟩, step67147⟩, step67148⟩, step67149⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14342 : Forces 13 101 8 [1,3,0,5,0,6,7,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step31702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31703⟩, True.intro⟩, step31704⟩, True.intro⟩, True.intro⟩, step31705⟩, step31706⟩, step31707⟩, step31708⟩, True.intro⟩
  decide +kernel

end Pure13L101
