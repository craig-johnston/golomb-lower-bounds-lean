import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step65121 : Forces 13 101 10 [1,7,0,0,4,0,6,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step119805 : Forces 13 101 11 [1,7,9,0,4,0,6,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step119806 : Forces 13 101 11 [1,7,9,10,4,0,6,0,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x32ca64a0e4473143188)] ?_
  decide +kernel

theorem step119807 : Forces 13 101 11 [1,7,9,0,4,10,6,0,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step119808 : Forces 13 101 11 [1,7,9,0,4,0,6,10,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step190677 : Forces 13 101 12 [1,7,9,0,4,0,6,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step190678 : Forces 13 101 12 [1,7,9,11,4,0,6,0,10,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step190679 : Forces 13 101 12 [1,7,9,0,4,11,6,0,10,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step190680 : Forces 13 101 12 [1,7,9,0,4,0,6,11,10,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step190681 : Forces 13 101 12 [1,7,9,0,4,0,6,0,10,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step119809 : Forces 13 101 11 [1,7,9,0,4,0,6,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step190677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190678⟩, True.intro⟩, step190679⟩, True.intro⟩, step190680⟩, True.intro⟩, step190681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190682 : Forces 13 101 12 [1,7,9,0,4,0,6,0,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step190683 : Forces 13 101 12 [1,7,9,11,4,0,6,0,0,10,2,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step190684 : Forces 13 101 12 [1,7,9,0,4,11,6,0,0,10,2,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step190685 : Forces 13 101 12 [1,7,9,0,4,0,6,11,0,10,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step190686 : Forces 13 101 12 [1,7,9,0,4,0,6,0,11,10,2,3] [] Required := by
  refine priced 3 [(1,p 0x990838f18c5162106)] ?_
  decide +kernel

theorem step119810 : Forces 13 101 11 [1,7,9,0,4,0,6,0,0,10,2,3] [] Required := by
  refine splitGap ?_ step190682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190683⟩, True.intro⟩, step190684⟩, True.intro⟩, step190685⟩, step190686⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65122 : Forces 13 101 10 [1,7,9,0,4,0,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step119805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119806⟩, True.intro⟩, step119807⟩, True.intro⟩, step119808⟩, step119809⟩, step119810⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119811 : Forces 13 101 11 [1,7,0,9,4,0,6,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step119812 : Forces 13 101 11 [1,7,10,9,4,0,6,0,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x32ca64a0e4473143188)] ?_
  decide +kernel

theorem step190687 : Forces 13 101 12 [1,7,0,9,4,10,6,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step190688 : Forces 13 101 12 [1,7,11,9,4,10,6,0,0,0,2,3] [] Required := by
  refine collision 2 4 4 7 20 ?_
  decide +kernel

theorem step278573 : Forces 13 101 13 [1,7,0,9,4,10,6,11,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step278574 : Forces 13 101 13 [1,7,12,9,4,10,6,11,0,0,2,3] [] Required := by
  refine collision 0 3 4 7 20 ?_
  decide +kernel

theorem step278575 : Forces 13 101 13 [1,7,0,9,4,10,6,11,12,0,2,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step278576 : Forces 13 101 13 [1,7,0,9,4,10,6,11,0,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step190689 : Forces 13 101 12 [1,7,0,9,4,10,6,11,0,0,2,3] [] Required := by
  refine splitGap ?_ step278573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278574⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278575⟩, step278576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278577 : Forces 13 101 13 [1,7,0,9,4,10,6,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step278578 : Forces 13 101 13 [1,7,12,9,4,10,6,0,11,0,2,3] [] Required := by
  refine collision 0 3 4 7 20 ?_
  decide +kernel

theorem step278579 : Forces 13 101 13 [1,7,0,9,4,10,6,12,11,0,2,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step278580 : Forces 13 101 13 [1,7,0,9,4,10,6,0,11,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step190690 : Forces 13 101 12 [1,7,0,9,4,10,6,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step278577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278578⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278579⟩, True.intro⟩, step278580⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190691 : Forces 13 101 12 [1,7,0,9,4,10,6,0,0,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step119813 : Forces 13 101 11 [1,7,0,9,4,10,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step190687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190688⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190689⟩, step190690⟩, step190691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190692 : Forces 13 101 12 [1,7,0,9,4,0,6,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step190693 : Forces 13 101 12 [1,7,11,9,4,0,6,10,0,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x196494a04a4e4473143188)] ?_
  decide +kernel

theorem step278581 : Forces 13 101 13 [1,7,0,9,4,11,6,10,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step278582 : Forces 13 101 13 [1,7,12,9,4,11,6,10,0,0,2,3] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step278583 : Forces 13 101 13 [1,7,0,9,4,11,6,10,12,0,2,3] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520628e3c618830c2),(277,p 0xc98a48c520628e34518828c2)] ?_
  decide +kernel

theorem step278584 : Forces 13 101 13 [1,7,0,9,4,11,6,10,0,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step190694 : Forces 13 101 12 [1,7,0,9,4,11,6,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step278581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278582⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278583⟩, step278584⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278585 : Forces 13 101 13 [1,7,0,9,4,0,6,10,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step278586 : Forces 13 101 13 [1,7,12,9,4,0,6,10,11,0,2,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step278587 : Forces 13 101 13 [1,7,0,9,4,12,6,10,11,0,2,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step278588 : Forces 13 101 13 [1,7,0,9,4,0,6,10,11,12,2,3] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step190695 : Forces 13 101 12 [1,7,0,9,4,0,6,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step278585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278586⟩, True.intro⟩, True.intro⟩, step278587⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190696 : Forces 13 101 12 [1,7,0,9,4,0,6,10,0,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step119814 : Forces 13 101 11 [1,7,0,9,4,0,6,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step190692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190693⟩, True.intro⟩, True.intro⟩, step190694⟩, True.intro⟩, True.intro⟩, step190695⟩, step190696⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190697 : Forces 13 101 12 [1,7,0,9,4,0,6,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step190698 : Forces 13 101 12 [1,7,11,9,4,0,6,0,10,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step278589 : Forces 13 101 13 [1,7,0,9,4,11,6,0,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step278590 : Forces 13 101 13 [1,7,12,9,4,11,6,0,10,0,2,3] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step411076 : Forces 13 101 15 [1,7,0,9,4,11,6,12,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step411077 : Forces 13 101 15 [1,7,14,9,4,11,6,12,10,0,2,3] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step411078 : Forces 13 101 15 [1,7,0,9,4,11,6,12,10,14,2,3] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step362917 : Forces 13 101 14 [1,7,0,9,4,11,6,12,10,0,2,3] [] Required := by
  refine splitGap ?_ step411076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411077⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step411078⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278591 : Forces 13 101 13 [1,7,0,9,4,11,6,12,10,0,2,3] [] Required := by
  refine advance 3 5 ?_ step362917
  decide +kernel

theorem step278592 : Forces 13 101 13 [1,7,0,9,4,11,6,0,10,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step190699 : Forces 13 101 12 [1,7,0,9,4,11,6,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step278589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278590⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278591⟩, True.intro⟩, step278592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278593 : Forces 13 101 13 [1,7,0,9,4,0,6,11,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step278594 : Forces 13 101 13 [1,7,12,9,4,0,6,11,10,0,2,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step278595 : Forces 13 101 13 [1,7,0,9,4,12,6,11,10,0,2,3] [] Required := by
  refine priced 23 [(1,p 0xc98a48c520628e3c618830c2),(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step278596 : Forces 13 101 13 [1,7,0,9,4,0,6,11,10,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step190700 : Forces 13 101 12 [1,7,0,9,4,0,6,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step278593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278594⟩, True.intro⟩, True.intro⟩, step278595⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190701 : Forces 13 101 12 [1,7,0,9,4,0,6,0,10,11,2,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step119815 : Forces 13 101 11 [1,7,0,9,4,0,6,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step190697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190698⟩, True.intro⟩, True.intro⟩, step190699⟩, True.intro⟩, step190700⟩, True.intro⟩, step190701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190702 : Forces 13 101 12 [1,7,0,9,4,0,6,0,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step190703 : Forces 13 101 12 [1,7,11,9,4,0,6,0,0,10,2,3] [] Required := by
  refine priced 6 [(1,p 0xca64a0e4473143188)] ?_
  decide +kernel

theorem step190704 : Forces 13 101 12 [1,7,0,9,4,11,6,0,0,10,2,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step190705 : Forces 13 101 12 [1,7,0,9,4,0,6,11,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x12948631818c6)] ?_
  decide +kernel

theorem step411079 : Forces 13 101 15 [1,7,0,9,4,0,6,0,11,10,2,3] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step411080 : Forces 13 101 15 [1,7,14,9,4,0,6,0,11,10,2,3] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step445610 : Forces 13 101 17 [1,7,0,9,4,14,6,0,11,10,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step445611 : Forces 13 101 17 [1,7,16,9,4,14,6,0,11,10,2,3] [] Required := by
  refine collision 1 3 8 11 23 ?_
  decide +kernel

theorem step445612 : Forces 13 101 17 [1,7,0,9,4,14,6,16,11,10,2,3] [] Required := by
  refine collision 3 6 7 9 27 ?_
  decide +kernel

theorem step435361 : Forces 13 101 16 [1,7,0,9,4,14,6,0,11,10,2,3] [] Required := by
  refine splitGap ?_ step445610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445611⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445612⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411081 : Forces 13 101 15 [1,7,0,9,4,14,6,0,11,10,2,3] [] Required := by
  refine advance 9 12 ?_ step435361
  decide +kernel

theorem step445613 : Forces 13 101 17 [1,7,0,9,4,0,6,14,11,10,2,3] [16] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step445614 : Forces 13 101 17 [1,7,16,9,4,0,6,14,11,10,2,3] [] Required := by
  refine collision 1 3 8 11 23 ?_
  decide +kernel

theorem step445615 : Forces 13 101 17 [1,7,0,9,4,16,6,14,11,10,2,3] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step435362 : Forces 13 101 16 [1,7,0,9,4,0,6,14,11,10,2,3] [] Required := by
  refine splitGap ?_ step445613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445614⟩, True.intro⟩, True.intro⟩, step445615⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step411082 : Forces 13 101 15 [1,7,0,9,4,0,6,14,11,10,2,3] [] Required := by
  refine advance 9 12 ?_ step435362
  decide +kernel

theorem step362918 : Forces 13 101 14 [1,7,0,9,4,0,6,0,11,10,2,3] [] Required := by
  refine splitGap ?_ step411079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step411080⟩, True.intro⟩, True.intro⟩, step411081⟩, True.intro⟩, step411082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278597 : Forces 13 101 13 [1,7,0,9,4,0,6,0,11,10,2,3] [] Required := by
  refine advance 3 5 ?_ step362918
  decide +kernel

theorem step190706 : Forces 13 101 12 [1,7,0,9,4,0,6,0,11,10,2,3] [] Required := by
  refine advance 9 11 ?_ step278597
  decide +kernel

theorem step119816 : Forces 13 101 11 [1,7,0,9,4,0,6,0,0,10,2,3] [] Required := by
  refine splitGap ?_ step190702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190703⟩, True.intro⟩, True.intro⟩, step190704⟩, True.intro⟩, step190705⟩, step190706⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65123 : Forces 13 101 10 [1,7,0,9,4,0,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step119811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119812⟩, True.intro⟩, True.intro⟩, step119813⟩, True.intro⟩, step119814⟩, step119815⟩, step119816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119817 : Forces 13 101 11 [1,7,0,0,4,9,6,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step190707 : Forces 13 101 12 [1,7,10,0,4,9,6,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19659250712830841478a41852082902),(1,p 0xcb2992838841868841842082102),(1,p 0x6534c841c2908)] ?_
  decide +kernel

theorem step190708 : Forces 13 101 12 [1,7,10,11,4,9,6,0,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step190709 : Forces 13 101 12 [1,7,10,0,4,9,6,11,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step278598 : Forces 13 101 13 [1,7,10,0,4,9,6,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step278599 : Forces 13 101 13 [1,7,10,12,4,9,6,0,11,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step278600 : Forces 13 101 13 [1,7,10,0,4,9,6,12,11,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step278601 : Forces 13 101 13 [1,7,10,0,4,9,6,0,11,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step190710 : Forces 13 101 12 [1,7,10,0,4,9,6,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step278598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278599⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278600⟩, True.intro⟩, step278601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190711 : Forces 13 101 12 [1,7,10,0,4,9,6,0,0,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step119818 : Forces 13 101 11 [1,7,10,0,4,9,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step190707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190708⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190709⟩, step190710⟩, step190711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190712 : Forces 13 101 12 [1,7,0,10,4,9,6,0,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step190713 : Forces 13 101 12 [1,7,11,10,4,9,6,0,0,0,2,3] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step190714 : Forces 13 101 12 [1,7,0,10,4,9,6,11,0,0,2,3] [] Required := by
  refine priced 10004 [(667,p 0x65931281693894984a4a3c618830c2),(1333,p 0x5c94a418c6)] ?_
  decide +kernel

theorem step278602 : Forces 13 101 13 [1,7,0,10,4,9,6,0,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step278603 : Forces 13 101 13 [1,7,12,10,4,9,6,0,11,0,2,3] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step278604 : Forces 13 101 13 [1,7,0,10,4,9,6,12,11,0,2,3] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step278605 : Forces 13 101 13 [1,7,0,10,4,9,6,0,11,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step190715 : Forces 13 101 12 [1,7,0,10,4,9,6,0,11,0,2,3] [] Required := by
  refine splitGap ?_ step278602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278603⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278604⟩, True.intro⟩, step278605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190716 : Forces 13 101 12 [1,7,0,10,4,9,6,0,0,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step119819 : Forces 13 101 11 [1,7,0,10,4,9,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step190712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190713⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190714⟩, step190715⟩, step190716⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190717 : Forces 13 101 12 [1,7,0,0,4,9,6,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step190718 : Forces 13 101 12 [1,7,11,0,4,9,6,10,0,0,2,3] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step190719 : Forces 13 101 12 [1,7,0,11,4,9,6,10,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step278606 : Forces 13 101 13 [1,7,0,0,4,9,6,10,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step278607 : Forces 13 101 13 [1,7,12,0,4,9,6,10,11,0,2,3] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step278608 : Forces 13 101 13 [1,7,0,12,4,9,6,10,11,0,2,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step278609 : Forces 13 101 13 [1,7,0,0,4,9,6,10,11,12,2,3] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step190720 : Forces 13 101 12 [1,7,0,0,4,9,6,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step278606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278607⟩, step278608⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278609⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190721 : Forces 13 101 12 [1,7,0,0,4,9,6,10,0,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step119820 : Forces 13 101 11 [1,7,0,0,4,9,6,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step190717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190718⟩, step190719⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190720⟩, step190721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190722 : Forces 13 101 12 [1,7,0,0,4,9,6,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step190723 : Forces 13 101 12 [1,7,11,0,4,9,6,0,10,0,2,3] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step190724 : Forces 13 101 12 [1,7,0,11,4,9,6,0,10,0,2,3] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step278610 : Forces 13 101 13 [1,7,0,0,4,9,6,11,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step278611 : Forces 13 101 13 [1,7,12,0,4,9,6,11,10,0,2,3] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step278612 : Forces 13 101 13 [1,7,0,12,4,9,6,11,10,0,2,3] [] Required := by
  refine priced 23 [(1,p 0xc98a48c520628e3c618830c2),(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step278613 : Forces 13 101 13 [1,7,0,0,4,9,6,11,10,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step190725 : Forces 13 101 12 [1,7,0,0,4,9,6,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step278610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278611⟩, step278612⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190726 : Forces 13 101 12 [1,7,0,0,4,9,6,0,10,11,2,3] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step119821 : Forces 13 101 11 [1,7,0,0,4,9,6,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step190722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190723⟩, step190724⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190725⟩, True.intro⟩, step190726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119822 : Forces 13 101 11 [1,7,0,0,4,9,6,0,0,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step65124 : Forces 13 101 10 [1,7,0,0,4,9,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step119817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119818⟩, step119819⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119820⟩, step119821⟩, step119822⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119823 : Forces 13 101 11 [1,7,0,0,4,0,6,9,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step190727 : Forces 13 101 12 [1,7,10,0,4,0,6,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step190728 : Forces 13 101 12 [1,7,10,11,4,0,6,9,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step190729 : Forces 13 101 12 [1,7,10,0,4,11,6,9,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step278614 : Forces 13 101 13 [1,7,10,0,4,0,6,9,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step278615 : Forces 13 101 13 [1,7,10,12,4,0,6,9,11,0,2,3] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step278616 : Forces 13 101 13 [1,7,10,0,4,12,6,9,11,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step278617 : Forces 13 101 13 [1,7,10,0,4,0,6,9,11,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step190730 : Forces 13 101 12 [1,7,10,0,4,0,6,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step278614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278615⟩, True.intro⟩, step278616⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278617⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278618 : Forces 13 101 13 [1,7,10,0,4,0,6,9,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step278619 : Forces 13 101 13 [1,7,10,12,4,0,6,9,0,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step278620 : Forces 13 101 13 [1,7,10,0,4,12,6,9,0,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step411083 : Forces 13 101 15 [1,7,10,0,4,0,6,9,12,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step411084 : Forces 13 101 15 [1,7,10,14,4,0,6,9,12,11,2,3] [] Required := by
  refine collision 2 5 8 12 28 ?_
  decide +kernel

theorem step411085 : Forces 13 101 15 [1,7,10,0,4,14,6,9,12,11,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step362919 : Forces 13 101 14 [1,7,10,0,4,0,6,9,12,11,2,3] [] Required := by
  refine splitGap ?_ step411083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step411084⟩, True.intro⟩, step411085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278621 : Forces 13 101 13 [1,7,10,0,4,0,6,9,12,11,2,3] [] Required := by
  refine advance 9 11 ?_ step362919
  decide +kernel

theorem step190731 : Forces 13 101 12 [1,7,10,0,4,0,6,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step278618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278619⟩, True.intro⟩, step278620⟩, True.intro⟩, True.intro⟩, step278621⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119824 : Forces 13 101 11 [1,7,10,0,4,0,6,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step190727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190728⟩, True.intro⟩, step190729⟩, True.intro⟩, True.intro⟩, step190730⟩, step190731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190732 : Forces 13 101 12 [1,7,0,10,4,0,6,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step278622 : Forces 13 101 13 [1,7,11,10,4,0,6,9,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step278623 : Forces 13 101 13 [1,7,11,10,4,12,6,9,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step278624 : Forces 13 101 13 [1,7,11,10,4,0,6,9,12,0,2,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step278625 : Forces 13 101 13 [1,7,11,10,4,0,6,9,0,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step190733 : Forces 13 101 12 [1,7,11,10,4,0,6,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step278622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278623⟩, True.intro⟩, True.intro⟩, step278624⟩, step278625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190734 : Forces 13 101 12 [1,7,0,10,4,11,6,9,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step278626 : Forces 13 101 13 [1,7,0,10,4,0,6,9,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step278627 : Forces 13 101 13 [1,7,12,10,4,0,6,9,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step278628 : Forces 13 101 13 [1,7,0,10,4,12,6,9,11,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step278629 : Forces 13 101 13 [1,7,0,10,4,0,6,9,11,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step190735 : Forces 13 101 12 [1,7,0,10,4,0,6,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step278626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278627⟩, True.intro⟩, True.intro⟩, step278628⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278630 : Forces 13 101 13 [1,7,0,10,4,0,6,9,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step449522 : Forces 13 101 18 [1,7,12,10,4,0,6,9,0,11,2,3] [17] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step450590 : Forces 13 101 19 [1,7,12,10,4,17,6,9,0,11,2,3] [18] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step450591 : Forces 13 101 19 [1,7,12,10,4,17,6,9,18,11,2,3] [] Required := by
  refine collision 0 5 8 12 34 ?_
  decide +kernel

theorem step449523 : Forces 13 101 18 [1,7,12,10,4,17,6,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step450590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450591⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step449524 : Forces 13 101 18 [1,7,12,10,4,0,6,9,17,11,2,3] [] Required := by
  refine collision 1 5 8 12 33 ?_
  decide +kernel

theorem step445616 : Forces 13 101 17 [1,7,12,10,4,0,6,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step449522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449523⟩, True.intro⟩, True.intro⟩, step449524⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435363 : Forces 13 101 16 [1,7,12,10,4,0,6,9,0,11,2,3] [] Required := by
  refine advance 9 12 ?_ step445616
  decide +kernel

theorem step411086 : Forces 13 101 15 [1,7,12,10,4,0,6,9,0,11,2,3] [] Required := by
  refine advance 6 8 ?_ step435363
  decide +kernel

theorem step362920 : Forces 13 101 14 [1,7,12,10,4,0,6,9,0,11,2,3] [] Required := by
  refine advance 3 5 ?_ step411086
  decide +kernel

theorem step278631 : Forces 13 101 13 [1,7,12,10,4,0,6,9,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step362920
  decide +kernel

theorem step278632 : Forces 13 101 13 [1,7,0,10,4,12,6,9,0,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step278633 : Forces 13 101 13 [1,7,0,10,4,0,6,9,12,11,2,3] [] Required := by
  refine priced 10 [(1,p 0x44831439882c518828c2),(1,p 0x631818c6),(1,p 0x318c)] ?_
  decide +kernel

theorem step190736 : Forces 13 101 12 [1,7,0,10,4,0,6,9,0,11,2,3] [] Required := by
  refine splitGap ?_ step278630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278631⟩, True.intro⟩, True.intro⟩, step278632⟩, True.intro⟩, True.intro⟩, step278633⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119825 : Forces 13 101 11 [1,7,0,10,4,0,6,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step190732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190733⟩, True.intro⟩, True.intro⟩, step190734⟩, True.intro⟩, True.intro⟩, step190735⟩, step190736⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190737 : Forces 13 101 12 [1,7,0,0,4,10,6,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step278634 : Forces 13 101 13 [1,7,11,0,4,10,6,9,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step278635 : Forces 13 101 13 [1,7,11,12,4,10,6,9,0,0,2,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step362921 : Forces 13 101 14 [1,7,11,0,4,10,6,9,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step362922 : Forces 13 101 14 [1,7,11,13,4,10,6,9,12,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step362923 : Forces 13 101 14 [1,7,11,0,4,10,6,9,12,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step278636 : Forces 13 101 13 [1,7,11,0,4,10,6,9,12,0,2,3] [] Required := by
  refine splitGap ?_ step362921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362922⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362923⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278637 : Forces 13 101 13 [1,7,11,0,4,10,6,9,0,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step190738 : Forces 13 101 12 [1,7,11,0,4,10,6,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step278634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278635⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278636⟩, step278637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190739 : Forces 13 101 12 [1,7,0,11,4,10,6,9,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step190740 : Forces 13 101 12 [1,7,0,0,4,10,6,9,11,0,2,3] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step190741 : Forces 13 101 12 [1,7,0,0,4,10,6,9,0,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step119826 : Forces 13 101 11 [1,7,0,0,4,10,6,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step190737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190738⟩, step190739⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190740⟩, step190741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190742 : Forces 13 101 12 [1,7,0,0,4,0,6,9,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step190743 : Forces 13 101 12 [1,7,11,0,4,0,6,9,10,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step190744 : Forces 13 101 12 [1,7,0,11,4,0,6,9,10,0,2,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step190745 : Forces 13 101 12 [1,7,0,0,4,11,6,9,10,0,2,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step190746 : Forces 13 101 12 [1,7,0,0,4,0,6,9,10,11,2,3] [] Required := by
  refine priced 10002 [(75,p 0x990628f34518828c2),(373,p 0x990628f2c518828c2),(74,p 0x890628f2c518828c2),(299,p 0x890628d2c518828c2),(75,p 0x890628d2c518818c2),(149,p 0x78e628d1c318818c2),(373,p 0x78e628b1c318818c2),(149,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step119827 : Forces 13 101 11 [1,7,0,0,4,0,6,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step190742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190743⟩, step190744⟩, True.intro⟩, step190745⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119828 : Forces 13 101 11 [1,7,0,0,4,0,6,9,0,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step65125 : Forces 13 101 10 [1,7,0,0,4,0,6,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step119823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119824⟩, step119825⟩, True.intro⟩, step119826⟩, True.intro⟩, True.intro⟩, step119827⟩, step119828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119829 : Forces 13 101 11 [1,7,0,0,4,0,6,0,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step190747 : Forces 13 101 12 [1,7,10,0,4,0,6,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step278638 : Forces 13 101 13 [1,7,10,11,4,0,6,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step278639 : Forces 13 101 13 [1,7,10,11,4,12,6,0,9,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step278640 : Forces 13 101 13 [1,7,10,11,4,0,6,12,9,0,2,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step278641 : Forces 13 101 13 [1,7,10,11,4,0,6,0,9,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step190748 : Forces 13 101 12 [1,7,10,11,4,0,6,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step278638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278639⟩, True.intro⟩, step278640⟩, True.intro⟩, step278641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190749 : Forces 13 101 12 [1,7,10,0,4,11,6,0,9,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step190750 : Forces 13 101 12 [1,7,10,0,4,0,6,11,9,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step190751 : Forces 13 101 12 [1,7,10,0,4,0,6,0,9,11,2,3] [] Required := by
  refine priced 3 [(1,p 0x990838f18c5162106)] ?_
  decide +kernel

theorem step119830 : Forces 13 101 11 [1,7,10,0,4,0,6,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step190747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190748⟩, True.intro⟩, step190749⟩, True.intro⟩, step190750⟩, True.intro⟩, step190751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190752 : Forces 13 101 12 [1,7,0,10,4,0,6,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step278642 : Forces 13 101 13 [1,7,11,10,4,0,6,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step278643 : Forces 13 101 13 [1,7,11,10,4,12,6,0,9,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step278644 : Forces 13 101 13 [1,7,11,10,4,0,6,12,9,0,2,3] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step278645 : Forces 13 101 13 [1,7,11,10,4,0,6,0,9,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step190753 : Forces 13 101 12 [1,7,11,10,4,0,6,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step278642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278643⟩, True.intro⟩, step278644⟩, True.intro⟩, step278645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278646 : Forces 13 101 13 [1,7,0,10,4,11,6,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step278647 : Forces 13 101 13 [1,7,12,10,4,11,6,0,9,0,2,3] [] Required := by
  refine priced 41 [(2,p 0xc98a4992d071283084144208),(3,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step278648 : Forces 13 101 13 [1,7,0,10,4,11,6,12,9,0,2,3] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step278649 : Forces 13 101 13 [1,7,0,10,4,11,6,0,9,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step190754 : Forces 13 101 12 [1,7,0,10,4,11,6,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step278646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278647⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278648⟩, True.intro⟩, step278649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278650 : Forces 13 101 13 [1,7,0,10,4,0,6,11,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step278651 : Forces 13 101 13 [1,7,12,10,4,0,6,11,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step278652 : Forces 13 101 13 [1,7,0,10,4,12,6,11,9,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step278653 : Forces 13 101 13 [1,7,0,10,4,0,6,11,9,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step190755 : Forces 13 101 12 [1,7,0,10,4,0,6,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step278650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278651⟩, True.intro⟩, True.intro⟩, step278652⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278654 : Forces 13 101 13 [1,7,0,10,4,0,6,0,9,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step278655 : Forces 13 101 13 [1,7,12,10,4,0,6,0,9,11,2,3] [] Required := by
  refine collision 2 4 8 11 22 ?_
  decide +kernel

theorem step278656 : Forces 13 101 13 [1,7,0,10,4,12,6,0,9,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step278657 : Forces 13 101 13 [1,7,0,10,4,0,6,12,9,11,2,3] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step190756 : Forces 13 101 12 [1,7,0,10,4,0,6,0,9,11,2,3] [] Required := by
  refine splitGap ?_ step278654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278655⟩, True.intro⟩, True.intro⟩, step278656⟩, True.intro⟩, step278657⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119831 : Forces 13 101 11 [1,7,0,10,4,0,6,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step190752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190753⟩, True.intro⟩, True.intro⟩, step190754⟩, True.intro⟩, step190755⟩, True.intro⟩, step190756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190757 : Forces 13 101 12 [1,7,0,0,4,10,6,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step278658 : Forces 13 101 13 [1,7,11,0,4,10,6,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step278659 : Forces 13 101 13 [1,7,11,12,4,10,6,0,9,0,2,3] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step278660 : Forces 13 101 13 [1,7,11,0,4,10,6,12,9,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step278661 : Forces 13 101 13 [1,7,11,0,4,10,6,0,9,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step190758 : Forces 13 101 12 [1,7,11,0,4,10,6,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step278658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278659⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278660⟩, True.intro⟩, step278661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278662 : Forces 13 101 13 [1,7,0,11,4,10,6,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step278663 : Forces 13 101 13 [1,7,12,11,4,10,6,0,9,0,2,3] [] Required := by
  refine collision 0 3 4 7 20 ?_
  decide +kernel

theorem step362924 : Forces 13 101 14 [1,7,0,11,4,10,6,12,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step362925 : Forces 13 101 14 [1,7,13,11,4,10,6,12,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step362926 : Forces 13 101 14 [1,7,0,11,4,10,6,12,9,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step278664 : Forces 13 101 13 [1,7,0,11,4,10,6,12,9,0,2,3] [] Required := by
  refine splitGap ?_ step362924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278665 : Forces 13 101 13 [1,7,0,11,4,10,6,0,9,12,2,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step190759 : Forces 13 101 12 [1,7,0,11,4,10,6,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step278662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278663⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278664⟩, True.intro⟩, step278665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190760 : Forces 13 101 12 [1,7,0,0,4,10,6,11,9,0,2,3] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step190761 : Forces 13 101 12 [1,7,0,0,4,10,6,0,9,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step119832 : Forces 13 101 11 [1,7,0,0,4,10,6,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step190757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190758⟩, step190759⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190760⟩, True.intro⟩, step190761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190762 : Forces 13 101 12 [1,7,0,0,4,0,6,10,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step190763 : Forces 13 101 12 [1,7,11,0,4,0,6,10,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step278666 : Forces 13 101 13 [1,7,0,11,4,0,6,10,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step278667 : Forces 13 101 13 [1,7,12,11,4,0,6,10,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step278668 : Forces 13 101 13 [1,7,0,11,4,12,6,10,9,0,2,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step278669 : Forces 13 101 13 [1,7,0,11,4,0,6,10,9,12,2,3] [] Required := by
  refine priced 4999 [(345,p 0x4c8314418834518828c2),(172,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step190764 : Forces 13 101 12 [1,7,0,11,4,0,6,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step278666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278667⟩, True.intro⟩, True.intro⟩, step278668⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278670 : Forces 13 101 13 [1,7,0,0,4,11,6,10,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step278671 : Forces 13 101 13 [1,7,12,0,4,11,6,10,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step278672 : Forces 13 101 13 [1,7,0,12,4,11,6,10,9,0,2,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step278673 : Forces 13 101 13 [1,7,0,0,4,11,6,10,9,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step190765 : Forces 13 101 12 [1,7,0,0,4,11,6,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step278670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278671⟩, step278672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278673⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190766 : Forces 13 101 12 [1,7,0,0,4,0,6,10,9,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step119833 : Forces 13 101 11 [1,7,0,0,4,0,6,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step190762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190763⟩, step190764⟩, True.intro⟩, step190765⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190767 : Forces 13 101 12 [1,7,0,0,4,0,6,0,9,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step190768 : Forces 13 101 12 [1,7,11,0,4,0,6,0,9,10,2,3] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step190769 : Forces 13 101 12 [1,7,0,11,4,0,6,0,9,10,2,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step190770 : Forces 13 101 12 [1,7,0,0,4,11,6,0,9,10,2,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step190771 : Forces 13 101 12 [1,7,0,0,4,0,6,11,9,10,2,3] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step119834 : Forces 13 101 11 [1,7,0,0,4,0,6,0,9,10,2,3] [] Required := by
  refine splitGap ?_ step190767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190768⟩, step190769⟩, True.intro⟩, step190770⟩, True.intro⟩, step190771⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step65126 : Forces 13 101 10 [1,7,0,0,4,0,6,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step119829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119830⟩, step119831⟩, True.intro⟩, step119832⟩, True.intro⟩, step119833⟩, True.intro⟩, step119834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119835 : Forces 13 101 11 [1,7,0,0,4,0,6,0,0,9,2,3] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step278674 : Forces 13 101 13 [1,7,10,0,4,0,6,0,0,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step278675 : Forces 13 101 13 [1,7,10,12,4,0,6,0,0,9,2,3] [] Required := by
  refine priced 10002 [(1429,p 0x65321071e398a),(714,p 0x4d121071e318a),(2143,p 0x1344841c318c)] ?_
  decide +kernel

theorem step278676 : Forces 13 101 13 [1,7,10,0,4,12,6,0,0,9,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step278677 : Forces 13 101 13 [1,7,10,0,4,0,6,12,0,9,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step278678 : Forces 13 101 13 [1,7,10,0,4,0,6,0,12,9,2,3] [] Required := by
  refine priced 4 [(1,p 0x990838f1cc5162906)] ?_
  decide +kernel

theorem step190772 : Forces 13 101 12 [1,7,10,0,4,0,6,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step278674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278675⟩, True.intro⟩, step278676⟩, True.intro⟩, step278677⟩, step278678⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119836 : Forces 13 101 11 [1,7,10,0,4,0,6,0,0,9,2,3] [] Required := by
  refine advance 9 11 ?_ step190772
  decide +kernel

theorem step119837 : Forces 13 101 11 [1,7,0,10,4,0,6,0,0,9,2,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step119838 : Forces 13 101 11 [1,7,0,0,4,10,6,0,0,9,2,3] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step278679 : Forces 13 101 13 [1,7,0,0,4,0,6,10,0,9,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step362927 : Forces 13 101 14 [1,7,12,0,4,0,6,10,0,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step435364 : Forces 13 101 16 [1,7,12,13,4,0,6,10,0,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step435365 : Forces 13 101 16 [1,7,12,13,4,15,6,10,0,9,2,3] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step435366 : Forces 13 101 16 [1,7,12,13,4,0,6,10,15,9,2,3] [] Required := by
  refine collision 2 5 8 12 29 ?_
  decide +kernel

theorem step411087 : Forces 13 101 15 [1,7,12,13,4,0,6,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step435364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435365⟩, True.intro⟩, True.intro⟩, step435366⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362928 : Forces 13 101 14 [1,7,12,13,4,0,6,10,0,9,2,3] [] Required := by
  refine advance 9 12 ?_ step411087
  decide +kernel

theorem step362929 : Forces 13 101 14 [1,7,12,0,4,13,6,10,0,9,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step435367 : Forces 13 101 16 [1,7,12,0,4,0,6,10,13,9,2,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step435368 : Forces 13 101 16 [1,7,12,15,4,0,6,10,13,9,2,3] [] Required := by
  refine collision 2 4 8 12 27 ?_
  decide +kernel

theorem step435369 : Forces 13 101 16 [1,7,12,0,4,15,6,10,13,9,2,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step411088 : Forces 13 101 15 [1,7,12,0,4,0,6,10,13,9,2,3] [] Required := by
  refine splitGap ?_ step435367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step435368⟩, True.intro⟩, step435369⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362930 : Forces 13 101 14 [1,7,12,0,4,0,6,10,13,9,2,3] [] Required := by
  refine advance 9 12 ?_ step411088
  decide +kernel

theorem step278680 : Forces 13 101 13 [1,7,12,0,4,0,6,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step362927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362928⟩, True.intro⟩, step362929⟩, True.intro⟩, True.intro⟩, step362930⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278681 : Forces 13 101 13 [1,7,0,12,4,0,6,10,0,9,2,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step278682 : Forces 13 101 13 [1,7,0,0,4,12,6,10,0,9,2,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step362931 : Forces 13 101 14 [1,7,0,0,4,0,6,10,12,9,2,3] [13] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step362932 : Forces 13 101 14 [1,7,13,0,4,0,6,10,12,9,2,3] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step362933 : Forces 13 101 14 [1,7,0,13,4,0,6,10,12,9,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] ?_
  decide +kernel

theorem step362934 : Forces 13 101 14 [1,7,0,0,4,13,6,10,12,9,2,3] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step278683 : Forces 13 101 13 [1,7,0,0,4,0,6,10,12,9,2,3] [] Required := by
  refine splitGap ?_ step362931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362932⟩, step362933⟩, True.intro⟩, step362934⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190773 : Forces 13 101 12 [1,7,0,0,4,0,6,10,0,9,2,3] [] Required := by
  refine splitGap ?_ step278679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step278680⟩, step278681⟩, True.intro⟩, step278682⟩, True.intro⟩, True.intro⟩, step278683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119839 : Forces 13 101 11 [1,7,0,0,4,0,6,10,0,9,2,3] [] Required := by
  refine advance 9 11 ?_ step190773
  decide +kernel

theorem step119840 : Forces 13 101 11 [1,7,0,0,4,0,6,0,10,9,2,3] [] Required := by
  refine priced 10002 [(417,p 0x64c41c890628f2c518828c2),(1250,p 0x4c841c78e628b24318818c2),(416,p 0x4c841c78e628b1c318818c2),(1250,p 0x2108)] ?_
  decide +kernel

theorem step65127 : Forces 13 101 10 [1,7,0,0,4,0,6,0,0,9,2,3] [] Required := by
  refine splitGap ?_ step119835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119836⟩, step119837⟩, True.intro⟩, step119838⟩, True.intro⟩, step119839⟩, step119840⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30749 : Forces 13 101 9 [1,7,0,0,4,0,6,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step65121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step65122⟩, step65123⟩, True.intro⟩, step65124⟩, True.intro⟩, step65125⟩, step65126⟩, step65127⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14072 : Forces 13 101 8 [1,7,0,0,4,0,6,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step30749
  decide +kernel

end Pure13L101
