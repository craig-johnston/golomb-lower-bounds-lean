import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step87636 : Forces 13 101 10 [1,7,0,6,4,0,0,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x6596534c831439882c518828c2),(1,p 0x6594d3447314318824418820c2),(1,p 0x329a689e318a1c318818c2)] ?_
  decide +kernel

theorem step87637 : Forces 13 101 10 [1,7,9,6,4,0,0,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x6596534c83143988),(1,p 0x6594d34473143188),(1,p 0x329a689e318a)] ?_
  decide +kernel

theorem step87638 : Forces 13 101 10 [1,7,0,6,4,9,0,0,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x32cae990730839439c834518828c2),(2,p 0x2a9a239ce)] ?_
  decide +kernel

theorem step228351 : Forces 13 101 12 [1,7,0,6,4,0,9,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step228352 : Forces 13 101 12 [1,7,11,6,4,0,9,0,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x32ca64a0e4473143188)] ?_
  decide +kernel

theorem step321805 : Forces 13 101 13 [1,7,0,6,4,11,9,0,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step321806 : Forces 13 101 13 [1,7,12,6,4,11,9,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step321807 : Forces 13 101 13 [1,7,0,6,4,11,9,12,0,0,3,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step389399 : Forces 13 101 14 [1,7,0,6,4,11,9,0,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step389400 : Forces 13 101 14 [1,7,13,6,4,11,9,0,12,0,3,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step425602 : Forces 13 101 15 [1,7,0,6,4,11,9,13,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425603 : Forces 13 101 15 [1,7,14,6,4,11,9,13,12,0,3,2] [] Required := by
  refine collision 0 3 6 8 22 ?_
  decide +kernel

theorem step448563 : Forces 13 101 17 [1,7,0,6,4,11,9,13,12,14,3,2] [16] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step448564 : Forces 13 101 17 [1,7,16,6,4,11,9,13,12,14,3,2] [] Required := by
  refine collision 1 4 8 11 29 ?_
  decide +kernel

theorem step442002 : Forces 13 101 16 [1,7,0,6,4,11,9,13,12,14,3,2] [] Required := by
  refine splitGap ?_ step448563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448564⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425604 : Forces 13 101 15 [1,7,0,6,4,11,9,13,12,14,3,2] [] Required := by
  refine advance 4 6 ?_ step442002
  decide +kernel

theorem step389401 : Forces 13 101 14 [1,7,0,6,4,11,9,13,12,0,3,2] [] Required := by
  refine splitGap ?_ step425602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425603⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425604⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389402 : Forces 13 101 14 [1,7,0,6,4,11,9,0,12,13,3,2] [] Required := by
  refine collision 3 7 8 12 30 ?_
  decide +kernel

theorem step321808 : Forces 13 101 13 [1,7,0,6,4,11,9,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step389399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389400⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389401⟩, True.intro⟩, step389402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321809 : Forces 13 101 13 [1,7,0,6,4,11,9,0,0,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step228353 : Forces 13 101 12 [1,7,0,6,4,11,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step321805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321806⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321807⟩, step321808⟩, step321809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321810 : Forces 13 101 13 [1,7,0,6,4,0,9,11,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step321811 : Forces 13 101 13 [1,7,12,6,4,0,9,11,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step389403 : Forces 13 101 14 [1,7,0,6,4,12,9,11,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step389404 : Forces 13 101 14 [1,7,13,6,4,12,9,11,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step425605 : Forces 13 101 15 [1,7,0,6,4,12,9,11,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425606 : Forces 13 101 15 [1,7,14,6,4,12,9,11,13,0,3,2] [] Required := by
  refine collision 2 5 7 9 24 ?_
  decide +kernel

theorem step425607 : Forces 13 101 15 [1,7,0,6,4,12,9,11,13,14,3,2] [] Required := by
  refine collision 5 8 8 12 32 ?_
  decide +kernel

theorem step389405 : Forces 13 101 14 [1,7,0,6,4,12,9,11,13,0,3,2] [] Required := by
  refine splitGap ?_ step425605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389406 : Forces 13 101 14 [1,7,0,6,4,12,9,11,0,13,3,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step321812 : Forces 13 101 13 [1,7,0,6,4,12,9,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step389403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389404⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389405⟩, step389406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389407 : Forces 13 101 14 [1,7,0,6,4,0,9,11,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step389408 : Forces 13 101 14 [1,7,13,6,4,0,9,11,12,0,3,2] [] Required := by
  refine collision 2 5 7 9 23 ?_
  decide +kernel

theorem step389409 : Forces 13 101 14 [1,7,0,6,4,13,9,11,12,0,3,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step425608 : Forces 13 101 15 [1,7,0,6,4,0,9,11,12,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step425609 : Forces 13 101 15 [1,7,14,6,4,0,9,11,12,13,3,2] [] Required := by
  refine collision 0 4 8 11 28 ?_
  decide +kernel

theorem step425610 : Forces 13 101 15 [1,7,0,6,4,14,9,11,12,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step389410 : Forces 13 101 14 [1,7,0,6,4,0,9,11,12,13,3,2] [] Required := by
  refine splitGap ?_ step425608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425609⟩, True.intro⟩, True.intro⟩, step425610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321813 : Forces 13 101 13 [1,7,0,6,4,0,9,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step389407 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389408⟩, True.intro⟩, True.intro⟩, step389409⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389411 : Forces 13 101 14 [1,7,0,6,4,0,9,11,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step389412 : Forces 13 101 14 [1,7,13,6,4,0,9,11,0,12,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step389413 : Forces 13 101 14 [1,7,0,6,4,13,9,11,0,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step425611 : Forces 13 101 15 [1,7,0,6,4,0,9,11,13,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step425612 : Forces 13 101 15 [1,7,14,6,4,0,9,11,13,12,3,2] [] Required := by
  refine collision 0 4 8 11 28 ?_
  decide +kernel

theorem step425613 : Forces 13 101 15 [1,7,0,6,4,14,9,11,13,12,3,2] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step389414 : Forces 13 101 14 [1,7,0,6,4,0,9,11,13,12,3,2] [] Required := by
  refine splitGap ?_ step425611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425612⟩, True.intro⟩, True.intro⟩, step425613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321814 : Forces 13 101 13 [1,7,0,6,4,0,9,11,0,12,3,2] [] Required := by
  refine splitGap ?_ step389411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389412⟩, True.intro⟩, True.intro⟩, step389413⟩, True.intro⟩, True.intro⟩, step389414⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228354 : Forces 13 101 12 [1,7,0,6,4,0,9,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step321810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321811⟩, True.intro⟩, True.intro⟩, step321812⟩, True.intro⟩, True.intro⟩, step321813⟩, step321814⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321815 : Forces 13 101 13 [1,7,0,6,4,0,9,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step321816 : Forces 13 101 13 [1,7,12,6,4,0,9,0,11,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step389415 : Forces 13 101 14 [1,7,0,6,4,12,9,0,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step389416 : Forces 13 101 14 [1,7,13,6,4,12,9,0,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step389417 : Forces 13 101 14 [1,7,0,6,4,12,9,13,11,0,3,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step389418 : Forces 13 101 14 [1,7,0,6,4,12,9,0,11,13,3,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step321817 : Forces 13 101 13 [1,7,0,6,4,12,9,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step389415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389416⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389417⟩, True.intro⟩, step389418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389419 : Forces 13 101 14 [1,7,0,6,4,0,9,12,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step389420 : Forces 13 101 14 [1,7,13,6,4,0,9,12,11,0,3,2] [] Required := by
  refine collision 2 5 7 9 23 ?_
  decide +kernel

theorem step389421 : Forces 13 101 14 [1,7,0,6,4,13,9,12,11,0,3,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step425614 : Forces 13 101 15 [1,7,0,6,4,0,9,12,11,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step425615 : Forces 13 101 15 [1,7,14,6,4,0,9,12,11,13,3,2] [] Required := by
  refine collision 1 4 8 11 27 ?_
  decide +kernel

theorem step425616 : Forces 13 101 15 [1,7,0,6,4,14,9,12,11,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step389422 : Forces 13 101 14 [1,7,0,6,4,0,9,12,11,13,3,2] [] Required := by
  refine splitGap ?_ step425614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425615⟩, True.intro⟩, True.intro⟩, step425616⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321818 : Forces 13 101 13 [1,7,0,6,4,0,9,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step389419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389420⟩, True.intro⟩, True.intro⟩, step389421⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389422⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389423 : Forces 13 101 14 [1,7,0,6,4,0,9,0,11,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step389424 : Forces 13 101 14 [1,7,13,6,4,0,9,0,11,12,3,2] [] Required := by
  refine collision 1 4 8 11 26 ?_
  decide +kernel

theorem step389425 : Forces 13 101 14 [1,7,0,6,4,13,9,0,11,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step425617 : Forces 13 101 15 [1,7,0,6,4,0,9,13,11,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step425618 : Forces 13 101 15 [1,7,14,6,4,0,9,13,11,12,3,2] [] Required := by
  refine collision 0 4 8 12 28 ?_
  decide +kernel

theorem step425619 : Forces 13 101 15 [1,7,0,6,4,14,9,13,11,12,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step389426 : Forces 13 101 14 [1,7,0,6,4,0,9,13,11,12,3,2] [] Required := by
  refine splitGap ?_ step425617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425618⟩, True.intro⟩, True.intro⟩, step425619⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321819 : Forces 13 101 13 [1,7,0,6,4,0,9,0,11,12,3,2] [] Required := by
  refine splitGap ?_ step389423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389424⟩, True.intro⟩, True.intro⟩, step389425⟩, True.intro⟩, step389426⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228355 : Forces 13 101 12 [1,7,0,6,4,0,9,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step321815 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321816⟩, True.intro⟩, True.intro⟩, step321817⟩, True.intro⟩, step321818⟩, True.intro⟩, step321819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321820 : Forces 13 101 13 [1,7,0,6,4,0,9,0,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step321821 : Forces 13 101 13 [1,7,12,6,4,0,9,0,0,11,3,2] [] Required := by
  refine priced 6 [(1,p 0xca64a0e4473143188)] ?_
  decide +kernel

theorem step321822 : Forces 13 101 13 [1,7,0,6,4,12,9,0,0,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step389427 : Forces 13 101 14 [1,7,0,6,4,0,9,12,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step389428 : Forces 13 101 14 [1,7,13,6,4,0,9,12,0,11,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step389429 : Forces 13 101 14 [1,7,0,6,4,13,9,12,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step442003 : Forces 13 101 16 [1,7,0,6,4,0,9,12,13,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step442004 : Forces 13 101 16 [1,7,15,6,4,0,9,12,13,11,3,2] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step442005 : Forces 13 101 16 [1,7,0,6,4,15,9,12,13,11,3,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step425620 : Forces 13 101 15 [1,7,0,6,4,0,9,12,13,11,3,2] [] Required := by
  refine splitGap ?_ step442003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442004⟩, True.intro⟩, True.intro⟩, step442005⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389430 : Forces 13 101 14 [1,7,0,6,4,0,9,12,13,11,3,2] [] Required := by
  refine advance 9 11 ?_ step425620
  decide +kernel

theorem step321823 : Forces 13 101 13 [1,7,0,6,4,0,9,12,0,11,3,2] [] Required := by
  refine splitGap ?_ step389427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389428⟩, True.intro⟩, True.intro⟩, step389429⟩, True.intro⟩, True.intro⟩, step389430⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389431 : Forces 13 101 14 [1,7,0,6,4,0,9,0,12,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step389432 : Forces 13 101 14 [1,7,13,6,4,0,9,0,12,11,3,2] [] Required := by
  refine collision 1 4 8 11 26 ?_
  decide +kernel

theorem step389433 : Forces 13 101 14 [1,7,0,6,4,13,9,0,12,11,3,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step442006 : Forces 13 101 16 [1,7,0,6,4,0,9,13,12,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step442007 : Forces 13 101 16 [1,7,15,6,4,0,9,13,12,11,3,2] [] Required := by
  refine collision 1 4 8 12 28 ?_
  decide +kernel

theorem step442008 : Forces 13 101 16 [1,7,0,6,4,15,9,13,12,11,3,2] [] Required := by
  refine collision 4 7 8 12 28 ?_
  decide +kernel

theorem step425621 : Forces 13 101 15 [1,7,0,6,4,0,9,13,12,11,3,2] [] Required := by
  refine splitGap ?_ step442006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442007⟩, True.intro⟩, True.intro⟩, step442008⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389434 : Forces 13 101 14 [1,7,0,6,4,0,9,13,12,11,3,2] [] Required := by
  refine advance 9 11 ?_ step425621
  decide +kernel

theorem step321824 : Forces 13 101 13 [1,7,0,6,4,0,9,0,12,11,3,2] [] Required := by
  refine splitGap ?_ step389431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389432⟩, True.intro⟩, True.intro⟩, step389433⟩, True.intro⟩, step389434⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228356 : Forces 13 101 12 [1,7,0,6,4,0,9,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step321820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321821⟩, True.intro⟩, True.intro⟩, step321822⟩, True.intro⟩, step321823⟩, step321824⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149743 : Forces 13 101 11 [1,7,0,6,4,0,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step228351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228352⟩, True.intro⟩, True.intro⟩, step228353⟩, True.intro⟩, step228354⟩, step228355⟩, step228356⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87639 : Forces 13 101 10 [1,7,0,6,4,0,9,0,0,0,3,2] [] Required := by
  refine advance 3 5 ?_ step149743
  decide +kernel

theorem step228357 : Forces 13 101 12 [1,7,0,6,4,0,0,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step228358 : Forces 13 101 12 [1,7,11,6,4,0,0,9,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x32c9294134473143188)] ?_
  decide +kernel

theorem step321825 : Forces 13 101 13 [1,7,0,6,4,11,0,9,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step321826 : Forces 13 101 13 [1,7,12,6,4,11,0,9,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step321827 : Forces 13 101 13 [1,7,0,6,4,11,12,9,0,0,3,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step321828 : Forces 13 101 13 [1,7,0,6,4,11,0,9,12,0,3,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step321829 : Forces 13 101 13 [1,7,0,6,4,11,0,9,0,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step228359 : Forces 13 101 12 [1,7,0,6,4,11,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step321825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321826⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321827⟩, True.intro⟩, step321828⟩, step321829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321830 : Forces 13 101 13 [1,7,0,6,4,0,11,9,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step321831 : Forces 13 101 13 [1,7,12,6,4,0,11,9,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step389435 : Forces 13 101 14 [1,7,0,6,4,12,11,9,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step389436 : Forces 13 101 14 [1,7,13,6,4,12,11,9,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step389437 : Forces 13 101 14 [1,7,0,6,4,12,11,9,13,0,3,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step389438 : Forces 13 101 14 [1,7,0,6,4,12,11,9,0,13,3,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step321832 : Forces 13 101 13 [1,7,0,6,4,12,11,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step389435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389436⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389437⟩, step389438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389439 : Forces 13 101 14 [1,7,0,6,4,0,11,9,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step389440 : Forces 13 101 14 [1,7,13,6,4,0,11,9,12,0,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step425622 : Forces 13 101 15 [1,7,0,6,4,13,11,9,12,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425623 : Forces 13 101 15 [1,7,14,6,4,13,11,9,12,0,3,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step425624 : Forces 13 101 15 [1,7,0,6,4,13,11,9,12,14,3,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step389441 : Forces 13 101 14 [1,7,0,6,4,13,11,9,12,0,3,2] [] Required := by
  refine splitGap ?_ step425622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425623⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425625 : Forces 13 101 15 [1,7,0,6,4,0,11,9,12,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step425626 : Forces 13 101 15 [1,7,14,6,4,0,11,9,12,13,3,2] [] Required := by
  refine collision 0 4 8 11 28 ?_
  decide +kernel

theorem step425627 : Forces 13 101 15 [1,7,0,6,4,14,11,9,12,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step389442 : Forces 13 101 14 [1,7,0,6,4,0,11,9,12,13,3,2] [] Required := by
  refine splitGap ?_ step425625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425626⟩, True.intro⟩, True.intro⟩, step425627⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321833 : Forces 13 101 13 [1,7,0,6,4,0,11,9,12,0,3,2] [] Required := by
  refine splitGap ?_ step389439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389440⟩, True.intro⟩, True.intro⟩, step389441⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389443 : Forces 13 101 14 [1,7,0,6,4,0,11,9,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step389444 : Forces 13 101 14 [1,7,13,6,4,0,11,9,0,12,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step389445 : Forces 13 101 14 [1,7,0,6,4,13,11,9,0,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step425628 : Forces 13 101 15 [1,7,0,6,4,0,11,9,13,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step425629 : Forces 13 101 15 [1,7,14,6,4,0,11,9,13,12,3,2] [] Required := by
  refine collision 0 4 8 11 28 ?_
  decide +kernel

theorem step425630 : Forces 13 101 15 [1,7,0,6,4,14,11,9,13,12,3,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step389446 : Forces 13 101 14 [1,7,0,6,4,0,11,9,13,12,3,2] [] Required := by
  refine splitGap ?_ step425628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425629⟩, True.intro⟩, True.intro⟩, step425630⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321834 : Forces 13 101 13 [1,7,0,6,4,0,11,9,0,12,3,2] [] Required := by
  refine splitGap ?_ step389443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389444⟩, True.intro⟩, True.intro⟩, step389445⟩, True.intro⟩, True.intro⟩, step389446⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228360 : Forces 13 101 12 [1,7,0,6,4,0,11,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step321830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321831⟩, True.intro⟩, True.intro⟩, step321832⟩, True.intro⟩, True.intro⟩, step321833⟩, step321834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321835 : Forces 13 101 13 [1,7,0,6,4,0,0,9,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step321836 : Forces 13 101 13 [1,7,12,6,4,0,0,9,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step389447 : Forces 13 101 14 [1,7,0,6,4,12,0,9,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step389448 : Forces 13 101 14 [1,7,13,6,4,12,0,9,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step389449 : Forces 13 101 14 [1,7,0,6,4,12,13,9,11,0,3,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step389450 : Forces 13 101 14 [1,7,0,6,4,12,0,9,11,13,3,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step321837 : Forces 13 101 13 [1,7,0,6,4,12,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step389447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389448⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389449⟩, True.intro⟩, True.intro⟩, step389450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389451 : Forces 13 101 14 [1,7,0,6,4,0,12,9,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step389452 : Forces 13 101 14 [1,7,13,6,4,0,12,9,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step425631 : Forces 13 101 15 [1,7,0,6,4,13,12,9,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425632 : Forces 13 101 15 [1,7,14,6,4,13,12,9,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step425633 : Forces 13 101 15 [1,7,0,6,4,13,12,9,11,14,3,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step389453 : Forces 13 101 14 [1,7,0,6,4,13,12,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step425631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425632⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425634 : Forces 13 101 15 [1,7,0,6,4,0,12,9,11,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step425635 : Forces 13 101 15 [1,7,14,6,4,0,12,9,11,13,3,2] [] Required := by
  refine collision 1 4 8 11 27 ?_
  decide +kernel

theorem step425636 : Forces 13 101 15 [1,7,0,6,4,14,12,9,11,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step389454 : Forces 13 101 14 [1,7,0,6,4,0,12,9,11,13,3,2] [] Required := by
  refine splitGap ?_ step425634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425635⟩, True.intro⟩, True.intro⟩, step425636⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321838 : Forces 13 101 13 [1,7,0,6,4,0,12,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step389451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389452⟩, True.intro⟩, True.intro⟩, step389453⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389455 : Forces 13 101 14 [1,7,0,6,4,0,0,9,11,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step389456 : Forces 13 101 14 [1,7,13,6,4,0,0,9,11,12,3,2] [] Required := by
  refine collision 1 4 8 11 26 ?_
  decide +kernel

theorem step389457 : Forces 13 101 14 [1,7,0,6,4,13,0,9,11,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step425637 : Forces 13 101 15 [1,7,0,6,4,0,13,9,11,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step425638 : Forces 13 101 15 [1,7,14,6,4,0,13,9,11,12,3,2] [] Required := by
  refine collision 0 4 8 12 28 ?_
  decide +kernel

theorem step425639 : Forces 13 101 15 [1,7,0,6,4,14,13,9,11,12,3,2] [] Required := by
  refine collision 3 7 7 12 37 ?_
  decide +kernel

theorem step389458 : Forces 13 101 14 [1,7,0,6,4,0,13,9,11,12,3,2] [] Required := by
  refine splitGap ?_ step425637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425638⟩, True.intro⟩, True.intro⟩, step425639⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321839 : Forces 13 101 13 [1,7,0,6,4,0,0,9,11,12,3,2] [] Required := by
  refine splitGap ?_ step389455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389456⟩, True.intro⟩, True.intro⟩, step389457⟩, step389458⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228361 : Forces 13 101 12 [1,7,0,6,4,0,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step321835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321836⟩, True.intro⟩, True.intro⟩, step321837⟩, step321838⟩, True.intro⟩, True.intro⟩, step321839⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321840 : Forces 13 101 13 [1,7,0,6,4,0,0,9,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step321841 : Forces 13 101 13 [1,7,12,6,4,0,0,9,0,11,3,2] [] Required := by
  refine priced 6 [(1,p 0xc9294134473143188)] ?_
  decide +kernel

theorem step321842 : Forces 13 101 13 [1,7,0,6,4,12,0,9,0,11,3,2] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step389459 : Forces 13 101 14 [1,7,0,6,4,0,12,9,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step389460 : Forces 13 101 14 [1,7,13,6,4,0,12,9,0,11,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step389461 : Forces 13 101 14 [1,7,0,6,4,13,12,9,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step442009 : Forces 13 101 16 [1,7,0,6,4,0,12,9,13,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step442010 : Forces 13 101 16 [1,7,15,6,4,0,12,9,13,11,3,2] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step442011 : Forces 13 101 16 [1,7,0,6,4,15,12,9,13,11,3,2] [] Required := by
  refine collision 5 7 8 11 27 ?_
  decide +kernel

theorem step425640 : Forces 13 101 15 [1,7,0,6,4,0,12,9,13,11,3,2] [] Required := by
  refine splitGap ?_ step442009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442010⟩, True.intro⟩, True.intro⟩, step442011⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389462 : Forces 13 101 14 [1,7,0,6,4,0,12,9,13,11,3,2] [] Required := by
  refine advance 9 11 ?_ step425640
  decide +kernel

theorem step321843 : Forces 13 101 13 [1,7,0,6,4,0,12,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step389459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389460⟩, True.intro⟩, True.intro⟩, step389461⟩, True.intro⟩, True.intro⟩, step389462⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321844 : Forces 13 101 13 [1,7,0,6,4,0,0,9,12,11,3,2] [] Required := by
  refine priced 10 [(1,p 0x13448314398834518828c2),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step228362 : Forces 13 101 12 [1,7,0,6,4,0,0,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step321840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321841⟩, True.intro⟩, True.intro⟩, step321842⟩, step321843⟩, True.intro⟩, step321844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149744 : Forces 13 101 11 [1,7,0,6,4,0,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step228357 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228358⟩, True.intro⟩, True.intro⟩, step228359⟩, step228360⟩, True.intro⟩, step228361⟩, step228362⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87640 : Forces 13 101 10 [1,7,0,6,4,0,0,9,0,0,3,2] [] Required := by
  refine advance 3 5 ?_ step149744
  decide +kernel

theorem step228363 : Forces 13 101 12 [1,7,0,6,4,0,0,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step228364 : Forces 13 101 12 [1,7,11,6,4,0,0,0,9,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x3262926534c83143988),(666,p 0x3262924d34473143188)] ?_
  decide +kernel

theorem step321845 : Forces 13 101 13 [1,7,0,6,4,11,0,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step321846 : Forces 13 101 13 [1,7,12,6,4,11,0,0,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step389463 : Forces 13 101 14 [1,7,0,6,4,11,12,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step389464 : Forces 13 101 14 [1,7,13,6,4,11,12,0,9,0,3,2] [] Required := by
  refine collision 2 5 5 7 23 ?_
  decide +kernel

theorem step425641 : Forces 13 101 15 [1,7,0,6,4,11,12,13,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425642 : Forces 13 101 15 [1,7,14,6,4,11,12,13,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step425643 : Forces 13 101 15 [1,7,0,6,4,11,12,13,9,14,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step389465 : Forces 13 101 14 [1,7,0,6,4,11,12,13,9,0,3,2] [] Required := by
  refine splitGap ?_ step425641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425642⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425643⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389466 : Forces 13 101 14 [1,7,0,6,4,11,12,0,9,13,3,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step321847 : Forces 13 101 13 [1,7,0,6,4,11,12,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step389463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389464⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389465⟩, True.intro⟩, step389466⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321848 : Forces 13 101 13 [1,7,0,6,4,11,0,12,9,0,3,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step321849 : Forces 13 101 13 [1,7,0,6,4,11,0,0,9,12,3,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step228365 : Forces 13 101 12 [1,7,0,6,4,11,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step321845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321846⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321847⟩, step321848⟩, True.intro⟩, step321849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321850 : Forces 13 101 13 [1,7,0,6,4,0,11,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step321851 : Forces 13 101 13 [1,7,12,6,4,0,11,0,9,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step389467 : Forces 13 101 14 [1,7,0,6,4,12,11,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step389468 : Forces 13 101 14 [1,7,13,6,4,12,11,0,9,0,3,2] [] Required := by
  refine collision 2 5 5 7 23 ?_
  decide +kernel

theorem step389469 : Forces 13 101 14 [1,7,0,6,4,12,11,13,9,0,3,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step389470 : Forces 13 101 14 [1,7,0,6,4,12,11,0,9,13,3,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step321852 : Forces 13 101 13 [1,7,0,6,4,12,11,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step389467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389468⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389469⟩, True.intro⟩, step389470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389471 : Forces 13 101 14 [1,7,0,6,4,0,11,12,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step389472 : Forces 13 101 14 [1,7,13,6,4,0,11,12,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step389473 : Forces 13 101 14 [1,7,0,6,4,13,11,12,9,0,3,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step425644 : Forces 13 101 15 [1,7,0,6,4,0,11,12,9,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step425645 : Forces 13 101 15 [1,7,14,6,4,0,11,12,9,13,3,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step425646 : Forces 13 101 15 [1,7,0,6,4,14,11,12,9,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step389474 : Forces 13 101 14 [1,7,0,6,4,0,11,12,9,13,3,2] [] Required := by
  refine splitGap ?_ step425644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425645⟩, True.intro⟩, True.intro⟩, step425646⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321853 : Forces 13 101 13 [1,7,0,6,4,0,11,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step389471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389472⟩, True.intro⟩, True.intro⟩, step389473⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389475 : Forces 13 101 14 [1,7,0,6,4,0,11,0,9,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step389476 : Forces 13 101 14 [1,7,13,6,4,0,11,0,9,12,3,2] [] Required := by
  refine collision 1 4 8 12 26 ?_
  decide +kernel

theorem step389477 : Forces 13 101 14 [1,7,0,6,4,13,11,0,9,12,3,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step389478 : Forces 13 101 14 [1,7,0,6,4,0,11,13,9,12,3,2] [] Required := by
  refine collision 6 8 8 11 24 ?_
  decide +kernel

theorem step321854 : Forces 13 101 13 [1,7,0,6,4,0,11,0,9,12,3,2] [] Required := by
  refine splitGap ?_ step389475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389476⟩, True.intro⟩, True.intro⟩, step389477⟩, True.intro⟩, step389478⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228366 : Forces 13 101 12 [1,7,0,6,4,0,11,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step321850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321851⟩, True.intro⟩, True.intro⟩, step321852⟩, True.intro⟩, step321853⟩, True.intro⟩, step321854⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321855 : Forces 13 101 13 [1,7,0,6,4,0,0,11,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step321856 : Forces 13 101 13 [1,7,12,6,4,0,0,11,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step389479 : Forces 13 101 14 [1,7,0,6,4,12,0,11,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step389480 : Forces 13 101 14 [1,7,13,6,4,12,0,11,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step425647 : Forces 13 101 15 [1,7,0,6,4,12,13,11,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425648 : Forces 13 101 15 [1,7,14,6,4,12,13,11,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step442012 : Forces 13 101 16 [1,7,0,6,4,12,13,11,9,14,3,2] [15] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step442013 : Forces 13 101 16 [1,7,15,6,4,12,13,11,9,14,3,2] [] Required := by
  refine collision 1 4 8 12 28 ?_
  decide +kernel

theorem step425649 : Forces 13 101 15 [1,7,0,6,4,12,13,11,9,14,3,2] [] Required := by
  refine splitGap ?_ step442012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step442013⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389481 : Forces 13 101 14 [1,7,0,6,4,12,13,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step425647 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425648⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389482 : Forces 13 101 14 [1,7,0,6,4,12,0,11,9,13,3,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step321857 : Forces 13 101 13 [1,7,0,6,4,12,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step389479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389480⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389481⟩, True.intro⟩, True.intro⟩, step389482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389483 : Forces 13 101 14 [1,7,0,6,4,0,12,11,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step389484 : Forces 13 101 14 [1,7,13,6,4,0,12,11,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step389485 : Forces 13 101 14 [1,7,0,6,4,13,12,11,9,0,3,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step425650 : Forces 13 101 15 [1,7,0,6,4,0,12,11,9,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step425651 : Forces 13 101 15 [1,7,14,6,4,0,12,11,9,13,3,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step425652 : Forces 13 101 15 [1,7,0,6,4,14,12,11,9,13,3,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step389486 : Forces 13 101 14 [1,7,0,6,4,0,12,11,9,13,3,2] [] Required := by
  refine splitGap ?_ step425650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425651⟩, True.intro⟩, True.intro⟩, step425652⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321858 : Forces 13 101 13 [1,7,0,6,4,0,12,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step389483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389484⟩, True.intro⟩, True.intro⟩, step389485⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321859 : Forces 13 101 13 [1,7,0,6,4,0,0,11,9,12,3,2] [] Required := by
  refine priced 9 [(1,p 0x1344731439882c518828c2),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step228367 : Forces 13 101 12 [1,7,0,6,4,0,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step321855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321856⟩, True.intro⟩, True.intro⟩, step321857⟩, step321858⟩, True.intro⟩, True.intro⟩, step321859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228368 : Forces 13 101 12 [1,7,0,6,4,0,0,0,9,11,3,2] [] Required := by
  refine priced 10 [(1,p 0x653447314398834518828c2),(2,p 0x89e318c)] ?_
  decide +kernel

theorem step149745 : Forces 13 101 11 [1,7,0,6,4,0,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step228363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228364⟩, True.intro⟩, True.intro⟩, step228365⟩, step228366⟩, step228367⟩, True.intro⟩, step228368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87641 : Forces 13 101 10 [1,7,0,6,4,0,0,0,9,0,3,2] [] Required := by
  refine advance 3 5 ?_ step149745
  decide +kernel

theorem step87642 : Forces 13 101 10 [1,7,0,6,4,0,0,0,0,9,3,2] [] Required := by
  refine priced 25 [(1,p 0x195533c731431882c518828c2),(1,p 0x195533c631431882c518828c2),(1,p 0x194d13c631431882c418820c2),(6,p 0x2689e318c),(6,p 0x89e318c)] ?_
  decide +kernel

theorem step42339 : Forces 13 101 9 [1,7,0,6,4,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step87636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87637⟩, True.intro⟩, True.intro⟩, step87638⟩, step87639⟩, step87640⟩, step87641⟩, step87642⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19140 : Forces 13 101 8 [1,7,0,6,4,0,0,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step42339
  decide +kernel

theorem step19141 : Forces 13 101 8 [1,0,7,6,4,0,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(161,p 0x6596594c8314418820c3162882),(162,p 0x65965544831439881cc3162882),(887,p 0x659553447314318818c3162882),(80,p 0x65345118c60e1882)] ?_
  decide +kernel

theorem step19142 : Forces 13 101 8 [1,0,0,6,4,7,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(417,p 0x65965324e610728839069a3082),(416,p 0x65965324e61072883906962882),(834,p 0x194d13c739838a1082),(416,p 0x25290a1082)] ?_
  decide +kernel

end Pure13L101
