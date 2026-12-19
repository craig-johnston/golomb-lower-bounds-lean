import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step23901 : Forces 13 101 9 [1,2,0,0,0,0,5,0,0,7,6,4] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step23902 : Forces 13 101 9 [1,2,8,0,0,0,5,0,0,7,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step53484 : Forces 13 101 10 [1,2,0,8,0,0,5,0,0,7,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step53485 : Forces 13 101 10 [1,2,9,8,0,0,5,0,0,7,6,4] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step53486 : Forces 13 101 10 [1,2,0,8,9,0,5,0,0,7,6,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step170152 : Forces 13 101 12 [1,2,0,8,0,9,5,0,0,7,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step170153 : Forces 13 101 12 [1,2,11,8,0,9,5,0,0,7,6,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step257780 : Forces 13 101 13 [1,2,0,8,11,9,5,0,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step257781 : Forces 13 101 13 [1,2,12,8,11,9,5,0,0,7,6,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step257782 : Forces 13 101 13 [1,2,0,8,11,9,5,12,0,7,6,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step257783 : Forces 13 101 13 [1,2,0,8,11,9,5,0,12,7,6,4] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step170154 : Forces 13 101 12 [1,2,0,8,11,9,5,0,0,7,6,4] [] Required := by
  refine splitGap ?_ step257780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257781⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257782⟩, step257783⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257784 : Forces 13 101 13 [1,2,0,8,0,9,5,11,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step257785 : Forces 13 101 13 [1,2,12,8,0,9,5,11,0,7,6,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step432575 : Forces 13 101 16 [1,2,0,8,12,9,5,11,0,7,6,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432576 : Forces 13 101 16 [1,2,15,8,12,9,5,11,0,7,6,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step432577 : Forces 13 101 16 [1,2,0,8,12,9,5,11,15,7,6,4] [] Required := by
  refine collision 4 7 7 9 26 ?_
  decide +kernel

theorem step404760 : Forces 13 101 15 [1,2,0,8,12,9,5,11,0,7,6,4] [] Required := by
  refine splitGap ?_ step432575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432576⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432577⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350779 : Forces 13 101 14 [1,2,0,8,12,9,5,11,0,7,6,4] [] Required := by
  refine advance 5 7 ?_ step404760
  decide +kernel

theorem step257786 : Forces 13 101 13 [1,2,0,8,12,9,5,11,0,7,6,4] [] Required := by
  refine advance 9 11 ?_ step350779
  decide +kernel

theorem step257787 : Forces 13 101 13 [1,2,0,8,0,9,5,11,12,7,6,4] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step170155 : Forces 13 101 12 [1,2,0,8,0,9,5,11,0,7,6,4] [] Required := by
  refine splitGap ?_ step257784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257785⟩, True.intro⟩, step257786⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257787⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257788 : Forces 13 101 13 [1,2,0,8,0,9,5,0,11,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step257789 : Forces 13 101 13 [1,2,12,8,0,9,5,0,11,7,6,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step432578 : Forces 13 101 16 [1,2,0,8,12,9,5,0,11,7,6,4] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step432579 : Forces 13 101 16 [1,2,15,8,12,9,5,0,11,7,6,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step432580 : Forces 13 101 16 [1,2,0,8,12,9,5,15,11,7,6,4] [] Required := by
  refine collision 4 7 7 9 26 ?_
  decide +kernel

theorem step404761 : Forces 13 101 15 [1,2,0,8,12,9,5,0,11,7,6,4] [] Required := by
  refine splitGap ?_ step432578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432579⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432580⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350780 : Forces 13 101 14 [1,2,0,8,12,9,5,0,11,7,6,4] [] Required := by
  refine advance 5 7 ?_ step404761
  decide +kernel

theorem step257790 : Forces 13 101 13 [1,2,0,8,12,9,5,0,11,7,6,4] [] Required := by
  refine advance 9 11 ?_ step350780
  decide +kernel

theorem step257791 : Forces 13 101 13 [1,2,0,8,0,9,5,12,11,7,6,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step170156 : Forces 13 101 12 [1,2,0,8,0,9,5,0,11,7,6,4] [] Required := by
  refine splitGap ?_ step257788 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257789⟩, True.intro⟩, step257790⟩, True.intro⟩, True.intro⟩, step257791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104438 : Forces 13 101 11 [1,2,0,8,0,9,5,0,0,7,6,4] [] Required := by
  refine splitGap ?_ step170152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170153⟩, True.intro⟩, step170154⟩, True.intro⟩, True.intro⟩, step170155⟩, step170156⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53487 : Forces 13 101 10 [1,2,0,8,0,9,5,0,0,7,6,4] [] Required := by
  refine advance 10 12 ?_ step104438
  decide +kernel

theorem step170157 : Forces 13 101 12 [1,2,0,8,0,0,5,9,0,7,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step170158 : Forces 13 101 12 [1,2,11,8,0,0,5,9,0,7,6,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step257792 : Forces 13 101 13 [1,2,0,8,11,0,5,9,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step257793 : Forces 13 101 13 [1,2,12,8,11,0,5,9,0,7,6,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step257794 : Forces 13 101 13 [1,2,0,8,11,12,5,9,0,7,6,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step257795 : Forces 13 101 13 [1,2,0,8,11,0,5,9,12,7,6,4] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step170159 : Forces 13 101 12 [1,2,0,8,11,0,5,9,0,7,6,4] [] Required := by
  refine splitGap ?_ step257792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257793⟩, True.intro⟩, True.intro⟩, step257794⟩, True.intro⟩, True.intro⟩, step257795⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257796 : Forces 13 101 13 [1,2,0,8,0,11,5,9,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step257797 : Forces 13 101 13 [1,2,12,8,0,11,5,9,0,7,6,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step432581 : Forces 13 101 16 [1,2,0,8,12,11,5,9,0,7,6,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432582 : Forces 13 101 16 [1,2,15,8,12,11,5,9,0,7,6,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step432583 : Forces 13 101 16 [1,2,0,8,12,11,5,9,15,7,6,4] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step404762 : Forces 13 101 15 [1,2,0,8,12,11,5,9,0,7,6,4] [] Required := by
  refine splitGap ?_ step432581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432582⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432583⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350781 : Forces 13 101 14 [1,2,0,8,12,11,5,9,0,7,6,4] [] Required := by
  refine advance 6 8 ?_ step404762
  decide +kernel

theorem step257798 : Forces 13 101 13 [1,2,0,8,12,11,5,9,0,7,6,4] [] Required := by
  refine advance 9 11 ?_ step350781
  decide +kernel

theorem step257799 : Forces 13 101 13 [1,2,0,8,0,11,5,9,12,7,6,4] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step170160 : Forces 13 101 12 [1,2,0,8,0,11,5,9,0,7,6,4] [] Required := by
  refine splitGap ?_ step257796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257797⟩, True.intro⟩, step257798⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257799⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170161 : Forces 13 101 12 [1,2,0,8,0,0,5,9,11,7,6,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step104439 : Forces 13 101 11 [1,2,0,8,0,0,5,9,0,7,6,4] [] Required := by
  refine splitGap ?_ step170157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170158⟩, True.intro⟩, step170159⟩, step170160⟩, True.intro⟩, True.intro⟩, step170161⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53488 : Forces 13 101 10 [1,2,0,8,0,0,5,9,0,7,6,4] [] Required := by
  refine advance 10 12 ?_ step104439
  decide +kernel

theorem step170162 : Forces 13 101 12 [1,2,0,8,0,0,5,0,9,7,6,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step170163 : Forces 13 101 12 [1,2,11,8,0,0,5,0,9,7,6,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step257800 : Forces 13 101 13 [1,2,0,8,11,0,5,0,9,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step257801 : Forces 13 101 13 [1,2,12,8,11,0,5,0,9,7,6,4] [] Required := by
  refine collision 1 4 8 11 22 ?_
  decide +kernel

theorem step257802 : Forces 13 101 13 [1,2,0,8,11,12,5,0,9,7,6,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step257803 : Forces 13 101 13 [1,2,0,8,11,0,5,12,9,7,6,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step170164 : Forces 13 101 12 [1,2,0,8,11,0,5,0,9,7,6,4] [] Required := by
  refine splitGap ?_ step257800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257801⟩, True.intro⟩, True.intro⟩, step257802⟩, True.intro⟩, step257803⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170165 : Forces 13 101 12 [1,2,0,8,0,11,5,0,9,7,6,4] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step170166 : Forces 13 101 12 [1,2,0,8,0,0,5,11,9,7,6,4] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step104440 : Forces 13 101 11 [1,2,0,8,0,0,5,0,9,7,6,4] [] Required := by
  refine splitGap ?_ step170162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170163⟩, True.intro⟩, step170164⟩, step170165⟩, True.intro⟩, step170166⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53489 : Forces 13 101 10 [1,2,0,8,0,0,5,0,9,7,6,4] [] Required := by
  refine advance 10 12 ?_ step104440
  decide +kernel

theorem step23903 : Forces 13 101 9 [1,2,0,8,0,0,5,0,0,7,6,4] [] Required := by
  refine splitGap ?_ step53484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53485⟩, True.intro⟩, step53486⟩, step53487⟩, True.intro⟩, step53488⟩, step53489⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53490 : Forces 13 101 10 [1,2,0,0,8,0,5,0,0,7,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step53491 : Forces 13 101 10 [1,2,9,0,8,0,5,0,0,7,6,4] [] Required := by
  refine priced 10001 [(625,p 0xca64a0e44731478a41852082902),(938,p 0xaa2420e3c63142108),(2187,p 0x2a89083863182108),(625,p 0x1084063182108)] ?_
  decide +kernel

theorem step53492 : Forces 13 101 10 [1,2,0,9,8,0,5,0,0,7,6,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step53493 : Forces 13 101 10 [1,2,0,0,8,9,5,0,0,7,6,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step170167 : Forces 13 101 12 [1,2,0,0,8,0,5,9,0,7,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step170168 : Forces 13 101 12 [1,2,11,0,8,0,5,9,0,7,6,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step257804 : Forces 13 101 13 [1,2,0,11,8,0,5,9,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step257805 : Forces 13 101 13 [1,2,12,11,8,0,5,9,0,7,6,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step257806 : Forces 13 101 13 [1,2,0,11,8,12,5,9,0,7,6,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step257807 : Forces 13 101 13 [1,2,0,11,8,0,5,9,12,7,6,4] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step170169 : Forces 13 101 12 [1,2,0,11,8,0,5,9,0,7,6,4] [] Required := by
  refine splitGap ?_ step257804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257805⟩, True.intro⟩, True.intro⟩, step257806⟩, True.intro⟩, True.intro⟩, step257807⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257808 : Forces 13 101 13 [1,2,0,0,8,11,5,9,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step257809 : Forces 13 101 13 [1,2,12,0,8,11,5,9,0,7,6,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step432584 : Forces 13 101 16 [1,2,0,12,8,11,5,9,0,7,6,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432585 : Forces 13 101 16 [1,2,15,12,8,11,5,9,0,7,6,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step432586 : Forces 13 101 16 [1,2,0,12,8,11,5,9,15,7,6,4] [] Required := by
  refine collision 3 6 7 10 31 ?_
  decide +kernel

theorem step404763 : Forces 13 101 15 [1,2,0,12,8,11,5,9,0,7,6,4] [] Required := by
  refine splitGap ?_ step432584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432585⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432586⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350782 : Forces 13 101 14 [1,2,0,12,8,11,5,9,0,7,6,4] [] Required := by
  refine advance 6 8 ?_ step404763
  decide +kernel

theorem step257810 : Forces 13 101 13 [1,2,0,12,8,11,5,9,0,7,6,4] [] Required := by
  refine advance 9 11 ?_ step350782
  decide +kernel

theorem step257811 : Forces 13 101 13 [1,2,0,0,8,11,5,9,12,7,6,4] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step170170 : Forces 13 101 12 [1,2,0,0,8,11,5,9,0,7,6,4] [] Required := by
  refine splitGap ?_ step257808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257809⟩, step257810⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257811⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170171 : Forces 13 101 12 [1,2,0,0,8,0,5,9,11,7,6,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step104441 : Forces 13 101 11 [1,2,0,0,8,0,5,9,0,7,6,4] [] Required := by
  refine splitGap ?_ step170167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170168⟩, step170169⟩, True.intro⟩, step170170⟩, True.intro⟩, True.intro⟩, step170171⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53494 : Forces 13 101 10 [1,2,0,0,8,0,5,9,0,7,6,4] [] Required := by
  refine advance 10 12 ?_ step104441
  decide +kernel

theorem step170172 : Forces 13 101 12 [1,2,0,0,8,0,5,0,9,7,6,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step170173 : Forces 13 101 12 [1,2,11,0,8,0,5,0,9,7,6,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step257812 : Forces 13 101 13 [1,2,0,11,8,0,5,0,9,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step257813 : Forces 13 101 13 [1,2,12,11,8,0,5,0,9,7,6,4] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step257814 : Forces 13 101 13 [1,2,0,11,8,12,5,0,9,7,6,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step257815 : Forces 13 101 13 [1,2,0,11,8,0,5,12,9,7,6,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step170174 : Forces 13 101 12 [1,2,0,11,8,0,5,0,9,7,6,4] [] Required := by
  refine splitGap ?_ step257812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257813⟩, True.intro⟩, True.intro⟩, step257814⟩, True.intro⟩, step257815⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170175 : Forces 13 101 12 [1,2,0,0,8,11,5,0,9,7,6,4] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step170176 : Forces 13 101 12 [1,2,0,0,8,0,5,11,9,7,6,4] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step104442 : Forces 13 101 11 [1,2,0,0,8,0,5,0,9,7,6,4] [] Required := by
  refine splitGap ?_ step170172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170173⟩, step170174⟩, True.intro⟩, step170175⟩, True.intro⟩, step170176⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53495 : Forces 13 101 10 [1,2,0,0,8,0,5,0,9,7,6,4] [] Required := by
  refine advance 10 12 ?_ step104442
  decide +kernel

theorem step23904 : Forces 13 101 9 [1,2,0,0,8,0,5,0,0,7,6,4] [] Required := by
  refine splitGap ?_ step53490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53491⟩, step53492⟩, True.intro⟩, step53493⟩, True.intro⟩, step53494⟩, step53495⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23905 : Forces 13 101 9 [1,2,0,0,0,8,5,0,0,7,6,4] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step23906 : Forces 13 101 9 [1,2,0,0,0,0,5,8,0,7,6,4] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step53496 : Forces 13 101 10 [1,2,0,0,0,0,5,0,8,7,6,4] [9] Required := by
  refine priced 18 [(1,p 0xc92839344f2c518828c2),(1,p 0x99283913cd24418820c2),(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step53497 : Forces 13 101 10 [1,2,9,0,0,0,5,0,8,7,6,4] [] Required := by
  refine priced 10001 [(159,p 0x64b41c89e68a41852082902),(793,p 0x4c941c89e68841842082102),(159,p 0x4c941c79a58841842082102),(1270,p 0x4c841c79a2908),(476,p 0x162108)] ?_
  decide +kernel

theorem step53498 : Forces 13 101 10 [1,2,0,9,0,0,5,0,8,7,6,4] [] Required := by
  refine priced 10002 [(1667,p 0x54941c89e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step53499 : Forces 13 101 10 [1,2,0,0,9,0,5,0,8,7,6,4] [] Required := by
  refine priced 10000 [(3333,p 0x4c841c78c628b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step53500 : Forces 13 101 10 [1,2,0,0,0,9,5,0,8,7,6,4] [] Required := by
  refine priced 10000 [(1333,p 0x54941c420c3cd24418820c2),(667,p 0x26420e3cb1c318818c2),(667,p 0x162108)] ?_
  decide +kernel

theorem step53501 : Forces 13 101 10 [1,2,0,0,0,0,5,9,8,7,6,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step23907 : Forces 13 101 9 [1,2,0,0,0,0,5,0,8,7,6,4] [] Required := by
  refine splitGap ?_ step53496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53497⟩, step53498⟩, step53499⟩, step53500⟩, True.intro⟩, step53501⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10884 : Forces 13 101 8 [1,2,0,0,0,0,5,0,0,7,6,4] [] Required := by
  refine splitGap ?_ step23901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23902⟩, step23903⟩, step23904⟩, step23905⟩, True.intro⟩, step23906⟩, step23907⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4329 : Forces 13 101 7 [1,2,0,0,0,0,0,5,0,0,0,4] [6] Required := by
  refine priced 18 [(1,p 0x32cb262504d344f2c518828c2),(1,p 0x32cb24a504d13cd24418820c2),(1,p 0x32ca64a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step4330 : Forces 13 101 7 [1,2,6,0,0,0,0,5,0,0,0,4] [] Required := by
  refine priced 9999 [(377,p 0x1965931282a9a278c41862083102),(189,p 0x196592d282a9a268a41852082902),(566,p 0x1965529282289a58841842082102),(566,p 0x6552529226962108),(1132,p 0x195494a479a294a)] ?_
  decide +kernel

theorem step10885 : Forces 13 101 8 [1,2,0,6,0,0,0,5,0,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x196593128269a239482c518828c2),(1,p 0x1965925282689e314824418820c2),(1,p 0x1965325282279a29481c318818c2)] ?_
  decide +kernel

theorem step10886 : Forces 13 101 8 [1,2,7,6,0,0,0,5,0,0,0,4] [] Required := by
  refine priced 18 [(1,p 0xcb2c9894134d11ca40a51852882942),(1,p 0x1965925282689e3148),(1,p 0x1965325282279a2948)] ?_
  decide +kernel

theorem step10887 : Forces 13 101 8 [1,2,0,6,7,0,0,5,0,0,0,4] [] Required := by
  refine priced 10002 [(175,p 0xcb2c9894174c8314418834618830c2),(176,p 0xcb2c9894154c8314418834618830c2),(409,p 0xcb2c98941544831441882c518828c2),(176,p 0xcb2c96941544831441882c518828c2),(58,p 0xcb2b94941134631431882c518828c2)] ?_
  decide +kernel

theorem step23908 : Forces 13 101 9 [1,2,0,6,0,7,0,5,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step23909 : Forces 13 101 9 [1,2,8,6,0,7,0,5,0,0,0,4] [] Required := by
  refine priced 10001 [(411,p 0x65964c4a0a92731118a40c51852882942),(222,p 0x65964c4a0992731118a40c51852882942),(126,p 0x65964b4a0990731118a40a51852882942),(159,p 0x6595ca4a0990731114a40a51852882942),(601,p 0x32ca64a50448398314a),(32,p 0xcb2992940839c294a),(31,p 0x32a92948839c294a),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step23910 : Forces 13 101 9 [1,2,0,6,8,7,0,5,0,0,0,4] [] Required := by
  refine priced 40 [(1,p 0x65964c4a0a92730839441c83c618830c2),(2,p 0x65964c4a0992730839439c82c518828c2),(1,p 0x65964b4a0992730839439c82c518828c2),(1,p 0x5ca52839ce)] ?_
  decide +kernel

theorem step23911 : Forces 13 101 9 [1,2,0,6,0,7,8,5,0,0,0,4] [] Required := by
  refine priced 10000 [(217,p 0x65964c4a05a4e292622414834618830c2),(218,p 0x65964c4a05a4e292622414834518828c2),(869,p 0x32caa525025271e314824418820c2),(435,p 0x2e5294)] ?_
  decide +kernel

theorem step23912 : Forces 13 101 9 [1,2,0,6,0,7,0,5,8,0,0,4] [] Required := by
  refine priced 10003 [(417,p 0x659314918a41728e626414834618830c2),(83,p 0x659314918a41524e622394834618830c2),(667,p 0x6592d4914a41320e61a314824418820c2)] ?_
  decide +kernel

theorem step53502 : Forces 13 101 10 [1,2,0,6,0,7,0,5,0,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step53503 : Forces 13 101 10 [1,2,9,6,0,7,0,5,0,8,0,4] [] Required := by
  refine priced 9999 [(526,p 0x3262d464c4a0a9473111ca40c51862883142),(527,p 0x64c5a8a94941320e61a2948),(526,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step53504 : Forces 13 101 10 [1,2,0,6,9,7,0,5,0,8,0,4] [] Required := by
  refine priced 9997 [(476,p 0x3262d464c4a0a92730839441c834618830c2),(476,p 0x3262d464c4a0992730839439c82c518828c2),(477,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step53505 : Forces 13 101 10 [1,2,0,6,0,7,9,5,0,8,0,4] [] Required := by
  refine priced 10002 [(159,p 0x3262d464c4a05a4e29262241482c518828c2),(317,p 0x3262d464b4a0524e25262241482c518828c2),(953,p 0x19316a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step53506 : Forces 13 101 10 [1,2,0,6,0,7,0,5,9,8,0,4] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step104443 : Forces 13 101 11 [1,2,0,6,0,7,0,5,0,8,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step104444 : Forces 13 101 11 [1,2,10,6,0,7,0,5,0,8,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step104445 : Forces 13 101 11 [1,2,0,6,10,7,0,5,0,8,9,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step104446 : Forces 13 101 11 [1,2,0,6,0,7,10,5,0,8,9,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step104447 : Forces 13 101 11 [1,2,0,6,0,7,0,5,10,8,9,4] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step53507 : Forces 13 101 10 [1,2,0,6,0,7,0,5,0,8,9,4] [] Required := by
  refine splitGap ?_ step104443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104444⟩, True.intro⟩, step104445⟩, True.intro⟩, step104446⟩, True.intro⟩, step104447⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23913 : Forces 13 101 9 [1,2,0,6,0,7,0,5,0,8,0,4] [] Required := by
  refine splitGap ?_ step53502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53503⟩, True.intro⟩, step53504⟩, True.intro⟩, step53505⟩, True.intro⟩, step53506⟩, True.intro⟩, step53507⟩, True.intro⟩
  decide +kernel

theorem step53508 : Forces 13 101 10 [1,2,0,6,0,7,0,5,0,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step53509 : Forces 13 101 10 [1,2,9,6,0,7,0,5,0,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step53510 : Forces 13 101 10 [1,2,0,6,9,7,0,5,0,0,8,4] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0a92730939441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step104448 : Forces 13 101 11 [1,2,0,6,0,7,9,5,0,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step104449 : Forces 13 101 11 [1,2,10,6,0,7,9,5,0,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step104450 : Forces 13 101 11 [1,2,0,6,10,7,9,5,0,0,8,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step104451 : Forces 13 101 11 [1,2,0,6,0,7,9,5,10,0,8,4] [] Required := by
  refine priced 9996 [(333,p 0xc98a48c5205a8e294626414834618830c2),(1000,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step170177 : Forces 13 101 12 [1,2,0,6,0,7,9,5,0,10,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step170178 : Forces 13 101 12 [1,2,11,6,0,7,9,5,0,10,8,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step170179 : Forces 13 101 12 [1,2,0,6,11,7,9,5,0,10,8,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step170180 : Forces 13 101 12 [1,2,0,6,0,7,9,5,11,10,8,4] [] Required := by
  refine collision 5 8 8 10 21 ?_
  decide +kernel

theorem step104452 : Forces 13 101 11 [1,2,0,6,0,7,9,5,0,10,8,4] [] Required := by
  refine splitGap ?_ step170177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170178⟩, True.intro⟩, step170179⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170180⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53511 : Forces 13 101 10 [1,2,0,6,0,7,9,5,0,0,8,4] [] Required := by
  refine splitGap ?_ step104448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104449⟩, True.intro⟩, step104450⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104451⟩, step104452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104453 : Forces 13 101 11 [1,2,0,6,0,7,0,5,9,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step104454 : Forces 13 101 11 [1,2,10,6,0,7,0,5,9,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step104455 : Forces 13 101 11 [1,2,0,6,10,7,0,5,9,0,8,4] [] Required := by
  refine priced 9998 [(417,p 0xc98a48c520b94730939441c834618830c2),(416,p 0xc98a48c520a92730839439c834618830c2),(834,p 0x5294)] ?_
  decide +kernel

theorem step104456 : Forces 13 101 11 [1,2,0,6,0,7,10,5,9,0,8,4] [] Required := by
  refine priced 9996 [(333,p 0xc98a48c5205a8e294626414834618830c2),(1000,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step104457 : Forces 13 101 11 [1,2,0,6,0,7,0,5,9,10,8,4] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step53512 : Forces 13 101 10 [1,2,0,6,0,7,0,5,9,0,8,4] [] Required := by
  refine splitGap ?_ step104453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104454⟩, True.intro⟩, step104455⟩, True.intro⟩, step104456⟩, True.intro⟩, True.intro⟩, step104457⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104458 : Forces 13 101 11 [1,2,0,6,0,7,0,5,0,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step104459 : Forces 13 101 11 [1,2,10,6,0,7,0,5,0,9,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step104460 : Forces 13 101 11 [1,2,0,6,10,7,0,5,0,9,8,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step104461 : Forces 13 101 11 [1,2,0,6,0,7,10,5,0,9,8,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step104462 : Forces 13 101 11 [1,2,0,6,0,7,0,5,10,9,8,4] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step53513 : Forces 13 101 10 [1,2,0,6,0,7,0,5,0,9,8,4] [] Required := by
  refine splitGap ?_ step104458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104459⟩, True.intro⟩, step104460⟩, True.intro⟩, step104461⟩, True.intro⟩, step104462⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23914 : Forces 13 101 9 [1,2,0,6,0,7,0,5,0,0,8,4] [] Required := by
  refine splitGap ?_ step53508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53509⟩, True.intro⟩, step53510⟩, True.intro⟩, step53511⟩, True.intro⟩, step53512⟩, step53513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10888 : Forces 13 101 8 [1,2,0,6,0,7,0,5,0,0,0,4] [] Required := by
  refine splitGap ?_ step23908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23909⟩, True.intro⟩, step23910⟩, True.intro⟩, step23911⟩, True.intro⟩, step23912⟩, step23913⟩, step23914⟩, True.intro⟩
  decide +kernel

theorem step23915 : Forces 13 101 9 [1,2,0,6,0,0,7,5,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c9a239482c518828c2),(1,p 0xcb2c92940949c89e314824418820c2),(1,p 0x6594c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step23916 : Forces 13 101 9 [1,2,8,6,0,0,7,5,0,0,0,4] [] Required := by
  refine priced 10001 [(411,p 0x65964c4a0524e4d118a40c51852882942),(222,p 0x65964c4a04a4e4d118a40c51852882942),(126,p 0x65964b4a04a4e45118a40a51852882942),(159,p 0x6595ca4a04a4e45114a40a51852882942),(601,p 0x19653252822314a),(32,p 0x1965325281a294a),(31,p 0x65525291a294a),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step23917 : Forces 13 101 9 [1,2,0,6,8,0,7,5,0,0,0,4] [] Required := by
  refine priced 10000 [(370,p 0x65964c4a0524e4c831441882c518828c2),(186,p 0x65964b4a0524e4c831441882c518828c2),(370,p 0x65964b4a04a4e4c831439882c518828c2),(185,p 0x6595494a04a4e44731431882c518828c2),(926,p 0x2e5294)] ?_
  decide +kernel

theorem step23918 : Forces 13 101 9 [1,2,0,6,0,8,7,5,0,0,0,4] [] Required := by
  refine priced 10000 [(217,p 0x65964c4a05a4e292622414834618830c2),(218,p 0x65964c4a05a4e292622414834518828c2),(869,p 0x32caa525025271e314824418820c2),(435,p 0x2e5294)] ?_
  decide +kernel

theorem step23919 : Forces 13 101 9 [1,2,0,6,0,0,7,5,8,0,0,4] [] Required := by
  refine priced 9999 [(909,p 0x659314918a40a51c9a239482c518828c2),(121,p 0x32c96a48a52099a294824418820c2),(182,p 0x64a52889a294824418820c2),(485,p 0xb5ac318c)] ?_
  decide +kernel

theorem step53514 : Forces 13 101 10 [1,2,0,6,0,0,7,5,0,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step53515 : Forces 13 101 10 [1,2,9,6,0,0,7,5,0,8,0,4] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step53516 : Forces 13 101 10 [1,2,0,6,9,0,7,5,0,8,0,4] [] Required := by
  refine priced 10001 [(159,p 0x3262d464c4a0624e54931441882c518828c2),(952,p 0x3262d464a4a0524e44831439882c518828c2),(476,p 0xb5ac318c)] ?_
  decide +kernel

theorem step53517 : Forces 13 101 10 [1,2,0,6,0,9,7,5,0,8,0,4] [] Required := by
  refine priced 10002 [(159,p 0x3262d464c4a05a4e29262241482c518828c2),(317,p 0x3262d464b4a0524e25262241482c518828c2),(953,p 0x19316a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step53518 : Forces 13 101 10 [1,2,0,6,0,0,7,5,9,8,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step104463 : Forces 13 101 11 [1,2,0,6,0,0,7,5,0,8,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step104464 : Forces 13 101 11 [1,2,10,6,0,0,7,5,0,8,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step104465 : Forces 13 101 11 [1,2,0,6,10,0,7,5,0,8,9,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step104466 : Forces 13 101 11 [1,2,0,6,0,10,7,5,0,8,9,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step104467 : Forces 13 101 11 [1,2,0,6,0,0,7,5,10,8,9,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step53519 : Forces 13 101 10 [1,2,0,6,0,0,7,5,0,8,9,4] [] Required := by
  refine splitGap ?_ step104463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104464⟩, True.intro⟩, step104465⟩, step104466⟩, True.intro⟩, True.intro⟩, step104467⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23920 : Forces 13 101 9 [1,2,0,6,0,0,7,5,0,8,0,4] [] Required := by
  refine splitGap ?_ step53514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53515⟩, True.intro⟩, step53516⟩, step53517⟩, True.intro⟩, True.intro⟩, step53518⟩, True.intro⟩, step53519⟩, True.intro⟩
  decide +kernel

theorem step23921 : Forces 13 101 9 [1,2,0,6,0,0,7,5,0,0,8,4] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step10889 : Forces 13 101 8 [1,2,0,6,0,0,7,5,0,0,0,4] [] Required := by
  refine splitGap ?_ step23915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23916⟩, True.intro⟩, step23917⟩, step23918⟩, True.intro⟩, True.intro⟩, step23919⟩, step23920⟩, step23921⟩, True.intro⟩
  decide +kernel

theorem step10890 : Forces 13 101 8 [1,2,0,6,0,0,0,5,7,0,0,4] [] Required := by
  refine priced 10005 [(219,p 0xcb2629231482a9a2394834618830c2),(601,p 0xcb2629231482a9a239482c518828c2),(164,p 0xcb262922d482699a314824418820c2),(164,p 0x65729492689a294824418820c2),(327,p 0xb5ac318c)] ?_
  decide +kernel

theorem step23922 : Forces 13 101 9 [1,2,0,6,0,0,0,5,0,7,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step23923 : Forces 13 101 9 [1,2,8,6,0,0,0,5,0,7,0,4] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8c98941755320a41051862883142),(104,p 0x64c5a8c9894175531ca40e51862883142),(48,p 0x64c5a8c9894175511ca40e51862883142),(19,p 0x64c5a8c9894174511ca40e51852882942),(200,p 0x64c5a8c98941745118a40c51852882942),(200,p 0x64c5a8c98941545118a40c51852882942),(19,p 0x64c5a8c96941545118a40c51852882942),(19,p 0x64c5a8c96941144f18a40a51852882942),(57,p 0x19316a325a504513c52902946),(38,p 0x19316a3252504513c52902946),(19,p 0x19316a2a52504513452902946),(915,p 0xc98b50a4a489e314a)] ?_
  decide +kernel

theorem step23924 : Forces 13 101 9 [1,2,0,6,8,0,0,5,0,7,0,4] [] Required := by
  refine priced 10000 [(333,p 0x64c5a8c9894154c8314418834618830c2),(334,p 0x64c5a8c98941544831439882c518828c2),(333,p 0x64c5a8c96941544831439882c518828c2),(333,p 0x2d6b1e318c)] ?_
  decide +kernel

theorem step53520 : Forces 13 101 10 [1,2,0,6,0,8,0,5,0,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step53521 : Forces 13 101 10 [1,2,9,6,0,8,0,5,0,7,0,4] [] Required := by
  refine priced 9999 [(526,p 0x3262d464c4a0a9473111ca40c51862883142),(527,p 0x64c5a8a94941320e61a2948),(526,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step53522 : Forces 13 101 10 [1,2,0,6,9,8,0,5,0,7,0,4] [] Required := by
  refine priced 9997 [(476,p 0x3262d464c4a0a92730839441c834618830c2),(476,p 0x3262d464c4a0992730839439c82c518828c2),(477,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step104468 : Forces 13 101 11 [1,2,0,6,0,8,9,5,0,7,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step104469 : Forces 13 101 11 [1,2,10,6,0,8,9,5,0,7,0,4] [] Required := by
  refine priced 10000 [(588,p 0x64c5a8c98940a49c88e520528c2944),(588,p 0xc98b51729281e3148),(589,p 0x3262d429291a2948)] ?_
  decide +kernel

theorem step104470 : Forces 13 101 11 [1,2,0,6,10,8,9,5,0,7,0,4] [] Required := by
  refine priced 9 [(1,p 0x64c5a8c94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step104471 : Forces 13 101 11 [1,2,0,6,0,8,9,5,10,7,0,4] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step104472 : Forces 13 101 11 [1,2,0,6,0,8,9,5,0,7,10,4] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step53523 : Forces 13 101 10 [1,2,0,6,0,8,9,5,0,7,0,4] [] Required := by
  refine splitGap ?_ step104468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104469⟩, True.intro⟩, step104470⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104471⟩, True.intro⟩, step104472⟩, True.intro⟩
  decide +kernel

theorem step53524 : Forces 13 101 10 [1,2,0,6,0,8,0,5,9,7,0,4] [] Required := by
  refine priced 10000 [(667,p 0x3262d4316918b41324e62239482c518828c2),(666,p 0x19316a18b49320e61e314824418820c2)] ?_
  decide +kernel

theorem step104473 : Forces 13 101 11 [1,2,0,6,0,8,0,5,0,7,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step104474 : Forces 13 101 11 [1,2,10,6,0,8,0,5,0,7,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step104475 : Forces 13 101 11 [1,2,0,6,10,8,0,5,0,7,9,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step170181 : Forces 13 101 12 [1,2,0,6,0,8,10,5,0,7,9,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step170182 : Forces 13 101 12 [1,2,11,6,0,8,10,5,0,7,9,4] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step170183 : Forces 13 101 12 [1,2,0,6,11,8,10,5,0,7,9,4] [] Required := by
  refine priced 10000 [(455,p 0xc98940a49c4a4c34618830c2),(454,p 0xc98940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step170184 : Forces 13 101 12 [1,2,0,6,0,8,10,5,11,7,9,4] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step104476 : Forces 13 101 11 [1,2,0,6,0,8,10,5,0,7,9,4] [] Required := by
  refine splitGap ?_ step170181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170182⟩, True.intro⟩, step170183⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170184⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104477 : Forces 13 101 11 [1,2,0,6,0,8,0,5,10,7,9,4] [] Required := by
  refine priced 10003 [(417,p 0x1528e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step53525 : Forces 13 101 10 [1,2,0,6,0,8,0,5,0,7,9,4] [] Required := by
  refine splitGap ?_ step104473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104474⟩, True.intro⟩, step104475⟩, True.intro⟩, step104476⟩, True.intro⟩, step104477⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23925 : Forces 13 101 9 [1,2,0,6,0,8,0,5,0,7,0,4] [] Required := by
  refine splitGap ?_ step53520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53521⟩, True.intro⟩, step53522⟩, True.intro⟩, step53523⟩, True.intro⟩, step53524⟩, True.intro⟩, step53525⟩, True.intro⟩
  decide +kernel

theorem step53526 : Forces 13 101 10 [1,2,0,6,0,0,8,5,0,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step53527 : Forces 13 101 10 [1,2,9,6,0,0,8,5,0,7,0,4] [] Required := by
  refine priced 10001 [(411,p 0x3262d464c4a0524e4d118a40c51852882942),(222,p 0x3262d464c4a04a4e4d118a40c51852882942),(126,p 0x3262d464b4a04a4e45118a40a51852882942),(159,p 0x3262d45ca4a04a4e45114a40a51852882942),(601,p 0xc98b513252822314a),(32,p 0xc98b51325281a294a),(31,p 0x62d625291a294a),(665,p 0x5ad6)] ?_
  decide +kernel

theorem step53528 : Forces 13 101 10 [1,2,0,6,9,0,8,5,0,7,0,4] [] Required := by
  refine priced 10001 [(159,p 0x3262d464c4a0624e54931441882c518828c2),(952,p 0x3262d464a4a0524e44831439882c518828c2),(476,p 0xb5ac318c)] ?_
  decide +kernel

theorem step53529 : Forces 13 101 10 [1,2,0,6,0,9,8,5,0,7,0,4] [] Required := by
  refine priced 10002 [(476,p 0x3262d464c4a0524e25262241482c518828c2),(953,p 0x19316a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step53530 : Forces 13 101 10 [1,2,0,6,0,0,8,5,9,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step53531 : Forces 13 101 10 [1,2,0,6,0,0,8,5,0,7,9,4] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step23926 : Forces 13 101 9 [1,2,0,6,0,0,8,5,0,7,0,4] [] Required := by
  refine splitGap ?_ step53526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53527⟩, True.intro⟩, step53528⟩, step53529⟩, True.intro⟩, True.intro⟩, step53530⟩, True.intro⟩, step53531⟩, True.intro⟩
  decide +kernel

theorem step23927 : Forces 13 101 9 [1,2,0,6,0,0,0,5,8,7,0,4] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d23168269a239482c518828c2),(666,p 0x3262d431692689e314824418820c2)] ?_
  decide +kernel

theorem step53532 : Forces 13 101 10 [1,2,0,6,0,0,0,5,0,7,8,4] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step53533 : Forces 13 101 10 [1,2,9,6,0,0,0,5,0,7,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step53534 : Forces 13 101 10 [1,2,0,6,9,0,0,5,0,7,8,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step104478 : Forces 13 101 11 [1,2,0,6,0,9,0,5,0,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step104479 : Forces 13 101 11 [1,2,10,6,0,9,0,5,0,7,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step104480 : Forces 13 101 11 [1,2,0,6,10,9,0,5,0,7,8,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step104481 : Forces 13 101 11 [1,2,0,6,0,9,10,5,0,7,8,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step104482 : Forces 13 101 11 [1,2,0,6,0,9,0,5,10,7,8,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step53535 : Forces 13 101 10 [1,2,0,6,0,9,0,5,0,7,8,4] [] Required := by
  refine splitGap ?_ step104478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104479⟩, True.intro⟩, step104480⟩, True.intro⟩, step104481⟩, True.intro⟩, step104482⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104483 : Forces 13 101 11 [1,2,0,6,0,0,9,5,0,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step104484 : Forces 13 101 11 [1,2,10,6,0,0,9,5,0,7,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step170185 : Forces 13 101 12 [1,2,0,6,10,0,9,5,0,7,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step170186 : Forces 13 101 12 [1,2,11,6,10,0,9,5,0,7,8,4] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step350783 : Forces 13 101 14 [1,2,0,6,10,11,9,5,0,7,8,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step350784 : Forces 13 101 14 [1,2,13,6,10,11,9,5,0,7,8,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step350785 : Forces 13 101 14 [1,2,0,6,10,11,9,5,13,7,8,4] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step257816 : Forces 13 101 13 [1,2,0,6,10,11,9,5,0,7,8,4] [] Required := by
  refine splitGap ?_ step350783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350784⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350785⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170187 : Forces 13 101 12 [1,2,0,6,10,11,9,5,0,7,8,4] [] Required := by
  refine advance 10 12 ?_ step257816
  decide +kernel

theorem step170188 : Forces 13 101 12 [1,2,0,6,10,0,9,5,11,7,8,4] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step104485 : Forces 13 101 11 [1,2,0,6,10,0,9,5,0,7,8,4] [] Required := by
  refine splitGap ?_ step170185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170186⟩, True.intro⟩, True.intro⟩, step170187⟩, True.intro⟩, True.intro⟩, step170188⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104486 : Forces 13 101 11 [1,2,0,6,0,10,9,5,0,7,8,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step104487 : Forces 13 101 11 [1,2,0,6,0,0,9,5,10,7,8,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step53536 : Forces 13 101 10 [1,2,0,6,0,0,9,5,0,7,8,4] [] Required := by
  refine splitGap ?_ step104483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104484⟩, True.intro⟩, step104485⟩, step104486⟩, True.intro⟩, True.intro⟩, step104487⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53537 : Forces 13 101 10 [1,2,0,6,0,0,0,5,9,7,8,4] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step23928 : Forces 13 101 9 [1,2,0,6,0,0,0,5,0,7,8,4] [] Required := by
  refine splitGap ?_ step53532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53533⟩, True.intro⟩, step53534⟩, step53535⟩, step53536⟩, True.intro⟩, step53537⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10891 : Forces 13 101 8 [1,2,0,6,0,0,0,5,0,7,0,4] [] Required := by
  refine splitGap ?_ step23922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23923⟩, True.intro⟩, step23924⟩, step23925⟩, step23926⟩, True.intro⟩, step23927⟩, True.intro⟩, step23928⟩, True.intro⟩
  decide +kernel

end Pure13L101
