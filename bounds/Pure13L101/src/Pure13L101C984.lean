import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step72446 : Forces 13 101 10 [1,3,0,0,0,0,7,0,0,5,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step72447 : Forces 13 101 10 [1,3,9,0,0,0,7,0,0,5,6,2] [] Required := by
  refine collision 0 3 9 12 13 ?_
  decide +kernel

theorem step131302 : Forces 13 101 11 [1,3,0,9,0,0,7,0,0,5,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step131303 : Forces 13 101 11 [1,3,10,9,0,0,7,0,0,5,6,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step296981 : Forces 13 101 13 [1,3,0,9,10,0,7,0,0,5,6,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step296982 : Forces 13 101 13 [1,3,12,9,10,0,7,0,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x4c8420318c)] ?_
  decide +kernel

theorem step296983 : Forces 13 101 13 [1,3,0,9,10,12,7,0,0,5,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step296984 : Forces 13 101 13 [1,3,0,9,10,0,7,12,0,5,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step416638 : Forces 13 101 15 [1,3,0,9,10,0,7,0,12,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step416639 : Forces 13 101 15 [1,3,14,9,10,0,7,0,12,5,6,2] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step437533 : Forces 13 101 16 [1,3,0,9,10,14,7,0,12,5,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step437534 : Forces 13 101 16 [1,3,15,9,10,14,7,0,12,5,6,2] [] Required := by
  refine collision 2 4 4 6 24 ?_
  decide +kernel

theorem step437535 : Forces 13 101 16 [1,3,0,9,10,14,7,15,12,5,6,2] [] Required := by
  refine collision 3 7 7 12 40 ?_
  decide +kernel

theorem step416640 : Forces 13 101 15 [1,3,0,9,10,14,7,0,12,5,6,2] [] Required := by
  refine splitGap ?_ step437533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437534⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437535⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437536 : Forces 13 101 16 [1,3,0,9,10,0,7,14,12,5,6,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step437537 : Forces 13 101 16 [1,3,15,9,10,0,7,14,12,5,6,2] [] Required := by
  refine collision 1 5 7 11 37 ?_
  decide +kernel

theorem step437538 : Forces 13 101 16 [1,3,0,9,10,15,7,14,12,5,6,2] [] Required := by
  refine collision 4 6 8 12 25 ?_
  decide +kernel

theorem step416641 : Forces 13 101 15 [1,3,0,9,10,0,7,14,12,5,6,2] [] Required := by
  refine splitGap ?_ step437536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437537⟩, True.intro⟩, True.intro⟩, step437538⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374123 : Forces 13 101 14 [1,3,0,9,10,0,7,0,12,5,6,2] [] Required := by
  refine splitGap ?_ step416638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416639⟩, True.intro⟩, True.intro⟩, step416640⟩, True.intro⟩, step416641⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296985 : Forces 13 101 13 [1,3,0,9,10,0,7,0,12,5,6,2] [] Required := by
  refine advance 9 12 ?_ step374123
  decide +kernel

theorem step206014 : Forces 13 101 12 [1,3,0,9,10,0,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step296981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296982⟩, True.intro⟩, True.intro⟩, step296983⟩, True.intro⟩, step296984⟩, step296985⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131304 : Forces 13 101 11 [1,3,0,9,10,0,7,0,0,5,6,2] [] Required := by
  refine advance 9 11 ?_ step206014
  decide +kernel

theorem step296986 : Forces 13 101 13 [1,3,0,9,0,10,7,0,0,5,6,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step296987 : Forces 13 101 13 [1,3,12,9,0,10,7,0,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x4c8420294a)] ?_
  decide +kernel

theorem step416642 : Forces 13 101 15 [1,3,0,9,12,10,7,0,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step416643 : Forces 13 101 15 [1,3,14,9,12,10,7,0,0,5,6,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step416644 : Forces 13 101 15 [1,3,0,9,12,10,7,14,0,5,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step437539 : Forces 13 101 16 [1,3,0,9,12,10,7,0,14,5,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step437540 : Forces 13 101 16 [1,3,15,9,12,10,7,0,14,5,6,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step437541 : Forces 13 101 16 [1,3,0,9,12,10,7,15,14,5,6,2] [] Required := by
  refine collision 4 7 7 9 29 ?_
  decide +kernel

theorem step416645 : Forces 13 101 15 [1,3,0,9,12,10,7,0,14,5,6,2] [] Required := by
  refine splitGap ?_ step437539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437540⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437541⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374124 : Forces 13 101 14 [1,3,0,9,12,10,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step416642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416643⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416644⟩, step416645⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296988 : Forces 13 101 13 [1,3,0,9,12,10,7,0,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step374124
  decide +kernel

theorem step416646 : Forces 13 101 15 [1,3,0,9,0,10,7,12,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step416647 : Forces 13 101 15 [1,3,14,9,0,10,7,12,0,5,6,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step437542 : Forces 13 101 16 [1,3,0,9,14,10,7,12,0,5,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437543 : Forces 13 101 16 [1,3,15,9,14,10,7,12,0,5,6,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step437544 : Forces 13 101 16 [1,3,0,9,14,10,7,12,15,5,6,2] [] Required := by
  refine collision 3 7 7 12 40 ?_
  decide +kernel

theorem step416648 : Forces 13 101 15 [1,3,0,9,14,10,7,12,0,5,6,2] [] Required := by
  refine splitGap ?_ step437542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437543⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437544⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416649 : Forces 13 101 15 [1,3,0,9,0,10,7,12,14,5,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step374125 : Forces 13 101 14 [1,3,0,9,0,10,7,12,0,5,6,2] [] Required := by
  refine splitGap ?_ step416646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416647⟩, True.intro⟩, step416648⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416649⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296989 : Forces 13 101 13 [1,3,0,9,0,10,7,12,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step374125
  decide +kernel

theorem step296990 : Forces 13 101 13 [1,3,0,9,0,10,7,0,12,5,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step206015 : Forces 13 101 12 [1,3,0,9,0,10,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step296986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296987⟩, True.intro⟩, step296988⟩, True.intro⟩, True.intro⟩, step296989⟩, step296990⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131305 : Forces 13 101 11 [1,3,0,9,0,10,7,0,0,5,6,2] [] Required := by
  refine advance 9 11 ?_ step206015
  decide +kernel

theorem step296991 : Forces 13 101 13 [1,3,0,9,0,0,7,10,0,5,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step296992 : Forces 13 101 13 [1,3,12,9,0,0,7,10,0,5,6,2] [] Required := by
  refine priced 2 [(1,p 0x29291a294a)] ?_
  decide +kernel

theorem step416650 : Forces 13 101 15 [1,3,0,9,12,0,7,10,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step416651 : Forces 13 101 15 [1,3,14,9,12,0,7,10,0,5,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step416652 : Forces 13 101 15 [1,3,0,9,12,14,7,10,0,5,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step437545 : Forces 13 101 16 [1,3,0,9,12,0,7,10,14,5,6,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step437546 : Forces 13 101 16 [1,3,15,9,12,0,7,10,14,5,6,2] [] Required := by
  refine collision 1 4 8 12 27 ?_
  decide +kernel

theorem step437547 : Forces 13 101 16 [1,3,0,9,12,15,7,10,14,5,6,2] [] Required := by
  refine collision 4 6 8 12 27 ?_
  decide +kernel

theorem step416653 : Forces 13 101 15 [1,3,0,9,12,0,7,10,14,5,6,2] [] Required := by
  refine splitGap ?_ step437545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437546⟩, True.intro⟩, True.intro⟩, step437547⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374126 : Forces 13 101 14 [1,3,0,9,12,0,7,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step416650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416651⟩, True.intro⟩, True.intro⟩, step416652⟩, True.intro⟩, True.intro⟩, step416653⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296993 : Forces 13 101 13 [1,3,0,9,12,0,7,10,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step374126
  decide +kernel

theorem step416654 : Forces 13 101 15 [1,3,0,9,0,12,7,10,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step416655 : Forces 13 101 15 [1,3,14,9,0,12,7,10,0,5,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step437548 : Forces 13 101 16 [1,3,0,9,14,12,7,10,0,5,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437549 : Forces 13 101 16 [1,3,15,9,14,12,7,10,0,5,6,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step437550 : Forces 13 101 16 [1,3,0,9,14,12,7,10,15,5,6,2] [] Required := by
  refine collision 4 6 8 11 26 ?_
  decide +kernel

theorem step416656 : Forces 13 101 15 [1,3,0,9,14,12,7,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step437548 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437549⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437550⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416657 : Forces 13 101 15 [1,3,0,9,0,12,7,10,14,5,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step374127 : Forces 13 101 14 [1,3,0,9,0,12,7,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step416654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416655⟩, True.intro⟩, step416656⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416657⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step296994 : Forces 13 101 13 [1,3,0,9,0,12,7,10,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step374127
  decide +kernel

theorem step296995 : Forces 13 101 13 [1,3,0,9,0,0,7,10,12,5,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step206016 : Forces 13 101 12 [1,3,0,9,0,0,7,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step296991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296992⟩, True.intro⟩, step296993⟩, step296994⟩, True.intro⟩, True.intro⟩, step296995⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131306 : Forces 13 101 11 [1,3,0,9,0,0,7,10,0,5,6,2] [] Required := by
  refine advance 9 11 ?_ step206016
  decide +kernel

theorem step131307 : Forces 13 101 11 [1,3,0,9,0,0,7,0,10,5,6,2] [] Required := by
  refine priced 3 [(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step72448 : Forces 13 101 10 [1,3,0,9,0,0,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step131302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131303⟩, True.intro⟩, step131304⟩, step131305⟩, True.intro⟩, step131306⟩, step131307⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131308 : Forces 13 101 11 [1,3,0,0,9,0,7,0,0,5,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step131309 : Forces 13 101 11 [1,3,10,0,9,0,7,0,0,5,6,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step296996 : Forces 13 101 13 [1,3,0,10,9,0,7,0,0,5,6,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step296997 : Forces 13 101 13 [1,3,12,10,9,0,7,0,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x4c8420318c)] ?_
  decide +kernel

theorem step296998 : Forces 13 101 13 [1,3,0,10,9,12,7,0,0,5,6,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step296999 : Forces 13 101 13 [1,3,0,10,9,0,7,12,0,5,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step416658 : Forces 13 101 15 [1,3,0,10,9,0,7,0,12,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step416659 : Forces 13 101 15 [1,3,14,10,9,0,7,0,12,5,6,2] [] Required := by
  refine collision 1 3 8 10 17 ?_
  decide +kernel

theorem step416660 : Forces 13 101 15 [1,3,0,10,9,14,7,0,12,5,6,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step437551 : Forces 13 101 16 [1,3,0,10,9,0,7,14,12,5,6,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step437552 : Forces 13 101 16 [1,3,15,10,9,0,7,14,12,5,6,2] [] Required := by
  refine collision 2 4 8 12 25 ?_
  decide +kernel

theorem step437553 : Forces 13 101 16 [1,3,0,10,9,15,7,14,12,5,6,2] [] Required := by
  refine collision 4 7 7 10 31 ?_
  decide +kernel

theorem step416661 : Forces 13 101 15 [1,3,0,10,9,0,7,14,12,5,6,2] [] Required := by
  refine splitGap ?_ step437551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437552⟩, True.intro⟩, True.intro⟩, step437553⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374128 : Forces 13 101 14 [1,3,0,10,9,0,7,0,12,5,6,2] [] Required := by
  refine splitGap ?_ step416658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416659⟩, True.intro⟩, True.intro⟩, step416660⟩, True.intro⟩, step416661⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297000 : Forces 13 101 13 [1,3,0,10,9,0,7,0,12,5,6,2] [] Required := by
  refine advance 9 12 ?_ step374128
  decide +kernel

theorem step206017 : Forces 13 101 12 [1,3,0,10,9,0,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step296996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step296997⟩, True.intro⟩, True.intro⟩, step296998⟩, True.intro⟩, step296999⟩, step297000⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131310 : Forces 13 101 11 [1,3,0,10,9,0,7,0,0,5,6,2] [] Required := by
  refine advance 9 11 ?_ step206017
  decide +kernel

theorem step131311 : Forces 13 101 11 [1,3,0,0,9,10,7,0,0,5,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x2e890838b1c318818c2),(3334,p 0x84202108)] ?_
  decide +kernel

theorem step297001 : Forces 13 101 13 [1,3,0,0,9,0,7,10,0,5,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step297002 : Forces 13 101 13 [1,3,12,0,9,0,7,10,0,5,6,2] [] Required := by
  refine priced 2 [(1,p 0x1494863182908)] ?_
  decide +kernel

theorem step416662 : Forces 13 101 15 [1,3,0,12,9,0,7,10,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step416663 : Forces 13 101 15 [1,3,14,12,9,0,7,10,0,5,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step416664 : Forces 13 101 15 [1,3,0,12,9,14,7,10,0,5,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step437554 : Forces 13 101 16 [1,3,0,12,9,0,7,10,14,5,6,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step437555 : Forces 13 101 16 [1,3,15,12,9,0,7,10,14,5,6,2] [] Required := by
  refine collision 2 4 8 12 27 ?_
  decide +kernel

theorem step437556 : Forces 13 101 16 [1,3,0,12,9,15,7,10,14,5,6,2] [] Required := by
  refine collision 4 6 7 9 24 ?_
  decide +kernel

theorem step416665 : Forces 13 101 15 [1,3,0,12,9,0,7,10,14,5,6,2] [] Required := by
  refine splitGap ?_ step437554 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437555⟩, True.intro⟩, True.intro⟩, step437556⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step374129 : Forces 13 101 14 [1,3,0,12,9,0,7,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step416662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416663⟩, True.intro⟩, True.intro⟩, step416664⟩, True.intro⟩, True.intro⟩, step416665⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297003 : Forces 13 101 13 [1,3,0,12,9,0,7,10,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step374129
  decide +kernel

theorem step297004 : Forces 13 101 13 [1,3,0,0,9,12,7,10,0,5,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x1494891c318818c2),(3334,p 0x94a42108),(3333,p 0x2108)] ?_
  decide +kernel

theorem step297005 : Forces 13 101 13 [1,3,0,0,9,0,7,10,12,5,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step206018 : Forces 13 101 12 [1,3,0,0,9,0,7,10,0,5,6,2] [] Required := by
  refine splitGap ?_ step297001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297002⟩, step297003⟩, True.intro⟩, step297004⟩, True.intro⟩, True.intro⟩, step297005⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131312 : Forces 13 101 11 [1,3,0,0,9,0,7,10,0,5,6,2] [] Required := by
  refine advance 9 11 ?_ step206018
  decide +kernel

theorem step131313 : Forces 13 101 11 [1,3,0,0,9,0,7,0,10,5,6,2] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step72449 : Forces 13 101 10 [1,3,0,0,9,0,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step131308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131309⟩, step131310⟩, True.intro⟩, step131311⟩, True.intro⟩, step131312⟩, step131313⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72450 : Forces 13 101 10 [1,3,0,0,0,9,7,0,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x4c842059218c6)] ?_
  decide +kernel

theorem step72451 : Forces 13 101 10 [1,3,0,0,0,0,7,9,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x25291a59218c6)] ?_
  decide +kernel

theorem step72452 : Forces 13 101 10 [1,3,0,0,0,0,7,0,9,5,6,2] [] Required := by
  refine priced 3 [(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step33630 : Forces 13 101 9 [1,3,0,0,0,0,7,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step72446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72447⟩, step72448⟩, step72449⟩, step72450⟩, True.intro⟩, step72451⟩, step72452⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14760 : Forces 13 101 8 [1,3,0,0,0,0,7,0,0,5,6,2] [] Required := by
  refine advance 10 12 ?_ step33630
  decide +kernel

theorem step72453 : Forces 13 101 10 [1,3,0,0,0,0,0,7,0,5,6,2] [9] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step72454 : Forces 13 101 10 [1,3,9,0,0,0,0,7,0,5,6,2] [] Required := by
  refine collision 0 3 9 12 13 ?_
  decide +kernel

theorem step131314 : Forces 13 101 11 [1,3,0,9,0,0,0,7,0,5,6,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step131315 : Forces 13 101 11 [1,3,10,9,0,0,0,7,0,5,6,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step297006 : Forces 13 101 13 [1,3,0,9,10,0,0,7,0,5,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step297007 : Forces 13 101 13 [1,3,12,9,10,0,0,7,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x25291e318c)] ?_
  decide +kernel

theorem step416666 : Forces 13 101 15 [1,3,0,9,10,12,0,7,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step437557 : Forces 13 101 16 [1,3,14,9,10,12,0,7,0,5,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step437558 : Forces 13 101 16 [1,3,14,9,10,12,15,7,0,5,6,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step437559 : Forces 13 101 16 [1,3,14,9,10,12,0,7,15,5,6,2] [] Required := by
  refine collision 1 4 8 11 26 ?_
  decide +kernel

theorem step416667 : Forces 13 101 15 [1,3,14,9,10,12,0,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step437557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437558⟩, True.intro⟩, step437559⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437560 : Forces 13 101 16 [1,3,0,9,10,12,14,7,0,5,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437561 : Forces 13 101 16 [1,3,15,9,10,12,14,7,0,5,6,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step437562 : Forces 13 101 16 [1,3,0,9,10,12,14,7,15,5,6,2] [] Required := by
  refine collision 5 7 8 11 26 ?_
  decide +kernel

theorem step416668 : Forces 13 101 15 [1,3,0,9,10,12,14,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step437560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437561⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437562⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416669 : Forces 13 101 15 [1,3,0,9,10,12,0,7,14,5,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step374130 : Forces 13 101 14 [1,3,0,9,10,12,0,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step416666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416667⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416668⟩, True.intro⟩, step416669⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297008 : Forces 13 101 13 [1,3,0,9,10,12,0,7,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step374130
  decide +kernel

theorem step297009 : Forces 13 101 13 [1,3,0,9,10,0,12,7,0,5,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step297010 : Forces 13 101 13 [1,3,0,9,10,0,0,7,12,5,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step206019 : Forces 13 101 12 [1,3,0,9,10,0,0,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step297006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297007⟩, True.intro⟩, True.intro⟩, step297008⟩, step297009⟩, True.intro⟩, step297010⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131316 : Forces 13 101 11 [1,3,0,9,10,0,0,7,0,5,6,2] [] Required := by
  refine advance 9 11 ?_ step206019
  decide +kernel

theorem step297011 : Forces 13 101 13 [1,3,0,9,0,10,0,7,0,5,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step297012 : Forces 13 101 13 [1,3,12,9,0,10,0,7,0,5,6,2] [] Required := by
  refine priced 2 [(1,p 0x14948739c294a),(1,p 0x739c294a)] ?_
  decide +kernel

theorem step416670 : Forces 13 101 15 [1,3,0,9,12,10,0,7,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step437563 : Forces 13 101 16 [1,3,14,9,12,10,0,7,0,5,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step437564 : Forces 13 101 16 [1,3,14,9,12,10,15,7,0,5,6,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step437565 : Forces 13 101 16 [1,3,14,9,12,10,0,7,15,5,6,2] [] Required := by
  refine collision 1 4 8 11 26 ?_
  decide +kernel

theorem step416671 : Forces 13 101 15 [1,3,14,9,12,10,0,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step437563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437564⟩, True.intro⟩, step437565⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416672 : Forces 13 101 15 [1,3,0,9,12,10,14,7,0,5,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step416673 : Forces 13 101 15 [1,3,0,9,12,10,0,7,14,5,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step374131 : Forces 13 101 14 [1,3,0,9,12,10,0,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step416670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416671⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416672⟩, True.intro⟩, step416673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297013 : Forces 13 101 13 [1,3,0,9,12,10,0,7,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step374131
  decide +kernel

theorem step416674 : Forces 13 101 15 [1,3,0,9,0,10,12,7,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step416675 : Forces 13 101 15 [1,3,14,9,0,10,12,7,0,5,6,2] [] Required := by
  refine priced 6 [(1,p 0x1929281a2948)] ?_
  decide +kernel

theorem step437566 : Forces 13 101 16 [1,3,0,9,14,10,12,7,0,5,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437567 : Forces 13 101 16 [1,3,15,9,14,10,12,7,0,5,6,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step437568 : Forces 13 101 16 [1,3,0,9,14,10,12,7,15,5,6,2] [] Required := by
  refine collision 3 6 7 11 33 ?_
  decide +kernel

theorem step416676 : Forces 13 101 15 [1,3,0,9,14,10,12,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step437566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437567⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437568⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416677 : Forces 13 101 15 [1,3,0,9,0,10,12,7,14,5,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step374132 : Forces 13 101 14 [1,3,0,9,0,10,12,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step416674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416675⟩, True.intro⟩, step416676⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416677⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297014 : Forces 13 101 13 [1,3,0,9,0,10,12,7,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step374132
  decide +kernel

theorem step297015 : Forces 13 101 13 [1,3,0,9,0,10,0,7,12,5,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x111ce61a314824418820c2),(3333,p 0x739c294a)] ?_
  decide +kernel

theorem step206020 : Forces 13 101 12 [1,3,0,9,0,10,0,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step297011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297012⟩, True.intro⟩, step297013⟩, True.intro⟩, step297014⟩, True.intro⟩, step297015⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131317 : Forces 13 101 11 [1,3,0,9,0,10,0,7,0,5,6,2] [] Required := by
  refine advance 9 11 ?_ step206020
  decide +kernel

theorem step297016 : Forces 13 101 13 [1,3,0,9,0,0,10,7,0,5,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step297017 : Forces 13 101 13 [1,3,12,9,0,0,10,7,0,5,6,2] [] Required := by
  refine priced 2 [(1,p 0x29291a294a)] ?_
  decide +kernel

theorem step416678 : Forces 13 101 15 [1,3,0,9,12,0,10,7,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step416679 : Forces 13 101 15 [1,3,14,9,12,0,10,7,0,5,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step437569 : Forces 13 101 16 [1,3,0,9,12,14,10,7,0,5,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437570 : Forces 13 101 16 [1,3,15,9,12,14,10,7,0,5,6,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step437571 : Forces 13 101 16 [1,3,0,9,12,14,10,7,15,5,6,2] [] Required := by
  refine collision 4 6 8 11 26 ?_
  decide +kernel

theorem step416680 : Forces 13 101 15 [1,3,0,9,12,14,10,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step437569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437570⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437571⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416681 : Forces 13 101 15 [1,3,0,9,12,0,10,7,14,5,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step374133 : Forces 13 101 14 [1,3,0,9,12,0,10,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step416678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416679⟩, True.intro⟩, True.intro⟩, step416680⟩, True.intro⟩, True.intro⟩, step416681⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297018 : Forces 13 101 13 [1,3,0,9,12,0,10,7,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step374133
  decide +kernel

theorem step416682 : Forces 13 101 15 [1,3,0,9,0,12,10,7,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step416683 : Forces 13 101 15 [1,3,14,9,0,12,10,7,0,5,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step437572 : Forces 13 101 16 [1,3,0,9,14,12,10,7,0,5,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step446202 : Forces 13 101 17 [1,3,15,9,14,12,10,7,0,5,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step446203 : Forces 13 101 17 [1,3,15,9,14,12,10,7,16,5,6,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step437573 : Forces 13 101 16 [1,3,15,9,14,12,10,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step446202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446203⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437574 : Forces 13 101 16 [1,3,0,9,14,12,10,7,15,5,6,2] [] Required := by
  refine collision 4 6 8 11 26 ?_
  decide +kernel

theorem step416684 : Forces 13 101 15 [1,3,0,9,14,12,10,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step437572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437573⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437574⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416685 : Forces 13 101 15 [1,3,0,9,0,12,10,7,14,5,6,2] [] Required := by
  refine priced 6 [(1,p 0x1a314824418820c2)] ?_
  decide +kernel

theorem step374134 : Forces 13 101 14 [1,3,0,9,0,12,10,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step416682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416683⟩, True.intro⟩, step416684⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416685⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297019 : Forces 13 101 13 [1,3,0,9,0,12,10,7,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step374134
  decide +kernel

theorem step297020 : Forces 13 101 13 [1,3,0,9,0,0,10,7,12,5,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step206021 : Forces 13 101 12 [1,3,0,9,0,0,10,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step297016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297017⟩, True.intro⟩, step297018⟩, step297019⟩, True.intro⟩, True.intro⟩, step297020⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131318 : Forces 13 101 11 [1,3,0,9,0,0,10,7,0,5,6,2] [] Required := by
  refine advance 9 11 ?_ step206021
  decide +kernel

theorem step131319 : Forces 13 101 11 [1,3,0,9,0,0,0,7,10,5,6,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step72455 : Forces 13 101 10 [1,3,0,9,0,0,0,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step131314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131315⟩, True.intro⟩, step131316⟩, step131317⟩, step131318⟩, True.intro⟩, step131319⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131320 : Forces 13 101 11 [1,3,0,0,9,0,0,7,0,5,6,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step131321 : Forces 13 101 11 [1,3,10,0,9,0,0,7,0,5,6,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step297021 : Forces 13 101 13 [1,3,0,10,9,0,0,7,0,5,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step297022 : Forces 13 101 13 [1,3,12,10,9,0,0,7,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x25291e318c)] ?_
  decide +kernel

theorem step416686 : Forces 13 101 15 [1,3,0,10,9,12,0,7,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step437575 : Forces 13 101 16 [1,3,14,10,9,12,0,7,0,5,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step437576 : Forces 13 101 16 [1,3,14,10,9,12,15,7,0,5,6,2] [] Required := by
  refine collision 1 4 5 7 27 ?_
  decide +kernel

theorem step437577 : Forces 13 101 16 [1,3,14,10,9,12,0,7,15,5,6,2] [] Required := by
  refine collision 0 4 8 12 28 ?_
  decide +kernel

theorem step416687 : Forces 13 101 15 [1,3,14,10,9,12,0,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step437575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437576⟩, True.intro⟩, step437577⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416688 : Forces 13 101 15 [1,3,0,10,9,12,14,7,0,5,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step416689 : Forces 13 101 15 [1,3,0,10,9,12,0,7,14,5,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step374135 : Forces 13 101 14 [1,3,0,10,9,12,0,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step416686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416687⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416688⟩, True.intro⟩, step416689⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297023 : Forces 13 101 13 [1,3,0,10,9,12,0,7,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step374135
  decide +kernel

theorem step297024 : Forces 13 101 13 [1,3,0,10,9,0,12,7,0,5,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step297025 : Forces 13 101 13 [1,3,0,10,9,0,0,7,12,5,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step206022 : Forces 13 101 12 [1,3,0,10,9,0,0,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step297021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297022⟩, True.intro⟩, True.intro⟩, step297023⟩, step297024⟩, True.intro⟩, step297025⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131322 : Forces 13 101 11 [1,3,0,10,9,0,0,7,0,5,6,2] [] Required := by
  refine advance 9 11 ?_ step206022
  decide +kernel

theorem step297026 : Forces 13 101 13 [1,3,0,0,9,10,0,7,0,5,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step297027 : Forces 13 101 13 [1,3,12,0,9,10,0,7,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step416690 : Forces 13 101 15 [1,3,0,12,9,10,0,7,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step437578 : Forces 13 101 16 [1,3,14,12,9,10,0,7,0,5,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step446204 : Forces 13 101 17 [1,3,14,12,9,10,15,7,0,5,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step446205 : Forces 13 101 17 [1,3,14,12,9,10,15,7,16,5,6,2] [] Required := by
  refine collision 1 4 8 12 29 ?_
  decide +kernel

theorem step437579 : Forces 13 101 16 [1,3,14,12,9,10,15,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step446204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446205⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437580 : Forces 13 101 16 [1,3,14,12,9,10,0,7,15,5,6,2] [] Required := by
  refine collision 2 4 8 11 26 ?_
  decide +kernel

theorem step416691 : Forces 13 101 15 [1,3,14,12,9,10,0,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step437578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437579⟩, True.intro⟩, step437580⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416692 : Forces 13 101 15 [1,3,0,12,9,10,14,7,0,5,6,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step416693 : Forces 13 101 15 [1,3,0,12,9,10,0,7,14,5,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step374136 : Forces 13 101 14 [1,3,0,12,9,10,0,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step416690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416691⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416692⟩, True.intro⟩, step416693⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297028 : Forces 13 101 13 [1,3,0,12,9,10,0,7,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step374136
  decide +kernel

theorem step297029 : Forces 13 101 13 [1,3,0,0,9,10,12,7,0,5,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step297030 : Forces 13 101 13 [1,3,0,0,9,10,0,7,12,5,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step206023 : Forces 13 101 12 [1,3,0,0,9,10,0,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step297026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297027⟩, step297028⟩, True.intro⟩, True.intro⟩, step297029⟩, True.intro⟩, step297030⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131323 : Forces 13 101 11 [1,3,0,0,9,10,0,7,0,5,6,2] [] Required := by
  refine advance 9 11 ?_ step206023
  decide +kernel

theorem step297031 : Forces 13 101 13 [1,3,0,0,9,0,10,7,0,5,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step297032 : Forces 13 101 13 [1,3,12,0,9,0,10,7,0,5,6,2] [] Required := by
  refine priced 2 [(1,p 0x1494863182908)] ?_
  decide +kernel

theorem step416694 : Forces 13 101 15 [1,3,0,12,9,0,10,7,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step416695 : Forces 13 101 15 [1,3,14,12,9,0,10,7,0,5,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step437581 : Forces 13 101 16 [1,3,0,12,9,14,10,7,0,5,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437582 : Forces 13 101 16 [1,3,15,12,9,14,10,7,0,5,6,2] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step437583 : Forces 13 101 16 [1,3,0,12,9,14,10,7,15,5,6,2] [] Required := by
  refine collision 3 6 7 12 35 ?_
  decide +kernel

theorem step416696 : Forces 13 101 15 [1,3,0,12,9,14,10,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step437581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437582⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437583⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416697 : Forces 13 101 15 [1,3,0,12,9,0,10,7,14,5,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step374137 : Forces 13 101 14 [1,3,0,12,9,0,10,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step416694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416695⟩, True.intro⟩, True.intro⟩, step416696⟩, True.intro⟩, True.intro⟩, step416697⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297033 : Forces 13 101 13 [1,3,0,12,9,0,10,7,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step374137
  decide +kernel

theorem step416698 : Forces 13 101 15 [1,3,0,0,9,12,10,7,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step416699 : Forces 13 101 15 [1,3,14,0,9,12,10,7,0,5,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step437584 : Forces 13 101 16 [1,3,0,14,9,12,10,7,0,5,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437585 : Forces 13 101 16 [1,3,15,14,9,12,10,7,0,5,6,2] [] Required := by
  refine collision 2 4 5 8 29 ?_
  decide +kernel

theorem step437586 : Forces 13 101 16 [1,3,0,14,9,12,10,7,15,5,6,2] [] Required := by
  refine collision 3 6 7 12 35 ?_
  decide +kernel

theorem step416700 : Forces 13 101 15 [1,3,0,14,9,12,10,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step437584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437585⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437586⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416701 : Forces 13 101 15 [1,3,0,0,9,12,10,7,14,5,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step374138 : Forces 13 101 14 [1,3,0,0,9,12,10,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step416698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416699⟩, step416700⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416701⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297034 : Forces 13 101 13 [1,3,0,0,9,12,10,7,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step374138
  decide +kernel

theorem step297035 : Forces 13 101 13 [1,3,0,0,9,0,10,7,12,5,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step206024 : Forces 13 101 12 [1,3,0,0,9,0,10,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step297031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297032⟩, step297033⟩, True.intro⟩, step297034⟩, True.intro⟩, True.intro⟩, step297035⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131324 : Forces 13 101 11 [1,3,0,0,9,0,10,7,0,5,6,2] [] Required := by
  refine advance 9 11 ?_ step206024
  decide +kernel

theorem step131325 : Forces 13 101 11 [1,3,0,0,9,0,0,7,10,5,6,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step72456 : Forces 13 101 10 [1,3,0,0,9,0,0,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step131320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131321⟩, step131322⟩, True.intro⟩, step131323⟩, step131324⟩, True.intro⟩, step131325⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131326 : Forces 13 101 11 [1,3,0,0,0,9,0,7,0,5,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step131327 : Forces 13 101 11 [1,3,10,0,0,9,0,7,0,5,6,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step297036 : Forces 13 101 13 [1,3,0,10,0,9,0,7,0,5,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step297037 : Forces 13 101 13 [1,3,12,10,0,9,0,7,0,5,6,2] [] Required := by
  refine priced 2 [(1,p 0x14948739c294a),(1,p 0x739c294a)] ?_
  decide +kernel

theorem step416702 : Forces 13 101 15 [1,3,0,10,12,9,0,7,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step437587 : Forces 13 101 16 [1,3,14,10,12,9,0,7,0,5,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step437588 : Forces 13 101 16 [1,3,14,10,12,9,15,7,0,5,6,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step437589 : Forces 13 101 16 [1,3,14,10,12,9,0,7,15,5,6,2] [] Required := by
  refine collision 0 4 8 12 28 ?_
  decide +kernel

theorem step416703 : Forces 13 101 15 [1,3,14,10,12,9,0,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step437587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437588⟩, True.intro⟩, step437589⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416704 : Forces 13 101 15 [1,3,0,10,12,9,14,7,0,5,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step416705 : Forces 13 101 15 [1,3,0,10,12,9,0,7,14,5,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step374139 : Forces 13 101 14 [1,3,0,10,12,9,0,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step416702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416703⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416704⟩, True.intro⟩, step416705⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297038 : Forces 13 101 13 [1,3,0,10,12,9,0,7,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step374139
  decide +kernel

theorem step416706 : Forces 13 101 15 [1,3,0,10,0,9,12,7,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step416707 : Forces 13 101 15 [1,3,14,10,0,9,12,7,0,5,6,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step437590 : Forces 13 101 16 [1,3,0,10,14,9,12,7,0,5,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437591 : Forces 13 101 16 [1,3,15,10,14,9,12,7,0,5,6,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step437592 : Forces 13 101 16 [1,3,0,10,14,9,12,7,15,5,6,2] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step416708 : Forces 13 101 15 [1,3,0,10,14,9,12,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step437590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437591⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437592⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416709 : Forces 13 101 15 [1,3,0,10,0,9,12,7,14,5,6,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step374140 : Forces 13 101 14 [1,3,0,10,0,9,12,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step416706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416707⟩, True.intro⟩, step416708⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416709⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297039 : Forces 13 101 13 [1,3,0,10,0,9,12,7,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step374140
  decide +kernel

theorem step297040 : Forces 13 101 13 [1,3,0,10,0,9,0,7,12,5,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x111ce61a314824418820c2),(3333,p 0x739c294a)] ?_
  decide +kernel

theorem step206025 : Forces 13 101 12 [1,3,0,10,0,9,0,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step297036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297037⟩, True.intro⟩, step297038⟩, True.intro⟩, step297039⟩, True.intro⟩, step297040⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131328 : Forces 13 101 11 [1,3,0,10,0,9,0,7,0,5,6,2] [] Required := by
  refine advance 9 11 ?_ step206025
  decide +kernel

theorem step297041 : Forces 13 101 13 [1,3,0,0,10,9,0,7,0,5,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step297042 : Forces 13 101 13 [1,3,12,0,10,9,0,7,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step416710 : Forces 13 101 15 [1,3,0,12,10,9,0,7,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step437593 : Forces 13 101 16 [1,3,14,12,10,9,0,7,0,5,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step437594 : Forces 13 101 16 [1,3,14,12,10,9,15,7,0,5,6,2] [] Required := by
  refine collision 3 5 6 8 22 ?_
  decide +kernel

theorem step437595 : Forces 13 101 16 [1,3,14,12,10,9,0,7,15,5,6,2] [] Required := by
  refine collision 2 4 8 11 26 ?_
  decide +kernel

theorem step416711 : Forces 13 101 15 [1,3,14,12,10,9,0,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step437593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437594⟩, True.intro⟩, step437595⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step437596 : Forces 13 101 16 [1,3,0,12,10,9,14,7,0,5,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437597 : Forces 13 101 16 [1,3,15,12,10,9,14,7,0,5,6,2] [] Required := by
  refine collision 1 4 5 8 30 ?_
  decide +kernel

theorem step437598 : Forces 13 101 16 [1,3,0,12,10,9,14,7,15,5,6,2] [] Required := by
  refine collision 4 7 7 11 33 ?_
  decide +kernel

theorem step416712 : Forces 13 101 15 [1,3,0,12,10,9,14,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step437596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437597⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437598⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step416713 : Forces 13 101 15 [1,3,0,12,10,9,0,7,14,5,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step374141 : Forces 13 101 14 [1,3,0,12,10,9,0,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step416710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416711⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416712⟩, True.intro⟩, step416713⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297043 : Forces 13 101 13 [1,3,0,12,10,9,0,7,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step374141
  decide +kernel

theorem step297044 : Forces 13 101 13 [1,3,0,0,10,9,12,7,0,5,6,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step297045 : Forces 13 101 13 [1,3,0,0,10,9,0,7,12,5,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step206026 : Forces 13 101 12 [1,3,0,0,10,9,0,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step297041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297042⟩, step297043⟩, True.intro⟩, True.intro⟩, step297044⟩, True.intro⟩, step297045⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131329 : Forces 13 101 11 [1,3,0,0,10,9,0,7,0,5,6,2] [] Required := by
  refine advance 9 11 ?_ step206026
  decide +kernel

theorem step297046 : Forces 13 101 13 [1,3,0,0,0,9,10,7,0,5,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step297047 : Forces 13 101 13 [1,3,12,0,0,9,10,7,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x2529162108)] ?_
  decide +kernel

theorem step416714 : Forces 13 101 15 [1,3,0,12,0,9,10,7,0,5,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step416715 : Forces 13 101 15 [1,3,14,12,0,9,10,7,0,5,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step416716 : Forces 13 101 15 [1,3,0,12,14,9,10,7,0,5,6,2] [] Required := by
  refine collision 3 5 5 8 26 ?_
  decide +kernel

theorem step416717 : Forces 13 101 15 [1,3,0,12,0,9,10,7,14,5,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step374142 : Forces 13 101 14 [1,3,0,12,0,9,10,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step416714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step416715⟩, True.intro⟩, step416716⟩, True.intro⟩, True.intro⟩, True.intro⟩, step416717⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step297048 : Forces 13 101 13 [1,3,0,12,0,9,10,7,0,5,6,2] [] Required := by
  refine advance 9 12 ?_ step374142
  decide +kernel

theorem step297049 : Forces 13 101 13 [1,3,0,0,12,9,10,7,0,5,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x1494891c318818c2),(3334,p 0x94a42108),(3333,p 0x2108)] ?_
  decide +kernel

theorem step297050 : Forces 13 101 13 [1,3,0,0,0,9,10,7,12,5,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step206027 : Forces 13 101 12 [1,3,0,0,0,9,10,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step297046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step297047⟩, step297048⟩, step297049⟩, True.intro⟩, True.intro⟩, True.intro⟩, step297050⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131330 : Forces 13 101 11 [1,3,0,0,0,9,10,7,0,5,6,2] [] Required := by
  refine advance 9 11 ?_ step206027
  decide +kernel

theorem step131331 : Forces 13 101 11 [1,3,0,0,0,9,0,7,10,5,6,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step72457 : Forces 13 101 10 [1,3,0,0,0,9,0,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step131326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step131327⟩, step131328⟩, step131329⟩, True.intro⟩, step131330⟩, True.intro⟩, step131331⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72458 : Forces 13 101 10 [1,3,0,0,0,0,9,7,0,5,6,2] [] Required := by
  refine priced 1 [(1,p 0x25291a59218c6)] ?_
  decide +kernel

theorem step72459 : Forces 13 101 10 [1,3,0,0,0,0,0,7,9,5,6,2] [] Required := by
  refine priced 18 [(1,p 0x4d344f2c518828c2),(1,p 0x4d13cd24418820c2),(1,p 0x44f34b1c318818c2)] ?_
  decide +kernel

theorem step33631 : Forces 13 101 9 [1,3,0,0,0,0,0,7,0,5,6,2] [] Required := by
  refine splitGap ?_ step72453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72454⟩, step72455⟩, step72456⟩, step72457⟩, step72458⟩, True.intro⟩, step72459⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14761 : Forces 13 101 8 [1,3,0,0,0,0,0,7,0,5,6,2] [] Required := by
  refine advance 10 12 ?_ step33631
  decide +kernel

end Pure13L101
