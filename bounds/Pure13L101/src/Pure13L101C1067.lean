import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step34697 : Forces 13 101 9 [1,4,0,3,0,6,7,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e25062239482c518828c2),(1,p 0xcb2ca64a0e21061e314824418820c2),(1,p 0x6594d321071a29481c318818c2)] ?_
  decide +kernel

theorem step34698 : Forces 13 101 9 [1,4,8,3,0,6,7,0,0,0,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step34699 : Forces 13 101 9 [1,4,0,3,8,6,7,0,0,0,0,2] [] Required := by
  refine priced 9998 [(476,p 0x659659290714830941442083c718838c2),(476,p 0x196594c941c420c24418820c2),(953,p 0x32aa64210),(714,p 0x325294)] ?_
  decide +kernel

theorem step74041 : Forces 13 101 10 [1,4,0,3,0,6,7,8,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step74042 : Forces 13 101 10 [1,4,9,3,0,6,7,8,0,0,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step74043 : Forces 13 101 10 [1,4,0,3,9,6,7,8,0,0,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step74044 : Forces 13 101 10 [1,4,0,3,0,6,7,8,9,0,0,2] [] Required := by
  refine priced 9996 [(270,p 0x32c98a48c520628e29462649483c618830c2),(1081,p 0xcb25a9229481e314824418820c2)] ?_
  decide +kernel

theorem step133656 : Forces 13 101 11 [1,4,0,3,0,6,7,8,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step133657 : Forces 13 101 11 [1,4,10,3,0,6,7,8,0,9,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step133658 : Forces 13 101 11 [1,4,0,3,10,6,7,8,0,9,0,2] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step133659 : Forces 13 101 11 [1,4,0,3,0,6,7,8,10,9,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d231682239482c518828c2),(666,p 0x3262d431691e314824418820c2)] ?_
  decide +kernel

theorem step133660 : Forces 13 101 11 [1,4,0,3,0,6,7,8,0,9,10,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step74045 : Forces 13 101 10 [1,4,0,3,0,6,7,8,0,9,0,2] [] Required := by
  refine splitGap ?_ step133656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133657⟩, True.intro⟩, step133658⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133659⟩, True.intro⟩, step133660⟩, True.intro⟩
  decide +kernel

theorem step133661 : Forces 13 101 11 [1,4,0,3,0,6,7,8,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step133662 : Forces 13 101 11 [1,4,10,3,0,6,7,8,0,0,9,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step133663 : Forces 13 101 11 [1,4,0,3,10,6,7,8,0,0,9,2] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step301757 : Forces 13 101 13 [1,4,0,3,0,6,7,8,10,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step301758 : Forces 13 101 13 [1,4,12,3,0,6,7,8,10,0,9,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step301759 : Forces 13 101 13 [1,4,0,3,12,6,7,8,10,0,9,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step301760 : Forces 13 101 13 [1,4,0,3,0,6,7,8,10,12,9,2] [] Required := by
  refine collision 5 8 9 11 21 ?_
  decide +kernel

theorem step209576 : Forces 13 101 12 [1,4,0,3,0,6,7,8,10,0,9,2] [] Required := by
  refine splitGap ?_ step301757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301758⟩, True.intro⟩, step301759⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133664 : Forces 13 101 11 [1,4,0,3,0,6,7,8,10,0,9,2] [] Required := by
  refine advance 10 12 ?_ step209576
  decide +kernel

theorem step133665 : Forces 13 101 11 [1,4,0,3,0,6,7,8,0,10,9,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step74046 : Forces 13 101 10 [1,4,0,3,0,6,7,8,0,0,9,2] [] Required := by
  refine splitGap ?_ step133661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133662⟩, True.intro⟩, step133663⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133664⟩, step133665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34700 : Forces 13 101 9 [1,4,0,3,0,6,7,8,0,0,0,2] [] Required := by
  refine splitGap ?_ step74041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74042⟩, True.intro⟩, step74043⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74044⟩, step74045⟩, step74046⟩, True.intro⟩
  decide +kernel

theorem step34701 : Forces 13 101 9 [1,4,0,3,0,6,7,0,8,0,0,2] [] Required := by
  refine priced 7 [(1,p 0x65931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step74047 : Forces 13 101 10 [1,4,0,3,0,6,7,0,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step74048 : Forces 13 101 10 [1,4,9,3,0,6,7,0,0,8,0,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step74049 : Forces 13 101 10 [1,4,0,3,9,6,7,0,0,8,0,2] [] Required := by
  refine priced 10003 [(128,p 0x3262d4659290714830941442083c718838c2),(385,p 0x3262d4655290712830841442083c618830c2),(513,p 0xc98b5194c941c420c24418820c2),(1795,p 0x316b264210)] ?_
  decide +kernel

theorem step133666 : Forces 13 101 11 [1,4,0,3,0,6,7,9,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step133667 : Forces 13 101 11 [1,4,10,3,0,6,7,9,0,8,0,2] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step133668 : Forces 13 101 11 [1,4,0,3,10,6,7,9,0,8,0,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step133669 : Forces 13 101 11 [1,4,0,3,0,6,7,9,10,8,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d231682239482c518828c2),(666,p 0x3262d431691e314824418820c2)] ?_
  decide +kernel

theorem step209577 : Forces 13 101 12 [1,4,0,3,0,6,7,9,0,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step209578 : Forces 13 101 12 [1,4,11,3,0,6,7,9,0,8,10,2] [] Required := by
  refine collision 1 4 9 11 18 ?_
  decide +kernel

theorem step209579 : Forces 13 101 12 [1,4,0,3,11,6,7,9,0,8,10,2] [] Required := by
  refine collision 3 6 9 12 20 ?_
  decide +kernel

theorem step209580 : Forces 13 101 12 [1,4,0,3,0,6,7,9,11,8,10,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step133670 : Forces 13 101 11 [1,4,0,3,0,6,7,9,0,8,10,2] [] Required := by
  refine splitGap ?_ step209577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209578⟩, True.intro⟩, step209579⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209580⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74050 : Forces 13 101 10 [1,4,0,3,0,6,7,9,0,8,0,2] [] Required := by
  refine splitGap ?_ step133666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133667⟩, True.intro⟩, step133668⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133669⟩, True.intro⟩, step133670⟩, True.intro⟩
  decide +kernel

theorem step74051 : Forces 13 101 10 [1,4,0,3,0,6,7,0,9,8,0,2] [] Required := by
  refine priced 13 [(1,p 0x3262d431692a4a0e25061e39482c418820c2),(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step133671 : Forces 13 101 11 [1,4,0,3,0,6,7,0,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step133672 : Forces 13 101 11 [1,4,10,3,0,6,7,0,0,8,9,2] [] Required := by
  refine collision 1 4 9 11 17 ?_
  decide +kernel

theorem step133673 : Forces 13 101 11 [1,4,0,3,10,6,7,0,0,8,9,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step133674 : Forces 13 101 11 [1,4,0,3,0,6,7,10,0,8,9,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step133675 : Forces 13 101 11 [1,4,0,3,0,6,7,0,10,8,9,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step74052 : Forces 13 101 10 [1,4,0,3,0,6,7,0,0,8,9,2] [] Required := by
  refine splitGap ?_ step133671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133672⟩, True.intro⟩, step133673⟩, True.intro⟩, True.intro⟩, step133674⟩, step133675⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34702 : Forces 13 101 9 [1,4,0,3,0,6,7,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step74047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74048⟩, True.intro⟩, step74049⟩, True.intro⟩, True.intro⟩, step74050⟩, step74051⟩, True.intro⟩, step74052⟩, True.intro⟩
  decide +kernel

theorem step74053 : Forces 13 101 10 [1,4,0,3,0,6,7,0,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step74054 : Forces 13 101 10 [1,4,9,3,0,6,7,0,0,0,8,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step74055 : Forces 13 101 10 [1,4,0,3,9,6,7,0,0,0,8,2] [] Required := by
  refine priced 9997 [(370,p 0x19659290714830941442083c718838c2),(741,p 0x6554c841c420c24418820c2),(1852,p 0xaa64210),(1111,p 0x2a4a52)] ?_
  decide +kernel

theorem step209581 : Forces 13 101 12 [1,4,0,3,0,6,7,9,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step209582 : Forces 13 101 12 [1,4,11,3,0,6,7,9,0,0,8,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step209583 : Forces 13 101 12 [1,4,0,3,11,6,7,9,0,0,8,2] [] Required := by
  refine priced 9 [(1,p 0x32c94940949c4a4c2c518828c2),(1,p 0x2a4a52),(1,p 0x5294)] ?_
  decide +kernel

theorem step301761 : Forces 13 101 13 [1,4,0,3,0,6,7,9,11,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step301762 : Forces 13 101 13 [1,4,12,3,0,6,7,9,11,0,8,2] [] Required := by
  refine collision 0 4 7 9 20 ?_
  decide +kernel

theorem step301763 : Forces 13 101 13 [1,4,0,3,12,6,7,9,11,0,8,2] [] Required := by
  refine priced 25 [(1,p 0x19314918a40c51c528c3c618830c2),(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step301764 : Forces 13 101 13 [1,4,0,3,0,6,7,9,11,12,8,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step209584 : Forces 13 101 12 [1,4,0,3,0,6,7,9,11,0,8,2] [] Required := by
  refine splitGap ?_ step301761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301762⟩, True.intro⟩, step301763⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301765 : Forces 13 101 13 [1,4,0,3,0,6,7,9,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step301766 : Forces 13 101 13 [1,4,12,3,0,6,7,9,0,11,8,2] [] Required := by
  refine collision 1 4 9 11 19 ?_
  decide +kernel

theorem step301767 : Forces 13 101 13 [1,4,0,3,12,6,7,9,0,11,8,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step301768 : Forces 13 101 13 [1,4,0,3,0,6,7,9,12,11,8,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step209585 : Forces 13 101 12 [1,4,0,3,0,6,7,9,0,11,8,2] [] Required := by
  refine splitGap ?_ step301765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301766⟩, True.intro⟩, step301767⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301768⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133676 : Forces 13 101 11 [1,4,0,3,0,6,7,9,0,0,8,2] [] Required := by
  refine splitGap ?_ step209581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209582⟩, True.intro⟩, step209583⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209584⟩, step209585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74056 : Forces 13 101 10 [1,4,0,3,0,6,7,9,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step133676
  decide +kernel

theorem step209586 : Forces 13 101 12 [1,4,0,3,0,6,7,0,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step209587 : Forces 13 101 12 [1,4,11,3,0,6,7,0,9,0,8,2] [] Required := by
  refine priced 8 [(1,p 0x192949264a0e21061e3148),(1,p 0xc94a49321071a2948)] ?_
  decide +kernel

theorem step301769 : Forces 13 101 13 [1,4,0,3,11,6,7,0,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step301770 : Forces 13 101 13 [1,4,12,3,11,6,7,0,9,0,8,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step301771 : Forces 13 101 13 [1,4,0,3,11,6,7,12,9,0,8,2] [] Required := by
  refine priced 25 [(1,p 0x19314918a40c51c528c3c618830c2),(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step301772 : Forces 13 101 13 [1,4,0,3,11,6,7,0,9,12,8,2] [] Required := by
  refine collision 3 6 9 11 20 ?_
  decide +kernel

theorem step209588 : Forces 13 101 12 [1,4,0,3,11,6,7,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step301769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301770⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301771⟩, True.intro⟩, step301772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301773 : Forces 13 101 13 [1,4,0,3,0,6,7,11,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step301774 : Forces 13 101 13 [1,4,12,3,0,6,7,11,9,0,8,2] [] Required := by
  refine collision 0 4 7 9 20 ?_
  decide +kernel

theorem step301775 : Forces 13 101 13 [1,4,0,3,12,6,7,11,9,0,8,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step301776 : Forces 13 101 13 [1,4,0,3,0,6,7,11,9,12,8,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step209589 : Forces 13 101 12 [1,4,0,3,0,6,7,11,9,0,8,2] [] Required := by
  refine splitGap ?_ step301773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301774⟩, True.intro⟩, step301775⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301777 : Forces 13 101 13 [1,4,0,3,0,6,7,0,9,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step301778 : Forces 13 101 13 [1,4,12,3,0,6,7,0,9,11,8,2] [] Required := by
  refine collision 1 4 9 11 19 ?_
  decide +kernel

theorem step301779 : Forces 13 101 13 [1,4,0,3,12,6,7,0,9,11,8,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step301780 : Forces 13 101 13 [1,4,0,3,0,6,7,12,9,11,8,2] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step209590 : Forces 13 101 12 [1,4,0,3,0,6,7,0,9,11,8,2] [] Required := by
  refine splitGap ?_ step301777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301778⟩, True.intro⟩, step301779⟩, True.intro⟩, True.intro⟩, step301780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133677 : Forces 13 101 11 [1,4,0,3,0,6,7,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step209586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209587⟩, True.intro⟩, step209588⟩, True.intro⟩, True.intro⟩, step209589⟩, True.intro⟩, step209590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74057 : Forces 13 101 10 [1,4,0,3,0,6,7,0,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step133677
  decide +kernel

theorem step209591 : Forces 13 101 12 [1,4,0,3,0,6,7,0,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step209592 : Forces 13 101 12 [1,4,11,3,0,6,7,0,0,9,8,2] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step209593 : Forces 13 101 12 [1,4,0,3,11,6,7,0,0,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step301781 : Forces 13 101 13 [1,4,0,3,0,6,7,11,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step301782 : Forces 13 101 13 [1,4,12,3,0,6,7,11,0,9,8,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step301783 : Forces 13 101 13 [1,4,0,3,12,6,7,11,0,9,8,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step417901 : Forces 13 101 15 [1,4,0,3,0,6,7,11,12,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step417902 : Forces 13 101 15 [1,4,14,3,0,6,7,11,12,9,8,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step417903 : Forces 13 101 15 [1,4,0,3,14,6,7,11,12,9,8,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step376433 : Forces 13 101 14 [1,4,0,3,0,6,7,11,12,9,8,2] [] Required := by
  refine splitGap ?_ step417901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417902⟩, True.intro⟩, step417903⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301784 : Forces 13 101 13 [1,4,0,3,0,6,7,11,12,9,8,2] [] Required := by
  refine advance 5 7 ?_ step376433
  decide +kernel

theorem step209594 : Forces 13 101 12 [1,4,0,3,0,6,7,11,0,9,8,2] [] Required := by
  refine splitGap ?_ step301781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301782⟩, True.intro⟩, step301783⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301784⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301785 : Forces 13 101 13 [1,4,0,3,0,6,7,0,11,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step301786 : Forces 13 101 13 [1,4,12,3,0,6,7,0,11,9,8,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step301787 : Forces 13 101 13 [1,4,0,3,12,6,7,0,11,9,8,2] [] Required := by
  refine collision 3 7 8 11 28 ?_
  decide +kernel

theorem step301788 : Forces 13 101 13 [1,4,0,3,0,6,7,12,11,9,8,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step209595 : Forces 13 101 12 [1,4,0,3,0,6,7,0,11,9,8,2] [] Required := by
  refine splitGap ?_ step301785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301786⟩, True.intro⟩, step301787⟩, True.intro⟩, True.intro⟩, step301788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133678 : Forces 13 101 11 [1,4,0,3,0,6,7,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step209591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209592⟩, True.intro⟩, step209593⟩, True.intro⟩, True.intro⟩, step209594⟩, step209595⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74058 : Forces 13 101 10 [1,4,0,3,0,6,7,0,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step133678
  decide +kernel

theorem step34703 : Forces 13 101 9 [1,4,0,3,0,6,7,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step74053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74054⟩, True.intro⟩, step74055⟩, True.intro⟩, True.intro⟩, step74056⟩, step74057⟩, step74058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15471 : Forces 13 101 8 [1,4,0,3,0,6,7,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step34697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34698⟩, True.intro⟩, step34699⟩, True.intro⟩, True.intro⟩, step34700⟩, step34701⟩, step34702⟩, step34703⟩, True.intro⟩
  decide +kernel

theorem step34704 : Forces 13 101 9 [1,4,0,3,0,6,0,7,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step34705 : Forces 13 101 9 [1,4,8,3,0,6,0,7,0,0,0,2] [] Required := by
  refine priced 10000 [(357,p 0x65964c4a0a9473111ca40c51862883142),(357,p 0xcb2a94941320e61a2948),(1429,p 0xcb299294111ce61a2948)] ?_
  decide +kernel

theorem step34706 : Forces 13 101 9 [1,4,0,3,8,6,0,7,0,0,0,2] [] Required := by
  refine priced 9997 [(417,p 0x65964c4a0a94730939441c834618830c2),(416,p 0x65964c4a0a92730839441c834618830c2),(1250,p 0x2e5294)] ?_
  decide +kernel

theorem step74059 : Forces 13 101 10 [1,4,0,3,0,6,8,7,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step74060 : Forces 13 101 10 [1,4,9,3,0,6,8,7,0,0,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step74061 : Forces 13 101 10 [1,4,0,3,9,6,8,7,0,0,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step74062 : Forces 13 101 10 [1,4,0,3,0,6,8,7,9,0,0,2] [] Required := by
  refine priced 9996 [(270,p 0x32c98a48c520628e29462649483c618830c2),(1081,p 0xcb25a9229481e314824418820c2)] ?_
  decide +kernel

theorem step133679 : Forces 13 101 11 [1,4,0,3,0,6,8,7,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step133680 : Forces 13 101 11 [1,4,10,3,0,6,8,7,0,9,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step133681 : Forces 13 101 11 [1,4,0,3,10,6,8,7,0,9,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a8c96940a49c4a4c2c518828c2),(666,p 0x3262d454a4a04a4e24418820c2),(2667,p 0x5ad6)] ?_
  decide +kernel

theorem step133682 : Forces 13 101 11 [1,4,0,3,0,6,8,7,10,9,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d231682239482c518828c2),(666,p 0x3262d431691e314824418820c2)] ?_
  decide +kernel

theorem step133683 : Forces 13 101 11 [1,4,0,3,0,6,8,7,0,9,10,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step74063 : Forces 13 101 10 [1,4,0,3,0,6,8,7,0,9,0,2] [] Required := by
  refine splitGap ?_ step133679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133680⟩, True.intro⟩, step133681⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133682⟩, True.intro⟩, step133683⟩, True.intro⟩
  decide +kernel

theorem step133684 : Forces 13 101 11 [1,4,0,3,0,6,8,7,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step133685 : Forces 13 101 11 [1,4,10,3,0,6,8,7,0,0,9,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step133686 : Forces 13 101 11 [1,4,0,3,10,6,8,7,0,0,9,2] [] Required := by
  refine priced 9997 [(833,p 0x65931281493894984a4a34618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step301789 : Forces 13 101 13 [1,4,0,3,0,6,8,7,10,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step301790 : Forces 13 101 13 [1,4,12,3,0,6,8,7,10,0,9,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step301791 : Forces 13 101 13 [1,4,0,3,12,6,8,7,10,0,9,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step301792 : Forces 13 101 13 [1,4,0,3,0,6,8,7,10,12,9,2] [] Required := by
  refine collision 5 8 9 11 21 ?_
  decide +kernel

theorem step209596 : Forces 13 101 12 [1,4,0,3,0,6,8,7,10,0,9,2] [] Required := by
  refine splitGap ?_ step301789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301790⟩, True.intro⟩, step301791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133687 : Forces 13 101 11 [1,4,0,3,0,6,8,7,10,0,9,2] [] Required := by
  refine advance 10 12 ?_ step209596
  decide +kernel

theorem step133688 : Forces 13 101 11 [1,4,0,3,0,6,8,7,0,10,9,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step74064 : Forces 13 101 10 [1,4,0,3,0,6,8,7,0,0,9,2] [] Required := by
  refine splitGap ?_ step133684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133685⟩, True.intro⟩, step133686⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133687⟩, step133688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34707 : Forces 13 101 9 [1,4,0,3,0,6,8,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step74059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74060⟩, True.intro⟩, step74061⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74062⟩, step74063⟩, step74064⟩, True.intro⟩
  decide +kernel

theorem step74065 : Forces 13 101 10 [1,4,0,3,0,6,0,7,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step74066 : Forces 13 101 10 [1,4,9,3,0,6,0,7,8,0,0,2] [] Required := by
  refine priced 10004 [(455,p 0x32c98a48c520a94730f1ca40c51862883142),(454,p 0x32c94a4911ce61a2948),(909,p 0xc98a5111ce61a2948),(455,p 0x325294447398294a)] ?_
  decide +kernel

theorem step74067 : Forces 13 101 10 [1,4,0,3,9,6,0,7,8,0,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step74068 : Forces 13 101 10 [1,4,0,3,0,6,9,7,8,0,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step74069 : Forces 13 101 10 [1,4,0,3,0,6,0,7,8,9,0,2] [] Required := by
  refine priced 10001 [(667,p 0x3262d4316918b41524e622394834518828c2),(133,p 0x3262d4316918b41524e62239482c418820c2),(400,p 0x3262d4316916b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step133689 : Forces 13 101 11 [1,4,0,3,0,6,0,7,8,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step133690 : Forces 13 101 11 [1,4,10,3,0,6,0,7,8,0,9,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step133691 : Forces 13 101 11 [1,4,0,3,10,6,0,7,8,0,9,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520a92730839441c834618830c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step301793 : Forces 13 101 13 [1,4,0,3,0,6,10,7,8,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step301794 : Forces 13 101 13 [1,4,12,3,0,6,10,7,8,0,9,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step301795 : Forces 13 101 13 [1,4,0,3,12,6,10,7,8,0,9,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step301796 : Forces 13 101 13 [1,4,0,3,0,6,10,7,8,12,9,2] [] Required := by
  refine collision 5 8 9 12 23 ?_
  decide +kernel

theorem step209597 : Forces 13 101 12 [1,4,0,3,0,6,10,7,8,0,9,2] [] Required := by
  refine splitGap ?_ step301793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301794⟩, True.intro⟩, step301795⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301796⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133692 : Forces 13 101 11 [1,4,0,3,0,6,10,7,8,0,9,2] [] Required := by
  refine advance 10 12 ?_ step209597
  decide +kernel

theorem step301797 : Forces 13 101 13 [1,4,0,3,0,6,0,7,8,10,9,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step301798 : Forces 13 101 13 [1,4,12,3,0,6,0,7,8,10,9,2] [] Required := by
  refine collision 1 4 9 11 19 ?_
  decide +kernel

theorem step301799 : Forces 13 101 13 [1,4,0,3,12,6,0,7,8,10,9,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step301800 : Forces 13 101 13 [1,4,0,3,0,6,12,7,8,10,9,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step209598 : Forces 13 101 12 [1,4,0,3,0,6,0,7,8,10,9,2] [] Required := by
  refine splitGap ?_ step301797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301798⟩, True.intro⟩, step301799⟩, True.intro⟩, step301800⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133693 : Forces 13 101 11 [1,4,0,3,0,6,0,7,8,10,9,2] [] Required := by
  refine advance 10 12 ?_ step209598
  decide +kernel

theorem step74070 : Forces 13 101 10 [1,4,0,3,0,6,0,7,8,0,9,2] [] Required := by
  refine splitGap ?_ step133689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133690⟩, True.intro⟩, step133691⟩, True.intro⟩, step133692⟩, True.intro⟩, True.intro⟩, step133693⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34708 : Forces 13 101 9 [1,4,0,3,0,6,0,7,8,0,0,2] [] Required := by
  refine splitGap ?_ step74065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74066⟩, True.intro⟩, step74067⟩, True.intro⟩, step74068⟩, True.intro⟩, True.intro⟩, step74069⟩, step74070⟩, True.intro⟩
  decide +kernel

theorem step74071 : Forces 13 101 10 [1,4,0,3,0,6,0,7,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step74072 : Forces 13 101 10 [1,4,9,3,0,6,0,7,0,8,0,2] [] Required := by
  refine priced 10001 [(278,p 0x3262d464c4a0a9473111ca40c51862883142),(555,p 0x64c5a8a94941320e61a3148),(1389,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step74073 : Forces 13 101 10 [1,4,0,3,9,6,0,7,0,8,0,2] [] Required := by
  refine priced 9997 [(833,p 0x3262d464c4a0a92730839441c834618830c2),(834,p 0x18b5894a439ce)] ?_
  decide +kernel

theorem step133694 : Forces 13 101 11 [1,4,0,3,0,6,9,7,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step133695 : Forces 13 101 11 [1,4,10,3,0,6,9,7,0,8,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step133696 : Forces 13 101 11 [1,4,0,3,10,6,9,7,0,8,0,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step133697 : Forces 13 101 11 [1,4,0,3,0,6,9,7,10,8,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d231682239482c518828c2),(666,p 0x3262d431691e314824418820c2)] ?_
  decide +kernel

theorem step209599 : Forces 13 101 12 [1,4,0,3,0,6,9,7,0,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step209600 : Forces 13 101 12 [1,4,11,3,0,6,9,7,0,8,10,2] [] Required := by
  refine collision 1 4 9 11 18 ?_
  decide +kernel

theorem step209601 : Forces 13 101 12 [1,4,0,3,11,6,9,7,0,8,10,2] [] Required := by
  refine collision 3 6 9 12 20 ?_
  decide +kernel

theorem step209602 : Forces 13 101 12 [1,4,0,3,0,6,9,7,11,8,10,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step133698 : Forces 13 101 11 [1,4,0,3,0,6,9,7,0,8,10,2] [] Required := by
  refine splitGap ?_ step209599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209600⟩, True.intro⟩, step209601⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209602⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74074 : Forces 13 101 10 [1,4,0,3,0,6,9,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step133694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133695⟩, True.intro⟩, step133696⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133697⟩, True.intro⟩, step133698⟩, True.intro⟩
  decide +kernel

theorem step133699 : Forces 13 101 11 [1,4,0,3,0,6,0,7,9,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step133700 : Forces 13 101 11 [1,4,10,3,0,6,0,7,9,8,0,2] [] Required := by
  refine collision 1 4 8 10 17 ?_
  decide +kernel

theorem step133701 : Forces 13 101 11 [1,4,0,3,10,6,0,7,9,8,0,2] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step133702 : Forces 13 101 11 [1,4,0,3,0,6,10,7,9,8,0,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step209603 : Forces 13 101 12 [1,4,0,3,0,6,0,7,9,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step209604 : Forces 13 101 12 [1,4,11,3,0,6,0,7,9,8,10,2] [] Required := by
  refine collision 1 4 9 11 18 ?_
  decide +kernel

theorem step209605 : Forces 13 101 12 [1,4,0,3,11,6,0,7,9,8,10,2] [] Required := by
  refine collision 3 6 9 12 20 ?_
  decide +kernel

theorem step209606 : Forces 13 101 12 [1,4,0,3,0,6,11,7,9,8,10,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step133703 : Forces 13 101 11 [1,4,0,3,0,6,0,7,9,8,10,2] [] Required := by
  refine splitGap ?_ step209603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209604⟩, True.intro⟩, step209605⟩, True.intro⟩, step209606⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74075 : Forces 13 101 10 [1,4,0,3,0,6,0,7,9,8,0,2] [] Required := by
  refine splitGap ?_ step133699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133700⟩, True.intro⟩, step133701⟩, True.intro⟩, step133702⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133703⟩, True.intro⟩
  decide +kernel

theorem step133704 : Forces 13 101 11 [1,4,0,3,0,6,0,7,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step133705 : Forces 13 101 11 [1,4,10,3,0,6,0,7,0,8,9,2] [] Required := by
  refine collision 1 4 9 11 17 ?_
  decide +kernel

theorem step133706 : Forces 13 101 11 [1,4,0,3,10,6,0,7,0,8,9,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step133707 : Forces 13 101 11 [1,4,0,3,0,6,10,7,0,8,9,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step133708 : Forces 13 101 11 [1,4,0,3,0,6,0,7,10,8,9,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step74076 : Forces 13 101 10 [1,4,0,3,0,6,0,7,0,8,9,2] [] Required := by
  refine splitGap ?_ step133704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133705⟩, True.intro⟩, step133706⟩, True.intro⟩, step133707⟩, True.intro⟩, step133708⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34709 : Forces 13 101 9 [1,4,0,3,0,6,0,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step74071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74072⟩, True.intro⟩, step74073⟩, True.intro⟩, step74074⟩, True.intro⟩, step74075⟩, True.intro⟩, step74076⟩, True.intro⟩
  decide +kernel

theorem step74077 : Forces 13 101 10 [1,4,0,3,0,6,0,7,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step74078 : Forces 13 101 10 [1,4,9,3,0,6,0,7,0,0,8,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step74079 : Forces 13 101 10 [1,4,0,3,9,6,0,7,0,0,8,2] [] Required := by
  refine priced 10006 [(313,p 0x1964c4a0a92730839441c834618830c2),(312,p 0x1964c4a0a92730839441c834518828c2),(313,p 0x1964b4a0992730839441c834518828c2),(312,p 0x2a4a52)] ?_
  decide +kernel

theorem step209607 : Forces 13 101 12 [1,4,0,3,0,6,9,7,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step209608 : Forces 13 101 12 [1,4,11,3,0,6,9,7,0,0,8,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step209609 : Forces 13 101 12 [1,4,0,3,11,6,9,7,0,0,8,2] [] Required := by
  refine priced 9997 [(294,p 0x65931281493894984a4a34618830c2),(294,p 0x32c98940a49c4a4c34618830c2),(294,p 0x32c98940a49c4a4c34518828c2),(1177,p 0x5294)] ?_
  decide +kernel

theorem step301801 : Forces 13 101 13 [1,4,0,3,0,6,9,7,11,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step301802 : Forces 13 101 13 [1,4,12,3,0,6,9,7,11,0,8,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step301803 : Forces 13 101 13 [1,4,0,3,12,6,9,7,11,0,8,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step301804 : Forces 13 101 13 [1,4,0,3,0,6,9,7,11,12,8,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step209610 : Forces 13 101 12 [1,4,0,3,0,6,9,7,11,0,8,2] [] Required := by
  refine splitGap ?_ step301801 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301802⟩, True.intro⟩, step301803⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301805 : Forces 13 101 13 [1,4,0,3,0,6,9,7,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step301806 : Forces 13 101 13 [1,4,12,3,0,6,9,7,0,11,8,2] [] Required := by
  refine collision 1 4 9 11 19 ?_
  decide +kernel

theorem step301807 : Forces 13 101 13 [1,4,0,3,12,6,9,7,0,11,8,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step301808 : Forces 13 101 13 [1,4,0,3,0,6,9,7,12,11,8,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step209611 : Forces 13 101 12 [1,4,0,3,0,6,9,7,0,11,8,2] [] Required := by
  refine splitGap ?_ step301805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301806⟩, True.intro⟩, step301807⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301808⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133709 : Forces 13 101 11 [1,4,0,3,0,6,9,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step209607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209608⟩, True.intro⟩, step209609⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209610⟩, step209611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74080 : Forces 13 101 10 [1,4,0,3,0,6,9,7,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step133709
  decide +kernel

theorem step209612 : Forces 13 101 12 [1,4,0,3,0,6,0,7,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step209613 : Forces 13 101 12 [1,4,11,3,0,6,0,7,9,0,8,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step209614 : Forces 13 101 12 [1,4,0,3,11,6,0,7,9,0,8,2] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520a94730939441c834618830c2),(277,p 0xc98a48c520992730839441c834618830c2)] ?_
  decide +kernel

theorem step301809 : Forces 13 101 13 [1,4,0,3,0,6,11,7,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step301810 : Forces 13 101 13 [1,4,12,3,0,6,11,7,9,0,8,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step301811 : Forces 13 101 13 [1,4,0,3,12,6,11,7,9,0,8,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step376434 : Forces 13 101 14 [1,4,0,3,0,6,11,7,9,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step376435 : Forces 13 101 14 [1,4,13,3,0,6,11,7,9,12,8,2] [] Required := by
  refine collision 1 4 9 11 20 ?_
  decide +kernel

theorem step376436 : Forces 13 101 14 [1,4,0,3,13,6,11,7,9,12,8,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step301812 : Forces 13 101 13 [1,4,0,3,0,6,11,7,9,12,8,2] [] Required := by
  refine splitGap ?_ step376434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376435⟩, True.intro⟩, step376436⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209615 : Forces 13 101 12 [1,4,0,3,0,6,11,7,9,0,8,2] [] Required := by
  refine splitGap ?_ step301809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301810⟩, True.intro⟩, step301811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step301812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301813 : Forces 13 101 13 [1,4,0,3,0,6,0,7,9,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step301814 : Forces 13 101 13 [1,4,12,3,0,6,0,7,9,11,8,2] [] Required := by
  refine collision 1 4 9 11 19 ?_
  decide +kernel

theorem step301815 : Forces 13 101 13 [1,4,0,3,12,6,0,7,9,11,8,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step301816 : Forces 13 101 13 [1,4,0,3,0,6,12,7,9,11,8,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step209616 : Forces 13 101 12 [1,4,0,3,0,6,0,7,9,11,8,2] [] Required := by
  refine splitGap ?_ step301813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301814⟩, True.intro⟩, step301815⟩, True.intro⟩, step301816⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133710 : Forces 13 101 11 [1,4,0,3,0,6,0,7,9,0,8,2] [] Required := by
  refine splitGap ?_ step209612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209613⟩, True.intro⟩, step209614⟩, True.intro⟩, step209615⟩, True.intro⟩, True.intro⟩, step209616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74081 : Forces 13 101 10 [1,4,0,3,0,6,0,7,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step133710
  decide +kernel

theorem step209617 : Forces 13 101 12 [1,4,0,3,0,6,0,7,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step209618 : Forces 13 101 12 [1,4,11,3,0,6,0,7,0,9,8,2] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step209619 : Forces 13 101 12 [1,4,0,3,11,6,0,7,0,9,8,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step209620 : Forces 13 101 12 [1,4,0,3,0,6,11,7,0,9,8,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step301817 : Forces 13 101 13 [1,4,0,3,0,6,0,7,11,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step301818 : Forces 13 101 13 [1,4,12,3,0,6,0,7,11,9,8,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step301819 : Forces 13 101 13 [1,4,0,3,12,6,0,7,11,9,8,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step301820 : Forces 13 101 13 [1,4,0,3,0,6,12,7,11,9,8,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step209621 : Forces 13 101 12 [1,4,0,3,0,6,0,7,11,9,8,2] [] Required := by
  refine splitGap ?_ step301817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step301818⟩, True.intro⟩, step301819⟩, True.intro⟩, step301820⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133711 : Forces 13 101 11 [1,4,0,3,0,6,0,7,0,9,8,2] [] Required := by
  refine splitGap ?_ step209617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209618⟩, True.intro⟩, step209619⟩, True.intro⟩, step209620⟩, True.intro⟩, step209621⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74082 : Forces 13 101 10 [1,4,0,3,0,6,0,7,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step133711
  decide +kernel

theorem step34710 : Forces 13 101 9 [1,4,0,3,0,6,0,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step74077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74078⟩, True.intro⟩, step74079⟩, True.intro⟩, step74080⟩, True.intro⟩, step74081⟩, step74082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15472 : Forces 13 101 8 [1,4,0,3,0,6,0,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step34704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34705⟩, True.intro⟩, step34706⟩, True.intro⟩, step34707⟩, True.intro⟩, step34708⟩, step34709⟩, step34710⟩, True.intro⟩
  decide +kernel

end Pure13L101
