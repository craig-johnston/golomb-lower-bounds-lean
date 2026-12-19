import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4708 : Forces 13 101 7 [1,0,0,2,0,0,4,0,0,0,5,3] [6] Required := by
  refine priced 18 [(1,p 0xcb2c9283934472905962882),(1,p 0xcb299283913c62904922082),(1,p 0xca6990838f34529038e1882)] ?_
  decide +kernel

theorem step56210 : Forces 13 101 10 [1,6,0,2,0,0,4,0,0,0,5,3] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step56211 : Forces 13 101 10 [1,6,9,2,0,0,4,0,0,0,5,3] [] Required := by
  refine priced 10 [(1,p 0xcb299283913c52902946),(1,p 0xcaa99283913c52902946)] ?_
  decide +kernel

theorem step108100 : Forces 13 101 11 [1,6,0,2,9,0,4,0,0,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step108101 : Forces 13 101 11 [1,6,10,2,9,0,4,0,0,0,5,3] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step108102 : Forces 13 101 11 [1,6,0,2,9,10,4,0,0,0,5,3] [] Required := by
  refine priced 10002 [(417,p 0x196572507128308414420834518828c2),(833,p 0x6594c941c420c2c418820c2),(1250,p 0xaa64210),(417,p 0xa5284210)] ?_
  decide +kernel

theorem step108103 : Forces 13 101 11 [1,6,0,2,9,0,4,10,0,0,5,3] [] Required := by
  refine priced 10004 [(426,p 0x1964c4a0624e4c8314418834518828c2),(425,p 0x1964a4a04a4e44831441882c518828c2),(213,p 0x1964a4a04a4e44731439882c518828c2),(425,p 0x5294)] ?_
  decide +kernel

theorem step108104 : Forces 13 101 11 [1,6,0,2,9,0,4,0,10,0,5,3] [] Required := by
  refine priced 9997 [(506,p 0x193149325a0e4c8314418834518828c2),(253,p 0x1931492a4a0e44731439882c518828c2),(380,p 0x193149264a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step262676 : Forces 13 101 13 [1,6,0,2,9,0,4,0,0,10,5,3] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step262677 : Forces 13 101 13 [1,6,12,2,9,0,4,0,0,10,5,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step262678 : Forces 13 101 13 [1,6,0,2,9,12,4,0,0,10,5,3] [] Required := by
  refine priced 10003 [(1429,p 0x194c941c420c2c418820c2),(1428,p 0x264210)] ?_
  decide +kernel

theorem step353208 : Forces 13 101 14 [1,6,0,2,9,0,4,12,0,10,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step353209 : Forces 13 101 14 [1,6,13,2,9,0,4,12,0,10,5,3] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step405962 : Forces 13 101 15 [1,6,0,2,9,13,4,12,0,10,5,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405963 : Forces 13 101 15 [1,6,14,2,9,13,4,12,0,10,5,3] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step405964 : Forces 13 101 15 [1,6,0,2,9,13,4,12,14,10,5,3] [] Required := by
  refine collision 5 8 8 11 29 ?_
  decide +kernel

theorem step353210 : Forces 13 101 14 [1,6,0,2,9,13,4,12,0,10,5,3] [] Required := by
  refine splitGap ?_ step405962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405963⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405964⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353211 : Forces 13 101 14 [1,6,0,2,9,0,4,12,13,10,5,3] [] Required := by
  refine priced 4999 [(345,p 0x4c8314418834518828c2),(172,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step262679 : Forces 13 101 13 [1,6,0,2,9,0,4,12,0,10,5,3] [] Required := by
  refine splitGap ?_ step353208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353209⟩, True.intro⟩, True.intro⟩, step353210⟩, True.intro⟩, True.intro⟩, step353211⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353212 : Forces 13 101 14 [1,6,0,2,9,0,4,0,12,10,5,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step353213 : Forces 13 101 14 [1,6,13,2,9,0,4,0,12,10,5,3] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step353214 : Forces 13 101 14 [1,6,0,2,9,13,4,0,12,10,5,3] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step405965 : Forces 13 101 15 [1,6,0,2,9,0,4,13,12,10,5,3] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step405966 : Forces 13 101 15 [1,6,14,2,9,0,4,13,12,10,5,3] [] Required := by
  refine collision 1 4 8 10 22 ?_
  decide +kernel

theorem step405967 : Forces 13 101 15 [1,6,0,2,9,14,4,13,12,10,5,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step353215 : Forces 13 101 14 [1,6,0,2,9,0,4,13,12,10,5,3] [] Required := by
  refine splitGap ?_ step405965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405966⟩, True.intro⟩, True.intro⟩, step405967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262680 : Forces 13 101 13 [1,6,0,2,9,0,4,0,12,10,5,3] [] Required := by
  refine splitGap ?_ step353212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353213⟩, True.intro⟩, True.intro⟩, step353214⟩, True.intro⟩, step353215⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174544 : Forces 13 101 12 [1,6,0,2,9,0,4,0,0,10,5,3] [] Required := by
  refine splitGap ?_ step262676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262677⟩, True.intro⟩, True.intro⟩, step262678⟩, True.intro⟩, step262679⟩, step262680⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108105 : Forces 13 101 11 [1,6,0,2,9,0,4,0,0,10,5,3] [] Required := by
  refine advance 3 5 ?_ step174544
  decide +kernel

theorem step56212 : Forces 13 101 10 [1,6,0,2,9,0,4,0,0,0,5,3] [] Required := by
  refine splitGap ?_ step108100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108101⟩, True.intro⟩, True.intro⟩, step108102⟩, True.intro⟩, step108103⟩, step108104⟩, step108105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108106 : Forces 13 101 11 [1,6,0,2,0,9,4,0,0,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step108107 : Forces 13 101 11 [1,6,10,2,0,9,4,0,0,0,5,3] [] Required := by
  refine priced 10 [(1,p 0x6594c941c420c3c52902946),(1,p 0x6554c941c420c3c52902946)] ?_
  decide +kernel

theorem step108108 : Forces 13 101 11 [1,6,0,2,10,9,4,0,0,0,5,3] [] Required := by
  refine priced 10002 [(417,p 0x196572507128308414420834518828c2),(833,p 0x6594c941c420c2c418820c2),(1250,p 0xaa64210),(417,p 0xa5284210)] ?_
  decide +kernel

theorem step174545 : Forces 13 101 12 [1,6,0,2,0,9,4,10,0,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step174546 : Forces 13 101 12 [1,6,11,2,0,9,4,10,0,0,5,3] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step174547 : Forces 13 101 12 [1,6,0,2,11,9,4,10,0,0,5,3] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step262681 : Forces 13 101 13 [1,6,0,2,0,9,4,10,11,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262682 : Forces 13 101 13 [1,6,12,2,0,9,4,10,11,0,5,3] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step262683 : Forces 13 101 13 [1,6,0,2,12,9,4,10,11,0,5,3] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step262684 : Forces 13 101 13 [1,6,0,2,0,9,4,10,11,12,5,3] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step174548 : Forces 13 101 12 [1,6,0,2,0,9,4,10,11,0,5,3] [] Required := by
  refine splitGap ?_ step262681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262682⟩, True.intro⟩, step262683⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262685 : Forces 13 101 13 [1,6,0,2,0,9,4,10,0,11,5,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262686 : Forces 13 101 13 [1,6,12,2,0,9,4,10,0,11,5,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step262687 : Forces 13 101 13 [1,6,0,2,12,9,4,10,0,11,5,3] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step262688 : Forces 13 101 13 [1,6,0,2,0,9,4,10,12,11,5,3] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step174549 : Forces 13 101 12 [1,6,0,2,0,9,4,10,0,11,5,3] [] Required := by
  refine splitGap ?_ step262685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262686⟩, True.intro⟩, step262687⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262688⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108109 : Forces 13 101 11 [1,6,0,2,0,9,4,10,0,0,5,3] [] Required := by
  refine splitGap ?_ step174545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174546⟩, True.intro⟩, step174547⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174548⟩, step174549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108110 : Forces 13 101 11 [1,6,0,2,0,9,4,0,10,0,5,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step174550 : Forces 13 101 12 [1,6,0,2,0,9,4,0,0,10,5,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step174551 : Forces 13 101 12 [1,6,11,2,0,9,4,0,0,10,5,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step174552 : Forces 13 101 12 [1,6,0,2,11,9,4,0,0,10,5,3] [] Required := by
  refine collision 3 5 5 7 13 ?_
  decide +kernel

theorem step174553 : Forces 13 101 12 [1,6,0,2,0,9,4,11,0,10,5,3] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step174554 : Forces 13 101 12 [1,6,0,2,0,9,4,0,11,10,5,3] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step108111 : Forces 13 101 11 [1,6,0,2,0,9,4,0,0,10,5,3] [] Required := by
  refine splitGap ?_ step174550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174551⟩, True.intro⟩, step174552⟩, True.intro⟩, True.intro⟩, step174553⟩, step174554⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56213 : Forces 13 101 10 [1,6,0,2,0,9,4,0,0,0,5,3] [] Required := by
  refine splitGap ?_ step108106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108107⟩, True.intro⟩, step108108⟩, True.intro⟩, True.intro⟩, step108109⟩, step108110⟩, step108111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108112 : Forces 13 101 11 [1,6,0,2,0,0,4,9,0,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step108113 : Forces 13 101 11 [1,6,10,2,0,0,4,9,0,0,5,3] [] Required := by
  refine priced 10 [(1,p 0x65925281293913c52902946),(1,p 0x65525281293913c52902946)] ?_
  decide +kernel

theorem step108114 : Forces 13 101 11 [1,6,0,2,10,0,4,9,0,0,5,3] [] Required := by
  refine priced 9 [(1,p 0x1964b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step174555 : Forces 13 101 12 [1,6,0,2,0,10,4,9,0,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step174556 : Forces 13 101 12 [1,6,11,2,0,10,4,9,0,0,5,3] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step174557 : Forces 13 101 12 [1,6,0,2,11,10,4,9,0,0,5,3] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step262689 : Forces 13 101 13 [1,6,0,2,0,10,4,9,11,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262690 : Forces 13 101 13 [1,6,12,2,0,10,4,9,11,0,5,3] [] Required := by
  refine collision 1 4 7 9 20 ?_
  decide +kernel

theorem step262691 : Forces 13 101 13 [1,6,0,2,12,10,4,9,11,0,5,3] [] Required := by
  refine collision 3 6 6 9 24 ?_
  decide +kernel

theorem step262692 : Forces 13 101 13 [1,6,0,2,0,10,4,9,11,12,5,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step174558 : Forces 13 101 12 [1,6,0,2,0,10,4,9,11,0,5,3] [] Required := by
  refine splitGap ?_ step262689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262690⟩, True.intro⟩, step262691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step262693 : Forces 13 101 13 [1,6,0,2,0,10,4,9,0,11,5,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step262694 : Forces 13 101 13 [1,6,12,2,0,10,4,9,0,11,5,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step262695 : Forces 13 101 13 [1,6,0,2,12,10,4,9,0,11,5,3] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step262696 : Forces 13 101 13 [1,6,0,2,0,10,4,9,12,11,5,3] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step174559 : Forces 13 101 12 [1,6,0,2,0,10,4,9,0,11,5,3] [] Required := by
  refine splitGap ?_ step262693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262694⟩, True.intro⟩, step262695⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262696⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108115 : Forces 13 101 11 [1,6,0,2,0,10,4,9,0,0,5,3] [] Required := by
  refine splitGap ?_ step174555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174556⟩, True.intro⟩, step174557⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174558⟩, step174559⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174560 : Forces 13 101 12 [1,6,0,2,0,0,4,9,10,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step174561 : Forces 13 101 12 [1,6,11,2,0,0,4,9,10,0,5,3] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step174562 : Forces 13 101 12 [1,6,0,2,11,0,4,9,10,0,5,3] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step262697 : Forces 13 101 13 [1,6,0,2,0,11,4,9,10,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262698 : Forces 13 101 13 [1,6,12,2,0,11,4,9,10,0,5,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step262699 : Forces 13 101 13 [1,6,0,2,12,11,4,9,10,0,5,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step262700 : Forces 13 101 13 [1,6,0,2,0,11,4,9,10,12,5,3] [] Required := by
  refine priced 7 [(1,p 0x1e39482c418820c2)] ?_
  decide +kernel

theorem step174563 : Forces 13 101 12 [1,6,0,2,0,11,4,9,10,0,5,3] [] Required := by
  refine splitGap ?_ step262697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262698⟩, True.intro⟩, step262699⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174564 : Forces 13 101 12 [1,6,0,2,0,0,4,9,10,11,5,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step108116 : Forces 13 101 11 [1,6,0,2,0,0,4,9,10,0,5,3] [] Required := by
  refine splitGap ?_ step174560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174561⟩, True.intro⟩, step174562⟩, step174563⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174565 : Forces 13 101 12 [1,6,0,2,0,0,4,9,0,10,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step174566 : Forces 13 101 12 [1,6,11,2,0,0,4,9,0,10,5,3] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step174567 : Forces 13 101 12 [1,6,0,2,11,0,4,9,0,10,5,3] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step174568 : Forces 13 101 12 [1,6,0,2,0,11,4,9,0,10,5,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step174569 : Forces 13 101 12 [1,6,0,2,0,0,4,9,11,10,5,3] [] Required := by
  refine priced 16 [(1,p 0x99e39482c518828c2),(1,p 0x99e39482c418820c2)] ?_
  decide +kernel

theorem step108117 : Forces 13 101 11 [1,6,0,2,0,0,4,9,0,10,5,3] [] Required := by
  refine splitGap ?_ step174565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174566⟩, True.intro⟩, step174567⟩, step174568⟩, True.intro⟩, True.intro⟩, step174569⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56214 : Forces 13 101 10 [1,6,0,2,0,0,4,9,0,0,5,3] [] Required := by
  refine splitGap ?_ step108112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108113⟩, True.intro⟩, step108114⟩, step108115⟩, True.intro⟩, True.intro⟩, step108116⟩, step108117⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108118 : Forces 13 101 11 [1,6,0,2,0,0,4,0,9,0,5,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step108119 : Forces 13 101 11 [1,6,10,2,0,0,4,0,9,0,5,3] [] Required := by
  refine priced 3 [(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step108120 : Forces 13 101 11 [1,6,0,2,10,0,4,0,9,0,5,3] [] Required := by
  refine priced 50 [(2,p 0x193149325a0e4c8314418834518828c2),(1,p 0x1931492a4a0e44731439882c518828c2),(3,p 0x1931492a4a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step108121 : Forces 13 101 11 [1,6,0,2,0,10,4,0,9,0,5,3] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step174570 : Forces 13 101 12 [1,6,0,2,0,0,4,10,9,0,5,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step174571 : Forces 13 101 12 [1,6,11,2,0,0,4,10,9,0,5,3] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step174572 : Forces 13 101 12 [1,6,0,2,11,0,4,10,9,0,5,3] [] Required := by
  refine priced 28 [(1,p 0xc98a48c520528e4c8314418834518828c2),(1,p 0xc98a48c520528e4c831439882c518828c2),(1,p 0x64c5245a904c731439882c518828c2)] ?_
  decide +kernel

theorem step262701 : Forces 13 101 13 [1,6,0,2,0,11,4,10,9,0,5,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step262702 : Forces 13 101 13 [1,6,12,2,0,11,4,10,9,0,5,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step262703 : Forces 13 101 13 [1,6,0,2,12,11,4,10,9,0,5,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step262704 : Forces 13 101 13 [1,6,0,2,0,11,4,10,9,12,5,3] [] Required := by
  refine priced 7 [(1,p 0x1e39482c418820c2)] ?_
  decide +kernel

theorem step174573 : Forces 13 101 12 [1,6,0,2,0,11,4,10,9,0,5,3] [] Required := by
  refine splitGap ?_ step262701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step262702⟩, True.intro⟩, step262703⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step262704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174574 : Forces 13 101 12 [1,6,0,2,0,0,4,10,9,11,5,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step108122 : Forces 13 101 11 [1,6,0,2,0,0,4,10,9,0,5,3] [] Required := by
  refine splitGap ?_ step174570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174571⟩, True.intro⟩, step174572⟩, step174573⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108123 : Forces 13 101 11 [1,6,0,2,0,0,4,0,9,10,5,3] [] Required := by
  refine priced 10003 [(196,p 0x64c41c99e39482c518828c2),(196,p 0x5ca41c99e39482c418820c2),(981,p 0x54941c89e39482c418820c2)] ?_
  decide +kernel

theorem step56215 : Forces 13 101 10 [1,6,0,2,0,0,4,0,9,0,5,3] [] Required := by
  refine splitGap ?_ step108118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108119⟩, True.intro⟩, step108120⟩, step108121⟩, True.intro⟩, step108122⟩, True.intro⟩, step108123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108124 : Forces 13 101 11 [1,6,0,2,0,0,4,0,0,9,5,3] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step108125 : Forces 13 101 11 [1,6,10,2,0,0,4,0,0,9,5,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step174575 : Forces 13 101 12 [1,6,0,2,10,0,4,0,0,9,5,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step174576 : Forces 13 101 12 [1,6,11,2,10,0,4,0,0,9,5,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step174577 : Forces 13 101 12 [1,6,0,2,10,11,4,0,0,9,5,3] [] Required := by
  refine priced 10003 [(1429,p 0x194c941c420c2c418820c2),(1428,p 0x9a2420e)] ?_
  decide +kernel

theorem step353216 : Forces 13 101 14 [1,6,0,2,10,0,4,11,0,9,5,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step353217 : Forces 13 101 14 [1,6,13,2,10,0,4,11,0,9,5,3] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step353218 : Forces 13 101 14 [1,6,0,2,10,13,4,11,0,9,5,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step353219 : Forces 13 101 14 [1,6,0,2,10,0,4,11,13,9,5,3] [] Required := by
  refine priced 4999 [(345,p 0x4c8314418834518828c2),(172,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step262705 : Forces 13 101 13 [1,6,0,2,10,0,4,11,0,9,5,3] [] Required := by
  refine splitGap ?_ step353216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353217⟩, True.intro⟩, True.intro⟩, step353218⟩, True.intro⟩, True.intro⟩, step353219⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174578 : Forces 13 101 12 [1,6,0,2,10,0,4,11,0,9,5,3] [] Required := by
  refine advance 3 5 ?_ step262705
  decide +kernel

theorem step174579 : Forces 13 101 12 [1,6,0,2,10,0,4,0,11,9,5,3] [] Required := by
  refine priced 10000 [(256,p 0x325a0e4c8314418834518828c2),(129,p 0x325a0e44731439882c518828c2),(897,p 0x2a4a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step108126 : Forces 13 101 11 [1,6,0,2,10,0,4,0,0,9,5,3] [] Required := by
  refine splitGap ?_ step174575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174576⟩, True.intro⟩, True.intro⟩, step174577⟩, True.intro⟩, step174578⟩, step174579⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108127 : Forces 13 101 11 [1,6,0,2,0,10,4,0,0,9,5,3] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step108128 : Forces 13 101 11 [1,6,0,2,0,0,4,10,0,9,5,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step108129 : Forces 13 101 11 [1,6,0,2,0,0,4,0,10,9,5,3] [] Required := by
  refine priced 10003 [(196,p 0x64c41c99e39482c518828c2),(196,p 0x5ca41c99e39482c418820c2),(981,p 0x54941c89e39482c418820c2)] ?_
  decide +kernel

theorem step56216 : Forces 13 101 10 [1,6,0,2,0,0,4,0,0,9,5,3] [] Required := by
  refine splitGap ?_ step108124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108125⟩, True.intro⟩, step108126⟩, step108127⟩, True.intro⟩, step108128⟩, step108129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25412 : Forces 13 101 9 [1,6,0,2,0,0,4,0,0,0,5,3] [] Required := by
  refine splitGap ?_ step56210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56211⟩, True.intro⟩, step56212⟩, step56213⟩, True.intro⟩, step56214⟩, step56215⟩, step56216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11488 : Forces 13 101 8 [1,6,0,2,0,0,4,0,0,0,5,3] [] Required := by
  refine advance 10 12 ?_ step25412
  decide +kernel

theorem step4709 : Forces 13 101 7 [1,6,0,2,0,0,4,0,0,0,5,3] [] Required := by
  refine advance 0 2 ?_ step11488
  decide +kernel

theorem step4710 : Forces 13 101 7 [1,0,6,2,0,0,4,0,0,0,5,3] [] Required := by
  refine collision 2 4 10 12 8 ?_
  decide +kernel

theorem step4711 : Forces 13 101 7 [1,0,0,2,6,0,4,0,0,0,5,3] [] Required := by
  refine collision 3 5 10 12 8 ?_
  decide +kernel

theorem step4712 : Forces 13 101 7 [1,0,0,2,0,6,4,0,0,0,5,3] [] Required := by
  refine priced 10000 [(79,p 0x65964c41c5a0c44829079a3082),(715,p 0x65954941c4a0c3c72905922082),(476,p 0x6574c941c420c3c72904922082),(159,p 0x6574c841c420c3c72904922082),(79,p 0xca6890838841848a1082),(476,p 0x529421080a1082)] ?_
  decide +kernel

theorem step11489 : Forces 13 101 8 [1,0,0,2,0,0,4,6,0,0,5,3] [7] Required := by
  refine priced 18 [(1,p 0x65931281293934472905962882),(1,p 0x65925281293913c62904922082),(1,p 0x32992940f34529038e1882)] ?_
  decide +kernel

theorem step11490 : Forces 13 101 8 [1,7,0,2,0,0,4,6,0,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step11491 : Forces 13 101 8 [1,0,7,2,0,0,4,6,0,0,5,3] [] Required := by
  refine priced 10000 [(409,p 0x32c98940c49cba2414820a31a3082),(46,p 0x32a92940949c89a294814a3122082),(909,p 0x32a92940949c896294814a3122082),(45,p 0x6494a4896294814a30e1882)] ?_
  decide +kernel

theorem step11492 : Forces 13 101 8 [1,0,0,2,7,0,4,6,0,0,5,3] [] Required := by
  refine priced 10003 [(526,p 0x32c98940a49c99062883106962882),(527,p 0x32c96940949c89062873105962882)] ?_
  decide +kernel

theorem step11493 : Forces 13 101 8 [1,0,0,2,0,7,4,6,0,0,5,3] [] Required := by
  refine priced 9998 [(294,p 0x32c98940c49c624c4c929089e3882),(147,p 0x32c98940a49c4a4c4482906922082),(441,p 0x32b94940949c4a4c3c72904922082),(1471,p 0xa52838a1082)] ?_
  decide +kernel

theorem step11494 : Forces 13 101 8 [1,0,0,2,0,0,4,6,7,0,5,3] [] Required := by
  refine priced 10001 [(471,p 0x326292314816a3934482906962882),(117,p 0x19314916a4113c72905962082),(118,p 0xc98a4913c72905922082),(235,p 0xc98a4913c62904922082),(353,p 0xc96a4913462904922082),(1177,p 0x1084)] ?_
  decide +kernel

theorem step11495 : Forces 13 101 8 [1,0,0,2,0,0,4,6,0,7,5,3] [] Required := by
  refine priced 10004 [(680,p 0x1931281893934482907962882),(291,p 0x1525281293912c52904922082),(291,p 0xf2c529048a1082),(194,p 0x731838a1082)] ?_
  decide +kernel

theorem step4713 : Forces 13 101 7 [1,0,0,2,0,0,4,6,0,0,5,3] [] Required := by
  refine splitGap ?_ step11489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11490⟩, step11491⟩, True.intro⟩, step11492⟩, step11493⟩, True.intro⟩, True.intro⟩, step11494⟩, step11495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4714 : Forces 13 101 7 [1,0,0,2,0,0,4,0,6,0,5,3] [] Required := by
  refine priced 16 [(1,p 0x64c524b9483933c72905962882),(1,p 0x64c524a9283933c72905922082)] ?_
  decide +kernel

theorem step4715 : Forces 13 101 7 [1,0,0,2,0,0,4,0,0,6,5,3] [] Required := by
  refine priced 10000 [(556,p 0x32b9483913c72905922082),(555,p 0x32a9283913c72905922082),(1111,p 0x26890838f2c529048a1082),(556,p 0xa1082)] ?_
  decide +kernel

theorem step1693 : Forces 13 101 6 [1,0,0,2,0,0,4,0,0,0,5,3] [] Required := by
  refine splitGap ?_ step4708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step4709⟩, step4710⟩, True.intro⟩, step4711⟩, step4712⟩, True.intro⟩, step4713⟩, step4714⟩, step4715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1694 : Forces 13 101 6 [1,0,0,2,0,0,0,4,0,0,0,3] [5] Required := by
  refine priced 18 [(1,p 0x32cb262504d34472905962882),(1,p 0x32cb24a504d13c62904922082),(1,p 0x32ca64a5044f34529038e1882)] ?_
  decide +kernel

end Pure13L101
