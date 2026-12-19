import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step42217 : Forces 13 101 9 [1,0,0,4,0,7,0,6,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step149139 : Forces 13 101 11 [1,8,0,4,0,7,0,6,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step227373 : Forces 13 101 12 [1,8,10,4,0,7,0,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step227374 : Forces 13 101 12 [1,8,10,4,11,7,0,6,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step227375 : Forces 13 101 12 [1,8,10,4,0,7,11,6,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step320646 : Forces 13 101 13 [1,8,10,4,0,7,0,6,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step320647 : Forces 13 101 13 [1,8,10,4,12,7,0,6,11,0,3,2] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step320648 : Forces 13 101 13 [1,8,10,4,0,7,12,6,11,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step320649 : Forces 13 101 13 [1,8,10,4,0,7,0,6,11,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step227376 : Forces 13 101 12 [1,8,10,4,0,7,0,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step320646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320647⟩, True.intro⟩, step320648⟩, True.intro⟩, True.intro⟩, step320649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227377 : Forces 13 101 12 [1,8,10,4,0,7,0,6,0,11,3,2] [] Required := by
  refine collision 2 4 9 11 14 ?_
  decide +kernel

theorem step149140 : Forces 13 101 11 [1,8,10,4,0,7,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step227373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227374⟩, True.intro⟩, step227375⟩, True.intro⟩, step227376⟩, step227377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227378 : Forces 13 101 12 [1,8,0,4,10,7,0,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step227379 : Forces 13 101 12 [1,8,11,4,10,7,0,6,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step227380 : Forces 13 101 12 [1,8,0,4,10,7,11,6,0,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step227381 : Forces 13 101 12 [1,8,0,4,10,7,0,6,11,0,3,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step227382 : Forces 13 101 12 [1,8,0,4,10,7,0,6,0,11,3,2] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step149141 : Forces 13 101 11 [1,8,0,4,10,7,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step227378 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227379⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227380⟩, True.intro⟩, step227381⟩, step227382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227383 : Forces 13 101 12 [1,8,0,4,0,7,10,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step227384 : Forces 13 101 12 [1,8,11,4,0,7,10,6,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step320650 : Forces 13 101 13 [1,8,0,4,11,7,10,6,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step320651 : Forces 13 101 13 [1,8,12,4,11,7,10,6,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step320652 : Forces 13 101 13 [1,8,0,4,11,7,10,6,12,0,3,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step320653 : Forces 13 101 13 [1,8,0,4,11,7,10,6,0,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step227385 : Forces 13 101 12 [1,8,0,4,11,7,10,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step320650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320651⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320652⟩, step320653⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227386 : Forces 13 101 12 [1,8,0,4,0,7,10,6,11,0,3,2] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step227387 : Forces 13 101 12 [1,8,0,4,0,7,10,6,0,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step149142 : Forces 13 101 11 [1,8,0,4,0,7,10,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step227383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227384⟩, True.intro⟩, step227385⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227386⟩, step227387⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227388 : Forces 13 101 12 [1,8,0,4,0,7,0,6,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step320654 : Forces 13 101 13 [1,8,11,4,0,7,0,6,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step320655 : Forces 13 101 13 [1,8,11,4,12,7,0,6,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step320656 : Forces 13 101 13 [1,8,11,4,0,7,12,6,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step320657 : Forces 13 101 13 [1,8,11,4,0,7,0,6,10,12,3,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step227389 : Forces 13 101 12 [1,8,11,4,0,7,0,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step320654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320655⟩, True.intro⟩, step320656⟩, True.intro⟩, True.intro⟩, step320657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320658 : Forces 13 101 13 [1,8,0,4,11,7,0,6,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step320659 : Forces 13 101 13 [1,8,12,4,11,7,0,6,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step320660 : Forces 13 101 13 [1,8,0,4,11,7,12,6,10,0,3,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step320661 : Forces 13 101 13 [1,8,0,4,11,7,0,6,10,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step227390 : Forces 13 101 12 [1,8,0,4,11,7,0,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step320658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320659⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320660⟩, True.intro⟩, True.intro⟩, step320661⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320662 : Forces 13 101 13 [1,8,0,4,0,7,11,6,10,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320663 : Forces 13 101 13 [1,8,12,4,0,7,11,6,10,0,3,2] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step320664 : Forces 13 101 13 [1,8,0,4,12,7,11,6,10,0,3,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step320665 : Forces 13 101 13 [1,8,0,4,0,7,11,6,10,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step227391 : Forces 13 101 12 [1,8,0,4,0,7,11,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step320662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320663⟩, True.intro⟩, step320664⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320665⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227392 : Forces 13 101 12 [1,8,0,4,0,7,0,6,10,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step149143 : Forces 13 101 11 [1,8,0,4,0,7,0,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step227388 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227389⟩, True.intro⟩, step227390⟩, True.intro⟩, step227391⟩, True.intro⟩, True.intro⟩, step227392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227393 : Forces 13 101 12 [1,8,0,4,0,7,0,6,0,10,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step227394 : Forces 13 101 12 [1,8,11,4,0,7,0,6,0,10,3,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step227395 : Forces 13 101 12 [1,8,0,4,11,7,0,6,0,10,3,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step320666 : Forces 13 101 13 [1,8,0,4,0,7,11,6,0,10,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step320667 : Forces 13 101 13 [1,8,12,4,0,7,11,6,0,10,3,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step425234 : Forces 13 101 15 [1,8,0,4,12,7,11,6,0,10,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step425235 : Forces 13 101 15 [1,8,14,4,12,7,11,6,0,10,3,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step425236 : Forces 13 101 15 [1,8,0,4,12,7,11,6,14,10,3,2] [] Required := by
  refine collision 5 8 8 10 24 ?_
  decide +kernel

theorem step388777 : Forces 13 101 14 [1,8,0,4,12,7,11,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step425234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425235⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425236⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320668 : Forces 13 101 13 [1,8,0,4,12,7,11,6,0,10,3,2] [] Required := by
  refine advance 9 11 ?_ step388777
  decide +kernel

theorem step320669 : Forces 13 101 13 [1,8,0,4,0,7,11,6,12,10,3,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step227396 : Forces 13 101 12 [1,8,0,4,0,7,11,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step320666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320667⟩, True.intro⟩, step320668⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320669⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227397 : Forces 13 101 12 [1,8,0,4,0,7,0,6,11,10,3,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step149144 : Forces 13 101 11 [1,8,0,4,0,7,0,6,0,10,3,2] [] Required := by
  refine splitGap ?_ step227393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227394⟩, True.intro⟩, step227395⟩, True.intro⟩, step227396⟩, True.intro⟩, step227397⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87312 : Forces 13 101 10 [1,8,0,4,0,7,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step149139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step149140⟩, True.intro⟩, step149141⟩, True.intro⟩, step149142⟩, True.intro⟩, step149143⟩, step149144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42218 : Forces 13 101 9 [1,8,0,4,0,7,0,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step87312
  decide +kernel

theorem step87313 : Forces 13 101 10 [1,0,8,4,0,7,0,6,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step227398 : Forces 13 101 12 [1,9,8,4,0,7,0,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step227399 : Forces 13 101 12 [1,9,8,4,11,7,0,6,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step227400 : Forces 13 101 12 [1,9,8,4,0,7,11,6,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step227401 : Forces 13 101 12 [1,9,8,4,0,7,0,6,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step227402 : Forces 13 101 12 [1,9,8,4,0,7,0,6,0,11,3,2] [] Required := by
  refine priced 10001 [(1429,p 0xc92941120e61a3148),(1428,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step149145 : Forces 13 101 11 [1,9,8,4,0,7,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step227398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227399⟩, True.intro⟩, step227400⟩, True.intro⟩, step227401⟩, step227402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87314 : Forces 13 101 10 [1,9,8,4,0,7,0,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step149145
  decide +kernel

theorem step87315 : Forces 13 101 10 [1,0,8,4,9,7,0,6,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step149146 : Forces 13 101 11 [1,0,8,4,0,7,9,6,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step149147 : Forces 13 101 11 [1,10,8,4,0,7,9,6,0,0,3,2] [] Required := by
  refine collision 1 4 5 8 22 ?_
  decide +kernel

theorem step149148 : Forces 13 101 11 [1,0,8,4,10,7,9,6,0,0,3,2] [] Required := by
  refine collision 2 5 5 8 22 ?_
  decide +kernel

theorem step149149 : Forces 13 101 11 [1,0,8,4,0,7,9,6,10,0,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step149150 : Forces 13 101 11 [1,0,8,4,0,7,9,6,0,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step87316 : Forces 13 101 10 [1,0,8,4,0,7,9,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step149146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149147⟩, True.intro⟩, True.intro⟩, step149148⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149149⟩, step149150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149151 : Forces 13 101 11 [1,0,8,4,0,7,0,6,9,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step388778 : Forces 13 101 14 [1,10,8,4,0,7,0,6,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step388779 : Forces 13 101 14 [1,10,8,4,13,7,0,6,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step388780 : Forces 13 101 14 [1,10,8,4,0,7,13,6,9,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step388781 : Forces 13 101 14 [1,10,8,4,0,7,0,6,9,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step320670 : Forces 13 101 13 [1,10,8,4,0,7,0,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step388778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step388779⟩, True.intro⟩, step388780⟩, True.intro⟩, True.intro⟩, step388781⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227403 : Forces 13 101 12 [1,10,8,4,0,7,0,6,9,0,3,2] [] Required := by
  refine advance 2 4 ?_ step320670
  decide +kernel

theorem step149152 : Forces 13 101 11 [1,10,8,4,0,7,0,6,9,0,3,2] [] Required := by
  refine advance 0 2 ?_ step227403
  decide +kernel

theorem step149153 : Forces 13 101 11 [1,0,8,4,10,7,0,6,9,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step227404 : Forces 13 101 12 [1,0,8,4,0,7,10,6,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step227405 : Forces 13 101 12 [1,11,8,4,0,7,10,6,9,0,3,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step227406 : Forces 13 101 12 [1,0,8,4,11,7,10,6,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step227407 : Forces 13 101 12 [1,0,8,4,0,7,10,6,9,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step149154 : Forces 13 101 11 [1,0,8,4,0,7,10,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step227404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step227405⟩, True.intro⟩, True.intro⟩, step227406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149155 : Forces 13 101 11 [1,0,8,4,0,7,0,6,9,10,3,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step87317 : Forces 13 101 10 [1,0,8,4,0,7,0,6,9,0,3,2] [] Required := by
  refine splitGap ?_ step149151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149152⟩, True.intro⟩, True.intro⟩, step149153⟩, True.intro⟩, step149154⟩, True.intro⟩, True.intro⟩, step149155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87318 : Forces 13 101 10 [1,0,8,4,0,7,0,6,0,9,3,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step42219 : Forces 13 101 9 [1,0,8,4,0,7,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step87313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87314⟩, True.intro⟩, True.intro⟩, step87315⟩, True.intro⟩, step87316⟩, True.intro⟩, step87317⟩, step87318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42220 : Forces 13 101 9 [1,0,0,4,8,7,0,6,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x32c98941324e61072883906962882)] ?_
  decide +kernel

theorem step87319 : Forces 13 101 10 [1,0,0,4,0,7,8,6,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c4472905962882),(1,p 0x196494a04a4e3c62904922082),(1,p 0xca64a5034529038e1882)] ?_
  decide +kernel

theorem step227408 : Forces 13 101 12 [1,9,0,4,0,7,8,6,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step227409 : Forces 13 101 12 [1,9,11,4,0,7,8,6,0,0,3,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step227410 : Forces 13 101 12 [1,9,0,4,11,7,8,6,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step320671 : Forces 13 101 13 [1,9,0,4,0,7,8,6,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320672 : Forces 13 101 13 [1,9,12,4,0,7,8,6,11,0,3,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step320673 : Forces 13 101 13 [1,9,0,4,12,7,8,6,11,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0xc98a48c520528e34518828c2),(333,p 0x64c5245a9034518828c2)] ?_
  decide +kernel

theorem step320674 : Forces 13 101 13 [1,9,0,4,0,7,8,6,11,12,3,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step227411 : Forces 13 101 12 [1,9,0,4,0,7,8,6,11,0,3,2] [] Required := by
  refine splitGap ?_ step320671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320672⟩, True.intro⟩, step320673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227412 : Forces 13 101 12 [1,9,0,4,0,7,8,6,0,11,3,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step149156 : Forces 13 101 11 [1,9,0,4,0,7,8,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step227408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227409⟩, True.intro⟩, step227410⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227411⟩, step227412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87320 : Forces 13 101 10 [1,9,0,4,0,7,8,6,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step149156
  decide +kernel

theorem step149157 : Forces 13 101 11 [1,0,9,4,0,7,8,6,0,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step149158 : Forces 13 101 11 [1,10,9,4,0,7,8,6,0,0,3,2] [] Required := by
  refine priced 3 [(1,p 0xca64a5025271a2948)] ?_
  decide +kernel

theorem step149159 : Forces 13 101 11 [1,0,9,4,10,7,8,6,0,0,3,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step227413 : Forces 13 101 12 [1,0,9,4,0,7,8,6,10,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step227414 : Forces 13 101 12 [1,11,9,4,0,7,8,6,10,0,3,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step227415 : Forces 13 101 12 [1,0,9,4,11,7,8,6,10,0,3,2] [] Required := by
  refine collision 2 5 6 9 24 ?_
  decide +kernel

theorem step227416 : Forces 13 101 12 [1,0,9,4,0,7,8,6,10,11,3,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step149160 : Forces 13 101 11 [1,0,9,4,0,7,8,6,10,0,3,2] [] Required := by
  refine splitGap ?_ step227413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step227414⟩, True.intro⟩, True.intro⟩, step227415⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149161 : Forces 13 101 11 [1,0,9,4,0,7,8,6,0,10,3,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step87321 : Forces 13 101 10 [1,0,9,4,0,7,8,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step149157 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149158⟩, True.intro⟩, True.intro⟩, step149159⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149160⟩, step149161⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87322 : Forces 13 101 10 [1,0,0,4,9,7,8,6,0,0,3,2] [] Required := by
  refine priced 10004 [(667,p 0xcb26250312712930949479a3082),(666,p 0x6494a448a1082)] ?_
  decide +kernel

theorem step87323 : Forces 13 101 10 [1,0,0,4,0,7,8,6,9,0,3,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step87324 : Forces 13 101 10 [1,0,0,4,0,7,8,6,0,9,3,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step42221 : Forces 13 101 9 [1,0,0,4,0,7,8,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step87319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87320⟩, step87321⟩, True.intro⟩, step87322⟩, True.intro⟩, True.intro⟩, True.intro⟩, step87323⟩, step87324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87325 : Forces 13 101 10 [1,0,0,4,0,7,0,6,8,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc4472905962882),(1,p 0x1931492641cc3c62904922082),(1,p 0x314a2239cc34529038e1882)] ?_
  decide +kernel

theorem step227417 : Forces 13 101 12 [1,9,0,4,0,7,0,6,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step320675 : Forces 13 101 13 [1,9,11,4,0,7,0,6,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step320676 : Forces 13 101 13 [1,9,11,4,12,7,0,6,8,0,3,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520a92730939441c8),(2,p 0xc98a48c520a92730839439c8),(2,p 0x64c524629054939841ca)] ?_
  decide +kernel

theorem step320677 : Forces 13 101 13 [1,9,11,4,0,7,12,6,8,0,3,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step320678 : Forces 13 101 13 [1,9,11,4,0,7,0,6,8,12,3,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step227418 : Forces 13 101 12 [1,9,11,4,0,7,0,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step320675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320676⟩, True.intro⟩, step320677⟩, True.intro⟩, True.intro⟩, step320678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227419 : Forces 13 101 12 [1,9,0,4,11,7,0,6,8,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730839439c834518828c2),(370,p 0xc98a48c520992730839439c82c418820c2)] ?_
  decide +kernel

theorem step320679 : Forces 13 101 13 [1,9,0,4,0,7,11,6,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320680 : Forces 13 101 13 [1,9,12,4,0,7,11,6,8,0,3,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step320681 : Forces 13 101 13 [1,9,0,4,12,7,11,6,8,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0x64c524629034518828c2),(370,p 0x64c52462902c418820c2)] ?_
  decide +kernel

theorem step320682 : Forces 13 101 13 [1,9,0,4,0,7,11,6,8,12,3,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step227420 : Forces 13 101 12 [1,9,0,4,0,7,11,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step320679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320680⟩, True.intro⟩, step320681⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step227421 : Forces 13 101 12 [1,9,0,4,0,7,0,6,8,11,3,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step149162 : Forces 13 101 11 [1,9,0,4,0,7,0,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step227417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step227418⟩, True.intro⟩, step227419⟩, True.intro⟩, step227420⟩, True.intro⟩, True.intro⟩, step227421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87326 : Forces 13 101 10 [1,9,0,4,0,7,0,6,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step149162
  decide +kernel

theorem step149163 : Forces 13 101 11 [1,0,9,4,0,7,0,6,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e622394814a3162882),(1,p 0x64c524990730f18a4122082),(1,p 0xc52888e730d14a40e1882)] ?_
  decide +kernel

theorem step320683 : Forces 13 101 13 [1,10,9,4,0,7,0,6,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step320684 : Forces 13 101 13 [1,10,9,4,12,7,0,6,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step320685 : Forces 13 101 13 [1,10,9,4,0,7,12,6,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step320686 : Forces 13 101 13 [1,10,9,4,0,7,0,6,8,12,3,2] [] Required := by
  refine collision 1 4 8 11 23 ?_
  decide +kernel

theorem step227422 : Forces 13 101 12 [1,10,9,4,0,7,0,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step320683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320684⟩, True.intro⟩, step320685⟩, True.intro⟩, True.intro⟩, step320686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149164 : Forces 13 101 11 [1,10,9,4,0,7,0,6,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step227422
  decide +kernel

theorem step149165 : Forces 13 101 11 [1,0,9,4,10,7,0,6,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step227423 : Forces 13 101 12 [1,0,9,4,0,7,10,6,8,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x326292314822394814a3162882),(1,p 0xc98a48f18a4122082),(1,p 0x18a50d14a40e1882)] ?_
  decide +kernel

theorem step227424 : Forces 13 101 12 [1,11,9,4,0,7,10,6,8,0,3,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step227425 : Forces 13 101 12 [1,0,9,4,11,7,10,6,8,0,3,2] [] Required := by
  refine collision 2 5 6 9 24 ?_
  decide +kernel

theorem step227426 : Forces 13 101 12 [1,0,9,4,0,7,10,6,8,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step149166 : Forces 13 101 11 [1,0,9,4,0,7,10,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step227423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step227424⟩, True.intro⟩, True.intro⟩, step227425⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step227426⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149167 : Forces 13 101 11 [1,0,9,4,0,7,0,6,8,10,3,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step87327 : Forces 13 101 10 [1,0,9,4,0,7,0,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step149163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149164⟩, True.intro⟩, True.intro⟩, step149165⟩, True.intro⟩, step149166⟩, True.intro⟩, True.intro⟩, step149167⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87328 : Forces 13 101 10 [1,0,0,4,9,7,0,6,8,0,3,2] [] Required := by
  refine priced 10008 [(119,p 0x19314918a41930e614728939079a3082),(830,p 0x19314918a41324e61072873906962882),(158,p 0xc94a48739c38a1082)] ?_
  decide +kernel

theorem step149168 : Forces 13 101 11 [1,0,0,4,0,7,9,6,8,0,3,2] [10] Required := by
  refine priced 18 [(1,p 0x64c52462904472905962882),(1,p 0x3262923c62904922082),(1,p 0x629434529038e1882)] ?_
  decide +kernel

theorem step320687 : Forces 13 101 13 [1,10,0,4,0,7,9,6,8,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step320688 : Forces 13 101 13 [1,10,12,4,0,7,9,6,8,0,3,2] [] Required := by
  refine collision 0 3 6 9 23 ?_
  decide +kernel

theorem step320689 : Forces 13 101 13 [1,10,0,4,12,7,9,6,8,0,3,2] [] Required := by
  refine collision 3 6 6 9 23 ?_
  decide +kernel

theorem step320690 : Forces 13 101 13 [1,10,0,4,0,7,9,6,8,12,3,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step227427 : Forces 13 101 12 [1,10,0,4,0,7,9,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step320687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320688⟩, True.intro⟩, step320689⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step320690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149169 : Forces 13 101 11 [1,10,0,4,0,7,9,6,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step227427
  decide +kernel

theorem step149170 : Forces 13 101 11 [1,0,10,4,0,7,9,6,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step149171 : Forces 13 101 11 [1,0,0,4,10,7,9,6,8,0,3,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step149172 : Forces 13 101 11 [1,0,0,4,0,7,9,6,8,10,3,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step87329 : Forces 13 101 10 [1,0,0,4,0,7,9,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step149168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149169⟩, step149170⟩, True.intro⟩, step149171⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149172⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87330 : Forces 13 101 10 [1,0,0,4,0,7,0,6,8,9,3,2] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step42222 : Forces 13 101 9 [1,0,0,4,0,7,0,6,8,0,3,2] [] Required := by
  refine splitGap ?_ step87325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87326⟩, step87327⟩, True.intro⟩, step87328⟩, True.intro⟩, step87329⟩, True.intro⟩, True.intro⟩, step87330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87331 : Forces 13 101 10 [1,0,0,4,0,7,0,6,0,8,3,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step320691 : Forces 13 101 13 [1,9,0,4,0,7,0,6,0,8,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step425237 : Forces 13 101 15 [1,9,12,4,0,7,0,6,0,8,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step425238 : Forces 13 101 15 [1,9,12,4,14,7,0,6,0,8,3,2] [] Required := by
  refine collision 1 3 4 6 21 ?_
  decide +kernel

theorem step425239 : Forces 13 101 15 [1,9,12,4,0,7,14,6,0,8,3,2] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step425240 : Forces 13 101 15 [1,9,12,4,0,7,0,6,14,8,3,2] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step388782 : Forces 13 101 14 [1,9,12,4,0,7,0,6,0,8,3,2] [] Required := by
  refine splitGap ?_ step425237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425238⟩, True.intro⟩, step425239⟩, True.intro⟩, step425240⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320692 : Forces 13 101 13 [1,9,12,4,0,7,0,6,0,8,3,2] [] Required := by
  refine advance 9 12 ?_ step388782
  decide +kernel

theorem step425241 : Forces 13 101 15 [1,9,0,4,12,7,0,6,0,8,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step425242 : Forces 13 101 15 [1,9,14,4,12,7,0,6,0,8,3,2] [] Required := by
  refine collision 1 3 3 6 23 ?_
  decide +kernel

theorem step441850 : Forces 13 101 16 [1,9,0,4,12,7,14,6,0,8,3,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441851 : Forces 13 101 16 [1,9,15,4,12,7,14,6,0,8,3,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step441852 : Forces 13 101 16 [1,9,0,4,12,7,14,6,15,8,3,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step425243 : Forces 13 101 15 [1,9,0,4,12,7,14,6,0,8,3,2] [] Required := by
  refine splitGap ?_ step441850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441852⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441853 : Forces 13 101 16 [1,9,0,4,12,7,0,6,14,8,3,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step441854 : Forces 13 101 16 [1,9,15,4,12,7,0,6,14,8,3,2] [] Required := by
  refine collision 0 3 8 11 25 ?_
  decide +kernel

theorem step441855 : Forces 13 101 16 [1,9,0,4,12,7,15,6,14,8,3,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step425244 : Forces 13 101 15 [1,9,0,4,12,7,0,6,14,8,3,2] [] Required := by
  refine splitGap ?_ step441853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441854⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441855⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step388783 : Forces 13 101 14 [1,9,0,4,12,7,0,6,0,8,3,2] [] Required := by
  refine splitGap ?_ step425241 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425242⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425243⟩, True.intro⟩, step425244⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320693 : Forces 13 101 13 [1,9,0,4,12,7,0,6,0,8,3,2] [] Required := by
  refine advance 9 12 ?_ step388783
  decide +kernel

theorem step425245 : Forces 13 101 15 [1,9,0,4,0,7,12,6,0,8,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step425246 : Forces 13 101 15 [1,9,14,4,0,7,12,6,0,8,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step425247 : Forces 13 101 15 [1,9,0,4,14,7,12,6,0,8,3,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step425248 : Forces 13 101 15 [1,9,0,4,0,7,12,6,14,8,3,2] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step388784 : Forces 13 101 14 [1,9,0,4,0,7,12,6,0,8,3,2] [] Required := by
  refine splitGap ?_ step425245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425246⟩, True.intro⟩, step425247⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425248⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step320694 : Forces 13 101 13 [1,9,0,4,0,7,12,6,0,8,3,2] [] Required := by
  refine advance 9 12 ?_ step388784
  decide +kernel

theorem step320695 : Forces 13 101 13 [1,9,0,4,0,7,0,6,12,8,3,2] [] Required := by
  refine priced 10003 [(1429,p 0x1320e61a31482c418820c2),(2857,p 0x739c294a)] ?_
  decide +kernel

theorem step227428 : Forces 13 101 12 [1,9,0,4,0,7,0,6,0,8,3,2] [] Required := by
  refine splitGap ?_ step320691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step320692⟩, True.intro⟩, step320693⟩, True.intro⟩, step320694⟩, True.intro⟩, step320695⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149173 : Forces 13 101 11 [1,9,0,4,0,7,0,6,0,8,3,2] [] Required := by
  refine advance 9 11 ?_ step227428
  decide +kernel

theorem step87332 : Forces 13 101 10 [1,9,0,4,0,7,0,6,0,8,3,2] [] Required := by
  refine advance 0 2 ?_ step149173
  decide +kernel

theorem step87333 : Forces 13 101 10 [1,0,9,4,0,7,0,6,0,8,3,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step87334 : Forces 13 101 10 [1,0,0,4,9,7,0,6,0,8,3,2] [] Required := by
  refine collision 3 5 9 12 13 ?_
  decide +kernel

theorem step149174 : Forces 13 101 11 [1,0,0,4,0,7,9,6,0,8,3,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c4472905962882),(1,p 0x6494a04a4e3c62904922082),(1,p 0x264a5034529038e1882)] ?_
  decide +kernel

theorem step149175 : Forces 13 101 11 [1,10,0,4,0,7,9,6,0,8,3,2] [] Required := by
  refine collision 0 2 9 11 11 ?_
  decide +kernel

theorem step149176 : Forces 13 101 11 [1,0,10,4,0,7,9,6,0,8,3,2] [] Required := by
  refine priced 9998 [(526,p 0x64c4a0624e29262241481ca3162882),(263,p 0x12948b14a40a1082),(2369,p 0x4a5214a50a1082),(263,p 0x14a50a1082)] ?_
  decide +kernel

theorem step149177 : Forces 13 101 11 [1,0,0,4,10,7,9,6,0,8,3,2] [] Required := by
  refine priced 9999 [(1111,p 0x64c4a06922082),(370,p 0x5494a038a1082),(741,p 0x38a1082)] ?_
  decide +kernel

theorem step149178 : Forces 13 101 11 [1,0,0,4,0,7,9,6,10,8,3,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step87335 : Forces 13 101 10 [1,0,0,4,0,7,9,6,0,8,3,2] [] Required := by
  refine splitGap ?_ step149174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step149175⟩, step149176⟩, True.intro⟩, step149177⟩, True.intro⟩, True.intro⟩, True.intro⟩, step149178⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87336 : Forces 13 101 10 [1,0,0,4,0,7,0,6,9,8,3,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step42223 : Forces 13 101 9 [1,0,0,4,0,7,0,6,0,8,3,2] [] Required := by
  refine splitGap ?_ step87331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step87332⟩, step87333⟩, True.intro⟩, step87334⟩, True.intro⟩, step87335⟩, True.intro⟩, step87336⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19110 : Forces 13 101 8 [1,0,0,4,0,7,0,6,0,0,3,2] [] Required := by
  refine splitGap ?_ step42217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step42218⟩, step42219⟩, True.intro⟩, step42220⟩, True.intro⟩, step42221⟩, True.intro⟩, step42222⟩, step42223⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
